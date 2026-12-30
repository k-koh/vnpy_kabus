"""日経VIの計算（楽天RSSアドインの VICalculator.cs / OptionSheetReader.cs の移植）。

楽天RSSが使えないときに、kabus のPUSHだけから次の2つを出す。
    ・n225_vi    … 30日に補間した日経VI（アドインの NVI-E）
    ・n225_vi_m1 … 1限月だけのVI（アドインの NVI-M1）

アドインとの違いは1つだけ。アドインはATM±22000円の行使価格を全部読むが、
kabus の登録は50銘柄までなので外側のウィングが無い。そのまま計算すると
VIが約2ポイント低く出るため、窓の外は端のIVを延長した理論価格で埋める
（extend_wings）。

このファイルは計算だけで、通信もイベントも持たない。
"""
from collections.abc import Mapping
from dataclasses import dataclass
from datetime import datetime, timedelta
from math import erfc, exp, log, sqrt

MINUTES_PER_YEAR: float = 365.0 * 24.0 * 60.0
MINUTES_30D: float = 30.0 * 24.0 * 60.0
RISK_FREE_RATE: float = 0.001

# 売買気配の差 / 仲値 の上限。これを超える気配は使わない。
MAX_SPREAD_TO_MID: float = 1.0
# 2限先物は、気配の差がこれ以下なら現在値より仲値を優先する。
MONTH2_MAX_SPREAD: float = 100.0

# ウィングの延長
STRIKE_STEP: int = 1000
WING_REACH: float = 22000.0         # アドインのシートと同じ幅
WING_SLOPE_STRIKES: int = 3         # 端から何本内側までの傾きで延ばすか
WING_MIN_PRICE: float = 0.5         # これより安い行使価格は足さない
WING_MIN_VARIANCE: float = 0.05 ** 2

# 計算してよい板の条件（起動直後の、銘柄が揃っていない間に出さないため）
MIN_OTM_STRIKES: int = 4            # ATMの上下それぞれに最低これだけ
MAX_STRIKE_GAP: float = 2000.0      # 隣の行使価格との間隔の上限

# (権利行使価格, "C" / "P") -> 仲値
OptionPrices = Mapping[tuple[float, str], float]


@dataclass
class Quote:
    """1銘柄の最新の気配。kabus のPUSHは変わった項目しか来ないので覚えておく。"""

    bid: float = 0
    ask: float = 0
    current: float = 0
    pre_close: float = 0

    def update(self, packet: dict) -> None:
        """PUSHの内容を反映する。項目が無ければ前回の値のまま。"""
        if "Buy1" in packet:
            self.bid = (packet["Buy1"] or {}).get("Price") or 0
        if "Sell1" in packet:
            self.ask = (packet["Sell1"] or {}).get("Price") or 0
        if packet.get("CurrentPrice"):
            self.current = packet["CurrentPrice"]
        if packet.get("PreviousClose"):
            self.pre_close = packet["PreviousClose"]

    def option_mid(self) -> float:
        """オプションの仲値。片側しか無い・広すぎる気配は 0（使わない）。"""
        if self.bid <= 0 or self.ask <= 0:
            return 0
        mid: float = (self.bid + self.ask) / 2
        if self.ask - self.bid > mid * MAX_SPREAD_TO_MID:
            return 0
        return mid

    def month1_future_price(self) -> float:
        """1限先物: 現在値 → 仲値 → 前日終値。"""
        if self.current > 0:
            return self.current
        if self.bid > 0 and self.ask > 0:
            return (self.bid + self.ask) / 2
        return self.pre_close

    def month2_future_price(self) -> float:
        """2限先物: 仲値（差 ≤ 100） → 現在値 → 前日終値。約定が少ないため。"""
        if (
            self.bid > 0 and self.ask > 0
            and self.ask - self.bid <= MONTH2_MAX_SPREAD
        ):
            return (self.bid + self.ask) / 2
        return self.current if self.current > 0 else self.pre_close


def get_expiry(month: int) -> datetime:
    """限月（2701）のSQ日時。第2金曜 15:15（日本時間、タイムゾーン無し）。"""
    first: datetime = datetime(2000 + month // 100, month % 100, 1)
    first_friday: datetime = first + timedelta(days=(4 - first.weekday()) % 7)
    return first_friday + timedelta(days=7, hours=15, minutes=15)


def years_to_expiry(month: int, now: datetime) -> float:
    """残存年数。now は日本時間（タイムゾーン無し）。"""
    return (get_expiry(month) - now).total_seconds() / 60 / MINUTES_PER_YEAR


def black76(f: float, k: float, t: float, sigma: float, cp: str) -> float:
    """Black-76（割引なし）。"""
    v: float = sigma * sqrt(t)
    d1: float = log(f / k) / v + v / 2
    d2: float = d1 - v
    if cp == "C":
        return f * _cdf(d1) - k * _cdf(d2)
    return k * _cdf(-d2) - f * _cdf(-d1)


def _cdf(x: float) -> float:
    return 0.5 * erfc(-x / sqrt(2))


def implied_vol(f: float, k: float, t: float, price: float, cp: str) -> float | None:
    """IV（二分法）。範囲に解が無ければ None。"""
    low: float = 0.01
    high: float = 5.0
    if not black76(f, k, t, low, cp) < price < black76(f, k, t, high, cp):
        return None
    for _ in range(40):
        mid: float = (low + high) / 2
        if black76(f, k, t, mid, cp) < price:
            low = mid
        else:
            high = mid
    return (low + high) / 2


def get_atm_strike(options: OptionPrices, f: float) -> float:
    """先物に一番近い行使価格（K0）。"""
    return min(sorted({k for k, _ in options}), key=lambda k: abs(k - f))


def is_ready(options: OptionPrices, f: float) -> bool:
    """VIを出してよいだけの行使価格が、ATMから途切れずに揃っているか。"""
    if not options or f <= 0:
        return False

    k0: float = get_atm_strike(options, f)
    if abs(k0 - f) > STRIKE_STEP:
        return False
    if (k0, "C") not in options or (k0, "P") not in options:
        return False

    calls: list[float] = sorted(k for k, cp in options if cp == "C" and k > k0)
    puts: list[float] = sorted(
        (k for k, cp in options if cp == "P" and k < k0), reverse=True
    )
    for strikes in (calls, puts):
        if len(strikes) < MIN_OTM_STRIKES:
            return False
        previous: float = k0
        for k in strikes:
            if abs(k - previous) > MAX_STRIKE_GAP:
                return False
            previous = k
    return True


def extend_wings(options: OptionPrices, f: float, t: float) -> dict[tuple[float, str], float]:
    """登録していない外側の行使価格を、端のIVを延長した理論価格で足す。

    端と、そこから WING_SLOPE_STRIKES 本内側の2点で、分散（IV²）を
    log(K/F) の直線とみなして外へ延ばす。IVを一定で延ばすと、プット側の
    スキューが消えてVIがまだ低く出る。
    """
    result: dict[tuple[float, str], float] = dict(options)
    k0: float = get_atm_strike(options, f)

    for cp, sign in (("C", 1), ("P", -1)):
        # 外側から並べたOTMの行使価格
        strikes: list[float] = sorted(
            (k for k, x in options if x == cp and (k - k0) * sign > 0),
            key=lambda k: -k * sign,
        )
        if len(strikes) <= WING_SLOPE_STRIKES:
            continue

        edge: float = strikes[0]
        inner: float = strikes[WING_SLOPE_STRIKES]
        edge_iv = implied_vol(f, edge, t, options[(edge, cp)], cp)
        inner_iv = implied_vol(f, inner, t, options[(inner, cp)], cp)
        if edge_iv is None or inner_iv is None:
            continue

        slope: float = (edge_iv ** 2 - inner_iv ** 2) / log(edge / inner)
        last_price: float = options[(edge, cp)]
        strike: float = edge + sign * STRIKE_STEP
        while strike > 0 and abs(strike - f) <= WING_REACH:
            variance: float = edge_iv ** 2 + slope * log(strike / edge)
            sigma: float = sqrt(max(variance, WING_MIN_VARIANCE))
            price: float = black76(f, strike, t, sigma, cp)
            # 外へ行くほど安くなるはず。逆転したら延長が破綻しているので止める。
            if price < WING_MIN_PRICE or price > last_price:
                break
            result[(strike, cp)] = price
            last_price = price
            strike += sign * STRIKE_STEP

    return result


def calculate_variance(options: OptionPrices, f: float, t: float) -> float:
    """1限月の分散（CBOE方式）。C# の CalculateVariance と同じ。"""
    strikes: list[float] = sorted({k for k, _ in options})
    if len(strikes) < 2:
        return 0

    k0: float = get_atm_strike(options, f)
    total: float = 0
    last: int = len(strikes) - 1

    for i, k in enumerate(strikes):
        if i == 0:
            delta_k: float = strikes[1] - strikes[0]
        elif i == last:
            delta_k = strikes[i] - strikes[i - 1]
        else:
            delta_k = (strikes[i + 1] - strikes[i - 1]) / 2

        if k < k0:
            price: float = options.get((k, "P"), 0)
        elif k > k0:
            price = options.get((k, "C"), 0)
        else:
            price = (options.get((k, "C"), 0) + options.get((k, "P"), 0)) / 2

        total += delta_k / (k * k) * exp(RISK_FREE_RATE * t) * price

    return max(0.0, 2 / t * total - (f / k0 - 1) ** 2 / t)


def term_variance(options: OptionPrices, f: float, t: float) -> float:
    """ウィングを補った1限月の分散。板が揃っていなければ 0。"""
    if t <= 0 or not is_ready(options, f):
        return 0
    return calculate_variance(extend_wings(options, f, t), f, t)


def single_term_vi(variance: float) -> float:
    """1限月だけのVI（30日に補間しない）。"""
    return sqrt(variance) * 100


def interpolate_vi(variance1: float, variance2: float, t1: float, t2: float) -> float:
    """2つの限月の分散を30日に補間したVI。出せないときは 0。"""
    if variance1 <= 0 or variance2 <= 0 or t1 <= 0 or t2 <= t1:
        return 0

    n1: float = t1 * MINUTES_PER_YEAR
    n2: float = t2 * MINUTES_PER_YEAR
    variance: float = (
        t1 * variance1 * (n2 - MINUTES_30D) / (n2 - n1)
        + t2 * variance2 * (MINUTES_30D - n1) / (n2 - n1)
    ) * (MINUTES_PER_YEAR / MINUTES_30D)
    return sqrt(variance) * 100 if variance > 0 else 0
