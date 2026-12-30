import json
import pprint
import threading
import time
import traceback
from copy import copy
from enum import Enum
from functools import lru_cache
from threading import Lock
from datetime import timezone, datetime, timedelta
from urllib.parse import urlencode

import pytz
from typing import Any, Dict, List, Set

from vnpy.event.engine import EventEngine
from vnpy.trader.database import BaseDatabase, get_database
from vnpy.trader.gateway import BaseGateway
from vnpy.trader.constant import (
    Interval,
    Status,
    Direction,
    Exchange, Offset, OptionType
)
from vnpy.trader.object import (
    AccountData,
    CancelRequest,
    OrderRequest,
    PositionData,
    SubscribeRequest,
    OrderType,
    OrderData,
    ContractData,
    Product,
    TickData,
    TradeData,
    HistoryRequest,
    BarData, AtmData, ViData
)
from vnpy.trader.event import EVENT_TIMER, EVENT_ATM, EVENT_VI
from vnpy.event import Event
from vnpy_optionmaster.base import EVENT_OPTION_INSTRUMENT_REMOVE

from vnpy_websocket import WebsocketClient
from vnpy_rest import Request, RestClient

from . import vi_calculator

# 中国时区
CHINA_TZ = pytz.timezone("Asia/Shanghai")
JAPAN_TZ = pytz.timezone("Asia/Tokyo")

KBS_PutOptions  = 1
KBS_CallOptions = 2

RKT_PutOptions  = "P"
RKT_CallOptions = "C"

# 限月指定
NK225_CODE                = "NK225mini"  # 日经225mini
NK225_MONTH               = 2701  # future
NK225_MONTH2              = 2702  # future
SYMBOL_NK225_MONTH         = f"nk-{NK225_MONTH}"
SYMBOL_NK225_MONTH2        = f"nk-{NK225_MONTH2}"

# 日経平均VI指数
NVI_CODE                  = "NVI"  # 日経平均VI指数(NVI-E)
NVI_MONTH                 = "vin1"  # 日経平均VI指数
SYMBOL_NVI_MONTH          = f"nk-{NVI_MONTH}"

NVI_CODE_M1               = "NVI_M1"  # 日経平均VI指数(NVI-E)
NVI_MONTH_M1              = "vim1"  # 日経平均VI指数 month1
SYMBOL_NVI_MONTH_M1       = f"nk-{NVI_MONTH_M1}"

# VIX指数
VIX_CODE                  = "VIX"  # 日経平均VI指数
VIX_MONTH                 = "vix0"  # future
SYMBOL_VIX_MONTH          = f"nk-{VIX_MONTH}"


NK225_OP_CODE             = "NK225op"  # 日経225オプション
NK225_OP_MONTH            = 2701  # option
NK225_OP_MONTH2           = 2702  # option

NK225_WEEKLY_OP_CODE      = "NK225weeklyop"  # 日经225weekly
NK225_WEEKLY_OP_MONTH     = 2602  # option weekly
NK225_WEEKLY_OP_WEEK      = 1       # option weekly

# 権利行使価格をATMから上下いくつまで取るか。コール側（ATMより上）と
# プット側（ATMより下）を別々に決められる。1000円刻みで作る。
NK225_OP_STRIKE_SCOPE_CALL  = 8000     # 1限月 コール側
NK225_OP_STRIKE_SCOPE_PUT   = 14000     # 1限月 プット側

NK225_OP_STRIKE_SCOPE2_CALL = 8000    # 2限月 コール側
NK225_OP_STRIKE_SCOPE2_PUT  = 10000    # 2限月 プット側

# kabus の時価PUSHは登録50銘柄まで。上の SCOPE はその枠に収まる幅にしてある。
# そこに入らない外側のウィングは、Excelの楽天RSSシートから受ける（アドインが
# 2秒おきにシートを読んで流してくる）。kabus 側より遅いので、板が薄くて動きの
# 少ない深いOTMだけをこちらに回す。
NK225_OP_RSS_SCOPE_CALL   = 20000     # 1限月 コール側（ATMから上）
NK225_OP_RSS_SCOPE_PUT    = 20000     # 1限月 プット側（ATMから下）
NK225_OP_RSS_SCOPE2_CALL  = 20000     # 2限月 コール側
NK225_OP_RSS_SCOPE2_PUT   = 20000     # 2限月 プット側

# 登録・解除の投げ直しの上限。失敗を無限に投げ直すと、情報系APIの流量
# （10件/秒）を食い潰して他の銘柄照会まで止まる。
MAX_REGISTER_RETRY: int = 3

# 建玉残高を楽天RSSから引き直す間隔（秒）。JPXが引け後に1日1回出す値なので、
# 細かく引く意味は無い。起動直後に1回、あとはこの間隔で十分。
OPEN_INTEREST_INTERVAL: int = 300

# 楽天RSSを使わないとき、kabus の気配からVIを計算し直す間隔（秒）。
# アドインの配信間隔に合わせてある。
VI_INTERVAL: float = 2.0

# 流量制限（429 / 4001006 API実行回数エラー）で弾かれたときの投げ直し。
# これは「枠が埋まった」のではなく「投げすぎ」なので、待てば必ず通る。
# 諦めて楽天RSSへ回す対象にはしない。
MAX_RATE_LIMIT_RETRY: int = 10
RATE_LIMIT_WAIT: float = 1.0

# REST API地址
REST_HOST: str = "http://localhost:18080"

# Websocket API地址
WEBSOCKET_HOST: str = "ws://localhost:18080/kabusapi/websocket"

RAKUTEN_RSS_REST_HOST: str = "http://localhost:8766"

RAKUTEN_RSS_WEBSOCKET_HOST: str = "ws://localhost:8765/ws/"

# 委托类型映射
ORDERTYPE_VT2KBS = {
    OrderType.LIMIT: "20",   # 指値
    OrderType.MARKET: "120"  # 成行
}

ORDERTYPE_KBS2VT = {v: k for k, v in ORDERTYPE_VT2KBS.items()}

# 买卖方向映射
DIRECTION_VT2KBS = {
    Direction.LONG: "2",
    Direction.SHORT: "1"
}

DIRECTION_KBS2VT = {v: k for k, v in DIRECTION_VT2KBS.items()}

# 新規返済映射(sendorder)
OFFSET_VT2KBS = {
    Offset.OPEN: "1",  # 1: 新規
    Offset.CLOSE: "2"  # 2: 返済
}

OFFSET_KBS2VT = {v: k for k, v in OFFSET_VT2KBS.items()}

# 新規返済映射(query_order)
CASHMARGIN_VT2KBS = {
    Offset.OPEN: 2,  # 2: 新規
    Offset.CLOSE: 3  # 3: 返済
}

CASHMARGIN_KBS2VT = {v: k for k, v in CASHMARGIN_VT2KBS.items()}

# 商品类型映射

# 期权类型映射
OPTIONTYPE_KBS2VT: dict[int, OptionType] = {
    KBS_CallOptions: OptionType.CALL,
    KBS_PutOptions: OptionType.PUT
}

OPTIONTYPE_RKT2VT: dict[str, OptionType] = {
    RKT_CallOptions: OptionType.CALL,
    RKT_PutOptions: OptionType.PUT
}

# 窗口长度映射
WINDOW_VT2KBS = {
    Interval.MINUTE: 60,
    Interval.HOUR: 3600,
    Interval.DAILY: 86400,
    Interval.WEEKLY: 604800
}

WINDOW_FTX2VT = {v: k for k, v in WINDOW_VT2KBS.items()}

# 历史数据长度限制映射
LMIMIT_VT2KBS = {
    Interval.MINUTE: 950,
    Interval.HOUR: 1400,
    Interval.DAILY: 1400,
    Interval.WEEKLY: 1400
}


# 鉴权类型
class Security(Enum):
    NONE: int = 0
    SIGNED: int = 1

# 合约数据全局缓存字典
symbol_contract_map: dict[str, ContractData] = {}

# 銘柄コード数据全局缓存字典
SYMBOL_VT2KBS: dict[str, str] = {}

def symbol_kbs2vt(d, symbol_kbs):
    keys = [k for k, v in d.items() if v == symbol_kbs]
    if keys:
        return keys[0]
    return None


class KabusGateway(BaseGateway):
    """vn.py用于对接Kabu Station的交易接口"""

    default_name: str = "KBS"

    default_setting: Dict[str, Any] = {
        "API Key": "",
        "market_closed_mode": ["False", "True"],
        # kabus のAPIが使えないとき（利用期限切れ・停止中など）に True。
        # kabus には一切つながず、先物もオプションも楽天RSSから取る。
        "disable_kabus": ["False", "True"],
        # kabus の時価PUSHは登録50銘柄まで。そこに入らない外側の行使価格を
        # 楽天RSS（Excelアドイン）から受けるかどうか。Excel と
        # マーケットスピードII を立ち上げていないときは False にする。
        "rakuten_rss": ["True", "False"]
    }

    exchanges: Exchange = [Exchange.JPX]

    def __init__(self, event_engine: EventEngine, gateway_name: str = "KBS") -> None:
        """构造函数"""
        super().__init__(event_engine, gateway_name)

        self.ws_rakuten_api: "RakutenWebsocketApi" = RakutenWebsocketApi(self)
        self.rest_rakuten_api: "RakutenRestApi" = RakutenRestApi(self)
        self.ws_api: "KabusWebsocketApi" = KabusWebsocketApi(self)
        self.rest_api: "KabusRestApi" = KabusRestApi(self)

        self.orders: Dict[str, OrderData] = {}
        self.order_id: Dict[str, str] = {}
        self.orderid_kbs_orderid_map: Dict[str, str] = {}
        self.kbs_orderid_orderid_map: Dict[str, str] = {}
        self.trade_ids: Set = set()
        # 銘柄 → 建玉残高。楽天RSSから定期的に引いて、kabus 側のティックにも
        # 載せる（kabus のPUSHには建玉が無い）。
        self.open_interest: Dict[str, float] = {}
        self.order_query_time = (datetime.now(JAPAN_TZ) + timedelta(minutes=-1)).strftime("%Y%m%d%H%M%S")
        # self.order_query_time = None

    def connect(self, setting: dict) -> None:
        """连接交易接口"""
        key: str = setting["API Key"]
        self.market_closed_mode: bool = setting.get("market_closed_mode", "False") == "True"
        self.rakuten_rss: bool = setting.get("rakuten_rss", "True") == "True"
        self.disable_kabus: bool = setting.get("disable_kabus", "False") == "True"

        if self.disable_kabus:
            # kabus を使わないなら、供給元は楽天RSSしか無い。設定で False に
            # なっていても、ここで入れておかないと何も流れてこない。
            self.rakuten_rss = True
            self.write_log(
                "[__] kabus 無効モード: 先物・オプションは楽天RSSのみから取ります"
                "（発注・口座照会はできません）"
            )

        # 楽天RSSは、kabus の50銘柄に入らない外側の行使価格を受け持つ。
        # 休場モードでは先物もこちらから取るので、そのときも繋ぐ。
        if self.rakuten_rss or self.market_closed_mode:
            self.rest_rakuten_api.connect(key)
            self.ws_rakuten_api.connect(key)
        else:
            self.write_log("[__] 楽天RSSは使いません（kabusの50銘柄のみ）")
            # VIもRSSから来ないので、kabus の気配から自分で計算する。
            self.ws_api.vi_engine.start()

        if not self.disable_kabus:
            self.rest_api.connect(key)
            self.ws_api.connect(key)
            self.init_ping()

    def kabus_unavailable(self, what: str) -> bool:
        """kabus 無効のときに、kabus にしかできない操作を断る。

        つながっていないRESTへ投げると例外になるので、手前で止めて理由を
        ログに出す。True を返したら呼び出し側は何もしない。
        """
        if not getattr(self, "disable_kabus", False):
            return False
        self.write_log(f"[NG] kabus 無効のため{what}はできません（楽天RSSは閲覧のみ）")
        return True

    def subscribe(self, req: SubscribeRequest) -> None:
        """订阅行情"""
        if getattr(self, "disable_kabus", False):
            # 銘柄の登録は楽天RSS側が自分で持っているので、ここは何もしない。
            return
        self.ws_api.subscribe(req)

    def unsubscribe(self, req: SubscribeRequest) -> None:
        """取消行情订阅"""
        if getattr(self, "disable_kabus", False):
            return
        self.ws_api.unsubscribe(req)

    def send_order(self, req: OrderRequest) -> None:
        """委托下单"""
        if self.kabus_unavailable("発注"):
            return ""
        return self.rest_api.send_order(req)

    def cancel_order(self, req: CancelRequest) -> None:
        """委托撤单"""
        if self.kabus_unavailable("取消"):
            return
        self.rest_api.cancel_order(req)

    def query_account(self) -> None:
        """查询资金"""
        if self.kabus_unavailable("口座照会"):
            return
        self.rest_api.query_account()

    def query_position(self) -> None:
        """查询持仓"""
        if self.kabus_unavailable("建玉照会"):
            return
        self.rest_api.query_position()

    def query_orders(self) -> None:
        """查询未成交委托"""
        if self.kabus_unavailable("注文照会"):
            return
        self.rest_api.query_order()

    def on_order(self, order: OrderData) -> None:
        """推送委托数据"""
        self.orders[order.orderid] = copy(order)
        super().on_order(order)

    def get_order(self, orderid: str) -> OrderData:
        """查询委托数据"""
        return self.orders.get(orderid, None)

    def query_history(self, req: HistoryRequest) -> List[BarData]:
        """查询历史数据"""
        return self.rest_api.query_history(req)

    def close(self) -> None:
        """关闭连接"""
        self.rest_rakuten_api.stop()
        self.ws_rakuten_api.stop()
        self.rest_rakuten_api.stop_query_order()
        self.rest_rakuten_api.join_query_order()

        # kabus 無効のときは繋いでいないので、止めるものも無い。
        if getattr(self, "disable_kabus", False):
            return
        self.rest_api.stop()
        self.ws_api.stop()
        self.rest_api.stop_query_order()
        self.rest_api.join_query_order()

        # self.ws_api.stop_tickdata_thread()
        # self.ws_api.join_tickdata_thread()

    def rss_only(self) -> bool:
        """楽天RSSだけで動いているか。

        ・disable_kabus      … kabus のAPIを使わない設定
        ・market_closed_mode … 板が無く kabus のPUSHが来ない時間帯
        どちらも「先物もオプションも楽天RSSから取る」という意味では同じ
        なので、受け持ちの判断はこれ1つで見る。
        """
        return bool(
            getattr(self, "disable_kabus", False)
            or getattr(self, "market_closed_mode", False)
        )

    def process_timer_event(self, event) -> None:
        """定时事件处理

        ここはイベントエンジンのスレッドで動く。vn.py の EventEngine は
        ハンドラの例外を捕まえないので、ここから例外を出すとスレッドごと
        死に、ティックもタイマーも止まる。何があっても外には出さない。
        """
        try:
            self.count += 1
            if self.count < 15:
                return
            self.count = 0
            self.ws_api.ping()
            # self.ws_rakuten_api.ping()
        except Exception:
            self.write_log(
                "[NG] タイマー処理で例外: " + traceback.format_exc(limit=3)
            )

    def init_ping(self) -> None:
        """初始化心跳"""
        self.count: int = 0
        self.event_engine.register(EVENT_TIMER, self.process_timer_event)


class KabusRestApi(RestClient):
    """FTX的REST API"""

    def __init__(self, gateway: KabusGateway) -> None:
        """构造函数"""
        super().__init__()

        self.gateway: KabusGateway = gateway
        self.gateway_name: str = gateway.gateway_name

        self.ws_api: KabusWebsocketApi = self.gateway.ws_api
        self.ws_rakuten_api: RakutenWebsocketApi = self.gateway.ws_rakuten_api

        # 保存用户登陆信息
        self.key: str = ""
        self.token: str = ""

        # 确保生成的orderid不发生冲突
        self.order_count: int = 1_000_000
        self.order_count_lock: Lock = Lock()
        self.connect_time: int = 0

        self.contract_inited: bool = False

        self.active: bool = False
        self.thread_order: threading.Thread = None
        self.lock: threading.Lock = threading.Lock()

        self.trading_future_symbol: str = "nk-YYMM"
        self.atm_price: int = 0
        self.atm_price2: int = 0
        self.option_board_data: dict = {}
        self.eris_call_match: dict = {'symbol': None, 'strike': None, 'delta': None, 'diff': float('inf'), 'impv': None}
        self.eris_put_match: dict = {'symbol': None, 'strike': None, 'delta': None, 'diff': float('inf'), 'impv': None}
        # 日経225先物・オプション取得リスト
        self.symbol_settings: list = [
            f"{NK225_CODE}-{NK225_MONTH}",
            f"{NK225_CODE}-{NK225_MONTH2}"
        ]
        self.queried_symbol_settings: list = []
        # 登録・解除をやり直した回数。無限に投げ直さないための歯止め。
        self.register_retry: dict = {}
        self.unregister_retry: dict = {}
        # 流量制限で弾かれた回数（上の2つとは別に数える）
        self.rate_limit_retry: dict = {}
        # 限月ごとに、いま楽天RSSへ渡している銘柄。ATMが動いたときに
        # 新旧を比べて、増えたぶんを登録し、減ったぶんを解除する。
        self.rss_option_settings: dict = {}
        self.thread_symbol: threading.Thread = None
        self.gateway.event_engine.register(EVENT_ATM, self.process_atm_event)

    def process_atm_event(self, event) -> None:
        """ATM价格变动事件处理"""
        # 楽天RSSが全部を受け持つとき（kabus無効 / 休場）は、窓の銘柄を
        # 登録してもティックは運ばれない。50枠と照会のAPI呼び出しを無駄に
        # 使うだけなので、オプションの取得は楽天RSSに任せて何もしない。
        # （このイベントは OptionMaster のチェーンが出すもので、そのときは
        #  楽天RSS経由の原資産価格で発火する。）
        if self.gateway.rss_only():
            return

        atm: AtmData = event.data
        print(f"[OK] process_atm_event: {atm}")
        atm_price: int = atm.atm_strike
        atm_price = round(atm_price / 1000) * 1000
        chain_symbol: str = atm.chain_symbol
        chain_symbol = chain_symbol.split(".")[0]  # 去掉(nk-2601.JPX) JPX部分
        self.gateway.write_log(f"[OK] {chain_symbol} ATM価格: {atm_price}")
        if (chain_symbol == SYMBOL_NK225_MONTH) and (self.atm_price != atm_price):
            self.gateway.write_log(f"[OK] {chain_symbol} ATM価格変更: {self.atm_price} -> {atm_price}")
            # 初回（self.atm_price が 0）はまだ何も登録していない。0 を基準に
            # 端の行使価格を計算すると nk-2611-C--1000 のような存在しない銘柄に
            # なるので、解除は飛ばして生成だけ行う。
            if not self.atm_price:
                pass
            elif atm_price > self.atm_price:
                # ATM価格上昇の場合、一番小さいのCallとPutオプション銘柄をクリア
                c_strike_price = self.atm_price - 1000
                symbol_setting = f"{NK225_OP_CODE}-{NK225_OP_MONTH}-C-{c_strike_price}" # ex. NK225op-2603-C-52000 (ATM: 53000)
                symbol = self.get_symbol_from_setting(symbol_setting) # ex. nk-2603-C-52000
                self.unregister_symbol(symbol)

                p_strike_price = self.atm_price - NK225_OP_STRIKE_SCOPE_PUT
                symbol_setting = f"{NK225_OP_CODE}-{NK225_OP_MONTH}-P-{p_strike_price}" # ex. NK225op-2603-P-41000
                symbol = self.get_symbol_from_setting(symbol_setting) # ex. nk-2603-P-41000
                self.unregister_symbol(symbol)
            else:
                # ATM価格下降の場合、一番大きいのCallとPutオプション銘柄をクリア
                c_strike_price = self.atm_price + NK225_OP_STRIKE_SCOPE_CALL
                symbol_setting = f"{NK225_OP_CODE}-{NK225_OP_MONTH}-C-{c_strike_price}" # ex. NK225op-2603-C-65000
                symbol = self.get_symbol_from_setting(symbol_setting) # ex. nk-2603-C-65000
                self.unregister_symbol(symbol)

                p_strike_price = self.atm_price + 1000
                symbol_setting = f"{NK225_OP_CODE}-{NK225_OP_MONTH}-P-{p_strike_price}" # ex. NK225op-2603-P-54000 (ATM: 53000)
                symbol = self.get_symbol_from_setting(symbol_setting) # ex. nk-2603-P-54000
                self.unregister_symbol(symbol)
            self.atm_price = atm_price
            self.create_option_symbol_settings(
                NK225_OP_CODE,
                NK225_OP_MONTH,
                atm_price,
                NK225_OP_STRIKE_SCOPE_CALL,
                NK225_OP_STRIKE_SCOPE_PUT,
                NK225_OP_RSS_SCOPE_CALL,
                NK225_OP_RSS_SCOPE_PUT
            )
        elif (chain_symbol == SYMBOL_NK225_MONTH2) and (self.atm_price2 != atm_price):
            self.gateway.write_log(f"[OK] {chain_symbol} ATM価格変更: {self.atm_price2} -> {atm_price}")
            if not self.atm_price2:
                pass                    # 初回。上と同じ理由で解除は飛ばす。
            elif atm_price > self.atm_price2:
                # ATM価格上昇の場合、一番小さいのCallとPutオプション銘柄をクリア
                c_strike_price = self.atm_price2 - 1000
                symbol_setting = f"{NK225_OP_CODE}-{NK225_OP_MONTH2}-C-{c_strike_price}" # ex. NK225op-2603-C-52000 (ATM: 53000)
                symbol = self.get_symbol_from_setting(symbol_setting) # ex. nk-2603-C-52000
                self.unregister_symbol(symbol)

                p_strike_price = self.atm_price2 - NK225_OP_STRIKE_SCOPE2_PUT
                symbol_setting = f"{NK225_OP_CODE}-{NK225_OP_MONTH2}-P-{p_strike_price}" # ex. NK225op-2603-P-41000
                symbol = self.get_symbol_from_setting(symbol_setting) # ex. nk-2603-P-41000
                self.unregister_symbol(symbol)
            else:
                # ATM価格下降の場合、一番大きいのCallとPutオプション銘柄をクリア
                c_strike_price = self.atm_price2 + NK225_OP_STRIKE_SCOPE2_CALL
                symbol_setting = f"{NK225_OP_CODE}-{NK225_OP_MONTH2}-C-{c_strike_price}" # ex. NK225op-2603-C-65000
                symbol = self.get_symbol_from_setting(symbol_setting) # ex. nk-2603-C-65000
                self.unregister_symbol(symbol)

                p_strike_price = self.atm_price2 + 1000
                symbol_setting = f"{NK225_OP_CODE}-{NK225_OP_MONTH2}-P-{p_strike_price}" # ex. NK225op-2603-P-54000 (ATM: 53000)
                symbol = self.get_symbol_from_setting(symbol_setting) # ex. nk-2603-P-54000
                self.unregister_symbol(symbol)
            self.atm_price2 = atm_price
            self.create_option_symbol_settings(
                NK225_OP_CODE,
                NK225_OP_MONTH2,
                atm_price,
                NK225_OP_STRIKE_SCOPE2_CALL,
                NK225_OP_STRIKE_SCOPE2_PUT,
                NK225_OP_RSS_SCOPE2_CALL,
                NK225_OP_RSS_SCOPE2_PUT
            )


    def create_option_symbol_settings(
        self, symbol_code: str, month: int, atm_price: int,
        call_scope: int, put_scope: int | None = None,
        rss_call_scope: int = 0, rss_put_scope: int = 0
    ) -> None:
        """生成option symbol settings

        call_scope … ATMより上をいくつまで取るか（コール）
        put_scope  … ATMより下をいくつまで取るか（プット）。省略したら
                     コールと同じ幅（これまでの動き）。
        rss_*_scope … kabus の窓の外から、ここまでを楽天RSSから取る。
                      kabus のPUSHは50銘柄までなので、入りきらないぶん。
        """
        if put_scope is None:
            put_scope = call_scope

        # 生成 call option symbol strike_price in range [atm_price, atm_price + call_scope] with interval 500
        # 窓の中は kabus が受け持つ。ATMが動いて外側から入ってきた行使価格は
        # 楽天RSS側で既に引いてあるが、それを理由に飛ばしてはいけない（飛ばすと
        # 窓の中なのに2秒更新のまま取り残され、kabus の枠も空いたままになる）。
        # 両方に登録された状態は、RSS側のティックを捨てることで処理する。
        for strike_price in range(atm_price - 1000, atm_price + call_scope + 1, 1000):
            symbol_setting = f"{symbol_code}-{month}-C-{strike_price}"
            if (symbol_setting not in self.queried_symbol_settings
                    and symbol_setting not in self.symbol_settings):
                self.symbol_settings.append(symbol_setting)
            # # strike_price with interval 500
            # strike_price += 500
            # symbol_setting = f"{symbol_code}-{month}-C-{strike_price}"
            # if symbol_setting not in self.queried_symbol_settings and symbol_setting not in self.gateway.rest_rakuten_api.queried_symbol_settings:
            #     self.gateway.rest_rakuten_api.symbol_settings.append(symbol_setting)

        # 生成 put option symbol strike_price in range [atm_price, atm_price - put_scope] with interval -500
        for strike_price in range(atm_price + 1000, atm_price - put_scope - 1, -1000):
            symbol_setting = f"{symbol_code}-{month}-P-{strike_price}"
            if (symbol_setting not in self.queried_symbol_settings
                    and symbol_setting not in self.symbol_settings):
                self.symbol_settings.append(symbol_setting)
            # # strike_price with interval 500
            # strike_price -= 500
            # symbol_setting = f"{symbol_code}-{month}-P-{strike_price}"
            # if symbol_setting not in self.queried_symbol_settings and symbol_setting not in self.gateway.rest_rakuten_api.queried_symbol_settings:
            #     self.gateway.rest_rakuten_api.symbol_settings.append(symbol_setting)

        # kabus の窓を決めたあとで、その外側を楽天RSSへ回す。順番が逆だと、
        # 窓に入ってきた銘柄を「どこの担当でもない」と誤判定して契約ごと
        # 消してしまう。
        self._add_rss_option_settings(
            symbol_code, month, atm_price,
            call_scope, put_scope, rss_call_scope, rss_put_scope,
        )

    def _add_rss_option_settings(
        self, symbol_code: str, month: int, atm_price: int,
        call_scope: int, put_scope: int,
        rss_call_scope: int, rss_put_scope: int,
    ) -> None:
        """kabus の窓の外側を、楽天RSSの取得リストへ積む。

        kabus は ATM-1000 〜 ATM+call_scope（コール）、ATM+1000 〜
        ATM-put_scope（プット）を持っているので、その1つ外から rss_*_scope
        までを楽天RSSに任せる。深いOTMほど板が動かないので、2秒おきの更新で
        足りる。
        """
        rakuten = getattr(self.gateway, "rest_rakuten_api", None)
        if rakuten is None or not getattr(self.gateway, "rakuten_rss", False):
            return

        outer: set = set()
        if rss_call_scope > call_scope:
            for strike_price in range(
                atm_price + call_scope + 1000, atm_price + rss_call_scope + 1, 1000
            ):
                outer.add(f"{symbol_code}-{month}-C-{strike_price}")
        if rss_put_scope > put_scope:
            for strike_price in range(
                atm_price - put_scope - 1000, atm_price - rss_put_scope - 1, -1000
            ):
                outer.add(f"{symbol_code}-{month}-P-{strike_price}")

        previous: set = self.rss_option_settings.get(month, set())
        self.rss_option_settings[month] = outer

        for symbol_setting in sorted(outer - previous):
            rakuten.ensure_symbol(symbol_setting)

        # 外れた銘柄は受信を止める。kabus の窓に入ったものは kabus が契約を
        # 持ち続けるので、OptionMaster からは外さない。どちらの担当でも
        # なくなったものだけ、契約ごと片づける。
        for symbol_setting in sorted(previous - outer):
            taken_by_kabus: bool = (
                symbol_setting in self.queried_symbol_settings
                or symbol_setting in self.symbol_settings
            )
            rakuten.release_symbol(symbol_setting, not taken_by_kabus)

    def sign(self, request: Request) -> Request:
        """生成FTX签名"""
        if request.data:
            request.data = json.dumps(request.data).encode('utf8')
        if request.headers is None:
            request.headers = {'Content-Type': 'application/json'}
        if self.token:
            request.headers['X-API-KEY'] = self.token

        return request

    def connect(
        self,
        key: str
    ) -> None:
        """连接REST服务器"""
        self.key = key

        # 生成本地委托号
        self.connect_time = (
            int(datetime.now().strftime("%y%m%d%H%M%S")) * self.order_count
        )

        self.init(REST_HOST)
        self.start()

        print("[__] REST API启动")
        self.gateway.write_log("[__] REST API启动")

        self.query_token()

    def query_token(self) -> None:
        """トークン発行"""
        data: dict = {"APIPassword": self.key}

        path: str = "/kabusapi/token"

        self.add_request(
            method="POST",
            path=path,
            callback=self.on_query_token,
            data=data,
            on_failed = self.on_query_token_failed
        )
        print("[__] query_token")

    def on_query_token(self, data: dict, request: Request) -> None:
        """トークン発行"""
        print(f"[OK] on_query_token: {data}")
        if data["ResultCode"] == 0:
            self.token = data["Token"]
            self.gateway.write_log("[OK] トークン取得")

            self.unregister_all()

            self.query_account()

            self.query_position()

            # Start the thread to process incoming data
            self.active: bool = True
            self.thread_symbol = threading.Thread(target=self.run_query_symbol_thread)
            self.thread_symbol.start()
            self.thread_order = threading.Thread(target=self.run_query_order_position_thread)
            self.thread_order.start()
        else:
            self.gateway.write_log("[NG] トークン取得")

    def serves_symbol(self, symbol: str) -> bool:
        """この銘柄を kabus 側で受けているか（楽天RSSの重複を捨てるため）。

        休場モードでは kabus のPUSHが来ないので、登録してあっても「受けて
        いる」ことにはならない。True を返すと、唯一の供給元である楽天RSSの
        ティックまで捨ててしまう。休場モードでは process_atm_event が抜ける
        ので普通は登録が残らないが、モードを切り替えた直後の取りこぼしを
        防ぐため、ここでも見ておく。
        """
        if self.gateway.rss_only():
            return False
        return self.get_setting_from_symbol(symbol) in self.queried_symbol_settings

    def on_error(self, exc, value, tb, request=None) -> None:
        """リクエストで例外。UIのログにも出す（基底は print だけ）。"""
        self.gateway.write_log(f"[NG] kabus REST 例外: {exc.__name__}: {value}")
        super().on_error(exc, value, tb, request)

    def handoff_to_rakuten(self, symbol_setting: str) -> None:
        """kabus の窓から外れた銘柄を、楽天RSS側に引き継ぐ。

        kabus の登録解除は契約も消す（OptionMasterからも外れる）ので、
        そのままだと銘柄ごと見えなくなる。RSS側で引き直してもらう。
        """
        rakuten = getattr(self.gateway, "rest_rakuten_api", None)
        if rakuten is not None and getattr(self.gateway, "rakuten_rss", False):
            rakuten.ensure_symbol(symbol_setting)

    def unregister_symbol(self, symbol: str):
        """Tickデータ受信解除"""
        symbol_ksb = SYMBOL_VT2KBS.get(symbol, None)
        if symbol_ksb is None:
            self.gateway.write_log(f"[NG] Tickデータ受信解除 銘柄コード変換：{symbol}")
            return

        # symbol = '160060023'
        market = '2' # 1: 東証、3: 名証、5: 福証、6: 札証、2: 日通し、23: 日中、24: 夜間
        data = {'Symbols':
            [
                {'Symbol': symbol_ksb, 'Exchange': market}
            ]}

        path: str = "/kabusapi/unregister"

        self.add_request(
            method="PUT",
            path=path,
            callback=self.on_unregister_symbol,
            data=data,
            on_failed=self.on_unregister_failed,
            extra=symbol
        )
        print(f"[__] unregister_symbol: {symbol}")
        self.gateway.write_log("[__] unregister: " + symbol)

    def unregister_all(self):
        """全銘柄登録解除"""
        path: str = "/kabusapi/unregister/all"

        self.add_request(
            method="PUT",
            path=path,
            callback=self.on_unregister_all,
            on_failed=self.on_unregister_all_failed
        )
        print("[__] unregister_all")

    def on_unregister_symbol(self, data: dict, request: Request) -> None:
        """Tickデータ受信解除成功"""
        symbol = request.extra
        msg = f"[OK] unregister: {symbol} (count={len(data['RegistList'])})"
        print(msg)
        self.gateway.write_log(msg)
        self.drop_symbol(symbol)

    def drop_symbol(self, symbol: str) -> None:
        """kabus 側の持ち物からこの銘柄を落とす。

        解除が成功したときと、「そもそも登録されていない」と返されたときの
        両方で呼ぶ。ここをやらないと queried_symbol_settings に残り続け、
        楽天RSSのティックが「kabusが持っている銘柄」として捨てられる。
        """
        self.unregister_retry.pop(symbol, None)
        self.register_retry.pop(symbol, None)
        self.rate_limit_retry.pop(symbol, None)

        # remove symbol from queried_symbol_settings
        symbol_setting = self.get_setting_from_symbol(symbol)
        if symbol_setting in self.queried_symbol_settings:
            self.queried_symbol_settings.remove(symbol_setting)

        # remove symbol from symbol_contract_map
        if symbol in symbol_contract_map:
            print(f"[OK] remove symbol from symbol_contract_map: {symbol}")
            del symbol_contract_map[symbol]

        # Fire event to remove instrument from option master
        vt_symbol = f"{symbol}.JPX"
        event = Event(EVENT_OPTION_INSTRUMENT_REMOVE, vt_symbol)
        print(f"[OK] Fire event to Removing instrument from option master: {vt_symbol}")
        self.gateway.event_engine.put(event)

    def on_unregister_failed(self, status_code: int, request: Request) -> None:
        """Tickデータ受信解除失敗"""
        symbol = request.extra
        text: str = request.response.text if request.response is not None else ""
        msg = f"[NG] unregister: {symbol}，状态码：{status_code}，信息：{text}"
        print(msg)
        self.gateway.write_log(msg)

        # 429 / 4001006 は流量制限。枠が埋まったわけではないので、
        # 少し待って投げ直す（諦める対象にしない）。
        if status_code == 429 or "4001006" in text:
            count: int = self.rate_limit_retry.get(symbol, 0) + 1
            self.rate_limit_retry[symbol] = count
            if count <= MAX_RATE_LIMIT_RETRY:
                time.sleep(RATE_LIMIT_WAIT)
                self.unregister_symbol(symbol)
                return
            self.rate_limit_retry.pop(symbol, None)

        # 4001020 = 「銘柄が解除できませんでした」＝そもそも登録されていない。
        # 投げ直しても必ず同じなので、成功と同じ後始末をして打ち切る。
        if "4001020" in text:
            self.gateway.write_log(f"[OK] 未登録のため解除不要: {symbol}")
            self.drop_symbol(symbol)
            return

        count: int = self.unregister_retry.get(symbol, 0) + 1
        self.unregister_retry[symbol] = count
        if count > MAX_REGISTER_RETRY:
            self.unregister_retry.pop(symbol, None)
            self.gateway.write_log(f"[NG] 解除を{MAX_REGISTER_RETRY}回で諦めます: {symbol}")
            return

        time.sleep(0.2)
        self.unregister_symbol(symbol)

    def on_query_token_failed(self, status_code: int, request: Request):
        """トークン発行失敗"""
        msg = f"[NG] トークン発行, 状态码：{status_code}，信息：{request.response.text}"
        print(msg)
        self.gateway.write_log(msg)

    def query_symbol(self, symbol_setting: str) -> None:
    # def query_symbol(self, code: str, month: int, op_weekly: int=None, op_type: str=None, op_strike_price: int=None) -> None:
        """銘柄コード取得"""
        # 'http://localhost:18080/kabusapi/symbolname/{future|option|minioptionweekly}'
        # OptionCode - NK225op:日経225オプション、NK225miniop:日経225ミニオプション
        # PutOrCall - P: PUT, C: CALL
        # Result
        # 200 OK
        # {'Symbol': '130195526', 'SymbolName': '日経平均ミニオプション 25/05 2週限 プット 35500'}
        # HTTP Error 400: Bad Request
        # {'Code': 4002001, 'Message': '銘柄が見つからない'}
        # split the string into parts
        parts = symbol_setting.split("-")
        code = parts[0]  # NK225mini, NK225op
        month = int(parts[1])  # 2506

        # DerivMonth: 限月はyyyyMM形式で指定します。0を指定した場合、直近限月となります。
        params = {'DerivMonth': 200000 + month} # 202506
        if code in ['NK225', 'NK225mini', 'NK225micro']:
            params['FutureCode']  = code
            cmd = 'future'
            symbol = f"nk-{month}"
            self.trading_future_symbol = symbol
        elif code in ['NK225op', 'NK225miniop']:
            op_type               = parts[2]   # P, C
            op_strike_price       = int(parts[3])
            params['OptionCode']  = code
            params['PutOrCall']   = op_type
            params['StrikePrice'] = op_strike_price
            cmd = 'option'
            # symbol = f"nk-{month}-{op_type}-{op_strike_price}"
        elif code == 'NK225weeklyop':
            op_weekly       = int(parts[2])  # 3: 3週限
            op_type         = parts[3]       # P
            op_strike_price = int(parts[4])
            params['DerivWeekly'] = op_weekly
            params['PutOrCall']   = op_type
            params['StrikePrice'] = op_strike_price
            cmd = 'minioptionweekly'
            # symbol = f"nk-{month}-{op_weekly}-{op_type}-{op_strike_price}"

        path: str = f"/kabusapi/symbolname/{cmd}?{urlencode(params)}"

        self.add_request(
            method="GET",
            path=path,
            callback=self.on_query_symbol,
            on_failed=self.on_query_symbol_failed,
            extra=symbol_setting
        )
        print(f"[__] symbol: {symbol_setting}")
        self.gateway.write_log("[__] symbol: " + symbol_setting)

    def run_query_symbol_thread(self) -> None:
        """Function run in the thread"""
        self.gateway.write_log("[__] Symbol取得スレッド起動")
        # 1銘柄につき「銘柄コード照会・銘柄情報照会・受信登録」の3リクエスト
        # が出る。0.2秒間隔だと 15件/秒 になり、情報系APIの 10件/秒 を超えて
        # 429（API実行回数エラー）で弾かれる。0.35秒なら 約8.6件/秒。
        while self.active:
            time.sleep(0.35)
            if self.symbol_settings:
                symbol_setting = self.symbol_settings.pop(0)
                self.query_symbol(symbol_setting)
        self.gateway.write_log("[OK] Symbol取得スレッド終了")


    def run_query_order_position_thread(self) -> None:
        """Function run in the thread"""
        self.gateway.write_log("[OK] 注文・ポジション照会スレッド起動")
        start = datetime.now()
        while self.active:
            time.sleep(0.2) # 0.2s  5件/秒
            # 銘柄リスト取得成功まで待機（sleep繰り返し）
            if not self.contract_inited:
                continue
            self.query_order()      # 未成交委托查询のレスポンスは、5回/秒
            # self.query_account()      # 取引余力（先物）のレスポンスは、5回/秒
            # 発注APIは5件/秒、取引余力APIや情報API、銘柄登録APIは10件/秒, PUSH間引き間隔は400ms
            end = datetime.now()
            if (end - start).seconds >= 1.6:
                self.query_position() # 持仓查询のレスポンスは、1回/秒
                start = end
        self.gateway.write_log("[OK] 注文・ポジション照会スレッド終了")

    def stop_query_order(self) -> None:
        """Stop query_order"""
        if not self.active:
            return
        self.active = False

    def join_query_order(self) -> None:
        """Join to wait the thread exit loop"""
        if self.thread_symbol and self.thread_symbol.is_alive():
            self.thread_symbol.join()
        self.thread_symbol = None
        if self.thread_order and self.thread_order.is_alive():
            self.thread_order.join()
        self.thread_order = None


    def query_account(self) -> None:
        """口座の取引余力（先物）取得"""
        # path: str = "/kabusapi/wallet/future"
        """口座の取引余力（オプション）取得"""
        path: str = "/kabusapi/wallet/option"

        self.add_request(
            method="GET",
            path=path,
            callback=self.on_query_account,
            on_failed = self.on_failed
        )
        print(f"[__] account")

    def query_position(self) -> None:
        """ポジション照会"""
        path: str = "/kabusapi/positions"

        self.add_request(
            method="GET",
            path=path,
            callback=self.on_query_position,
            on_failed=self.on_position_failed
        )

    def query_order(self) -> None:
        """注文約定照会"""
        # 'http://localhost:18080/kabusapi/orders?product=3&state=5'
        # product - 0:すべて、1:現物、2:信用、3:先物、4:OP
        # details - true:追加情報を出力する、false:追加情報を出力しない
        # state - 1:待機（発注待機）、2:処理中（発注送信中）、3:処理済（発注済・訂正済）、4:訂正取消送信中、5:終了（発注エラー・取消済・全約定・失効・期限切れ）
        # updtime yyyyMMddHHmmss （例：20250207010000）指定された更新日時以降（指定日時含む）に更新された注文のみレスポンスします。
        # symbol - 銘柄コード（例：160060023）日経225マイクロ先物 25/06
        symbol_ksb = SYMBOL_VT2KBS.get(self.trading_future_symbol, None)
        if symbol_ksb is None:
            self.gateway.write_log(f"[NG] 注文約定照会 銘柄コード変換：{self.trading_future_symbol}")
            return

        params = {'product': 3, 'details': 'false', 'symbol': symbol_ksb}
        if self.gateway.order_query_time is not None:
            params['updtime'] = self.gateway.order_query_time
        # 3秒前の時間を取得, 作为下一次查询的时间起点
        query_time = (datetime.now(JAPAN_TZ) + timedelta(seconds=-3)).strftime("%Y%m%d%H%M%S")

        path: str = f"/kabusapi/orders?{urlencode(params)}"

        self.add_request(
            method="GET",
            path=path,
            callback=self.on_query_order,
            on_failed=self.on_query_order_failed,
            extra=query_time
        )

    def query_contract(self, symbol: str) -> None:
        """銘柄情報取得"""
        # 'http://localhost:18080/kabusapi/symbol/160060023@2?addinfo=false'
        symbol_ksb = SYMBOL_VT2KBS.get(symbol, None)
        if symbol_ksb is None:
            self.gateway.write_log(f"[NG] 銘柄情報取得 銘柄コード変換：{symbol}")
            return

        params = {'addinfo': 'false'}
        market = '2' # 1: 東証、3: 名証、5: 福証、6: 札証、2: 日通し、23: 日中、24: 夜間

        path: str = f"/kabusapi/symbol/{symbol_ksb}@{market}?{urlencode(params)}"

        self.add_request(
            method="GET",
            path=path,
            callback=self.on_query_contract,
            on_failed=self.on_query_contract_failed,
            extra=symbol
        )
        print(f"[__] contract: {symbol}")
        self.gateway.write_log("[__] contract: " + symbol)

    def register_symbol(self, symbol: str):
        """Tickデータ受信登録"""
        symbol_ksb = SYMBOL_VT2KBS.get(symbol, None)
        if symbol_ksb is None:
            self.gateway.write_log(f"[NG] Tickデータ受信登録 銘柄コード変換：{symbol}")
            return

        # symbol = '160060023'
        market = '2' # 1: 東証、3: 名証、5: 福証、6: 札証、2: 日通し、23: 日中、24: 夜間
        data = {'Symbols':
            [
                {'Symbol': symbol_ksb, 'Exchange': market}
            ]}

        path: str = "/kabusapi/register"

        self.add_request(
            method="PUT",
            path=path,
            callback=self.on_register_symbol,
            data=data,
            on_failed=self.on_register_failed,
            extra=symbol
        )
        print(f"[__] register: {symbol}")
        self.gateway.write_log("[__] register: " + symbol)

    def _new_order_id(self) -> int:
        """生成本地委托号"""
        with self.order_count_lock:
            self.order_count += 1
            return self.order_count

    def send_order(self, req: OrderRequest) -> str:
        """委托下单"""
        # ①スクリプト→②kabuｽﾃｰｼｮﾝAPI→③kabuｽﾃｰｼｮﾝ→④カブコム取引システム→⑤取引所
        # ①～⑤、⑤～①の完了でVNPYにResponseを返す
        # 秒間リクエスト上限: 発注系リクエスト=5件/秒、情報系リクエスト=10件/秒
        # リクエストをかけリスポンスを受けるまで100～150msec程度かかる
        # 取引システム一件当たりの処理時間は、約１０ｍｓ～５０ｍｓ程度
        symbol_ksb = SYMBOL_VT2KBS.get(req.symbol, None)
        if symbol_ksb is None:
            self.gateway.write_log(f"[NG] 委托下单 銘柄コード変換：{req.symbo}")
            return

        # 生成本地委托号
        orderid: str = str(self.connect_time + self._new_order_id())

        # 推送提交中事件
        order: OrderData = req.create_order_data(
            orderid,
            self.gateway_name
        )
        self.gateway.on_order(order)

        data: dict = {
            "Symbol": symbol_ksb,
            "Exchange": 2, # 2: 日通し、23: 日中、24: 夜間、32: SOR日通し、33: SOR日中、34: SOR夜間
            "TradeType": OFFSET_VT2KBS[req.offset], # 1: 新規、2: 返済
            "TimeInForce": 1, # 1: FAS(（Fill and Store）)、2: FAK(Fill and Kill)、3: FOK(Fill or Kill). FASは、部分約定
            "side": DIRECTION_VT2KBS[req.direction], # (str型) 売買区分（1:売、2:買）.
            "Qty": req.volume, # 発注数量
            "FrontOrderType": 20, # 18: 引成（派生）、20: 指値、28: 引指（派生）、30: 逆指値、120: 成行 # ORDERTYPE_VT2KBS[req.type]
            "Price": req.price, # 値段
            "ExpireDay": 0, # 注文有効期限 yyyyMMdd形式. 0: 当日中有効
            # 'ReverseLimitOrder': { # 逆指値注文情報
            #                        'TriggerPrice': 26010,
            #                        'UnderOver': 2, #1.以下 2.以上
            #                        'AfterHitOrderType': 1, #1.成行 2.指値
            #                        'AfterHitPrice': 0
            #                     }
        }

        # 返済建玉指定
        # "ClosePositionOrder": 2, # 決済順序 2: 日付（新しい順）、損益（高い順）
        # 0: 日付（古い順）、損益（高い順）
        # 1: 日付（古い順）、損益（低い順）
        # 2: 日付（新しい順）、損益（高い順）
        # 3: 日付（新しい順）、損益（低い順）
        # 4: 損益（高い順）、日付（古い順）
        # 5: 損益（高い順）、日付（新しい順）
        # 6: 損益（低い順）、日付（古い順）
        # 7: 損益（低い順）、日付（新しい順）
        # "ClosePositions": [{
        #                     "HoldID": "1234", # 返済建玉ID
        #                     "Qty": 1          # 返済建玉数量
        #                   }],
        if req.offset == Offset.CLOSE:
            data["ClosePositionOrder"] = 2

        path: str = "/kabusapi/sendorder/future"

        self.add_request(
            method="POST",
            path=path,
            callback=self.on_send_order,
            data=data,
            extra=order,
            on_error=self.on_send_order_error,
            on_failed=self.on_send_order_failed
        )

        # gateway_name.orderid
        return order.vt_orderid

    def cancel_order(self, req: CancelRequest) -> None:
        """委托撤单"""
        # 取得委托号对应的KBS订单号
        kbs_orderid = self.gateway.orderid_kbs_orderid_map.get(req.orderid, None)
        if kbs_orderid is None:
            self.gateway.write_log(f"[NG] 找不到委托号对应的KBS订单号：{req.orderid}")
            return

        data: dict = {"OrderID": kbs_orderid}
        path: str = "/kabusapi/cancelorder"

        order: OrderData = self.gateway.get_order(req.orderid)

        self.add_request(
            method="PUT",
            path=path,
            callback=self.on_cancel_order,
            data=data,
            on_failed=self.on_cancel_failed,
            extra=order
        )

    def on_unregister_all(self, data: dict, request: Request) -> None:
        """全銘柄登録解除成功"""
        self.gateway.write_log("[OK] 全銘柄登録解除")

    def on_unregister_all_failed(self, status_code: int, request: Request) -> None:
        """全銘柄登録解除失敗"""
        msg = f"[NG] 全銘柄登録解除，状态码：{status_code}，信息：{request.response.text}"
        self.gateway.write_log(msg)


    def get_symbol_from_setting(self, symbol_setting: str) -> str:
        """从symbol_command中获取symbol"""
        parts = symbol_setting.split("-")
        parts[0] = "nk"
        # partsを結合してsymbolを作成
        symbol = "-".join(parts)
        return symbol

    def get_setting_from_symbol(self, symbol: str) -> str:
        """从symbol_command中获取symbol"""
        parts = symbol.split("-")
        parts[0] = NK225_OP_CODE
        # partsを結合してsymbolを作成
        symbol_setting = "-".join(parts)
        return symbol_setting

    def on_query_symbol(self, data: dict, request: Request) -> None:
        """銘柄コード取得成功"""
        symbol_setting = request.extra # ex. NK225op-2512-P-47000
        self.queried_symbol_settings.append(symbol_setting)

        symbol_kbs = data["Symbol"] # ex. 180247018
        symbol = self.get_symbol_from_setting(symbol_setting) # ex. nk-2512-P-47000
        SYMBOL_VT2KBS[symbol] = symbol_kbs
        msg = f"[OK] symbol: {symbol_setting} ({symbol_kbs})"
        self.gateway.write_log(msg)
        print(f"on_query_symbol: {symbol_setting} {data}")
        # 銘柄情報取得
        self.query_contract(symbol)
        self.register_symbol(symbol)


    def on_query_symbol_failed(self, status_code: int, request: Request):
        """銘柄コード取得失敗"""
        symbol_setting = request.extra
        msg = f"[NG] symbol: {symbol_setting}，状态码：{status_code}，信息：{request.response.text}"
        print(msg)
        self.gateway.write_log(msg)
        # "Code":4002001 "Message":"銘柄が見つからない"
        # strike_price with interval 500 is not found, exit without retry
        if request.response.text.find("4002001") != -1:
            return
        # retry query symbol
        time.sleep(0.2)
        self.query_symbol(symbol_setting)


    def on_query_account(self, data: dict, request: Request) -> None:
        """资金查询回报"""
        print(f"on_query_account: {data}")
        account: AccountData = AccountData(
            accountid=self.gateway_name,
            # balance=data["FutureTradeLimit"],
            balance=data["OptionBuyTradeLimit"],
            gateway_name=self.gateway_name
        )
        # account.available = data["FutureTradeLimit"]
        account.available = data["OptionBuyTradeLimit"]
        account.frozen = account.balance - account.available

        if account.balance:
            self.gateway.on_account(account)
        self.gateway.write_log("[OK] 口座の取引余力取得")

    def on_query_position(self, data: dict, request: Request) -> None:
        """ポジション照会成功"""
        print(f"on_query_position: {data}")
        for d in data:
            pnl = d['ProfitLoss'] if d['ProfitLoss'] is not None else 0
            symbol_kbs = d["Symbol"]
            symbol = symbol_kbs2vt(SYMBOL_VT2KBS, symbol_kbs)
            if symbol is None:
                self.gateway.write_log(f"[NG] ポジション照会 銘柄コード変換：{symbol_kbs}")
                continue

            position: PositionData = PositionData(
                symbol=symbol,
                exchange=Exchange.JPX,
                direction=DIRECTION_KBS2VT[d["Side"]],  # 売買区分（1:売、2:買）
                volume=d['LeavesQty'],  # 残数量（保有数量）
                frozen=d['HoldQty'],  # 拘束数量（返済のために拘束されている数量）
                price=d['Price'],  # 値段
                pnl=pnl,  # 評価損益額
                gateway_name=self.gateway_name
            )
            self.gateway.on_position(position)

        # self.gateway.write_log("持仓信息查询成功")

    def on_position_failed(self, status_code: int, request: Request) -> None:
        """ポジション照会"""
        msg = f"[NG] ポジション照会，状态码：{status_code}，信息：{request.response.text}"
        print(msg)
        self.gateway.write_log(msg)

    def on_query_order(self, data: dict, request: Request) -> None:
        """注文約定照会"""
        print(f"on_query_order: {data}")
        self.gateway.order_query_time = request.extra
        for d in data:
            # print(f"order: {d}")
            # 先判断订单状态
            # state - 1: 待機（発注待機）、2: 処理中（発注送信中）、3: 処理済（発注済・訂正済）、4: 訂正取消送信中、5: 終了（発注エラー・取消済・全約定・失効・期限切れ）
            current_status = d["OrderState"]
            size = d["OrderQty"]                             # 発注数量
            filled_size = d["CumQty"]                        # 約定数量
            if current_status == 1:                          # Pending Order in KBS (逆指値注文), 待機（発注待機）
                status = Status.SUBMITTING
            elif current_status == 2:                        # Sending Order (KBS -> JPX), 処理中（発注送信中）
                status = Status.NOTTRADED
            elif (current_status == 3) & (filled_size == 0): # Processed Order by JPX (指値注文), 処理済（発注済・訂正済）
                status = Status.NOTTRADED
            elif (current_status == 4) & (filled_size == 0):  # Sending Cancel Order (KBS -> JPX), 訂正取消送信中
                status = Status.NOTTRADED
            elif (current_status == 3) & (size != filled_size):
                status = Status.PARTTRADED
            elif (current_status == 5) & (filled_size == 0):  # 終了（発注エラー・取消済・全約定・失効・期限切れ）
                status = Status.CANCELLED
            elif (current_status == 5) & (filled_size > 0):   # 終了（発注エラー・取消済・全約定・失効・期限切れ）
                status = Status.ALLTRADED
            else:
                status = "other status"

            kbs_orderid = d["ID"]
            orderid = self.gateway.kbs_orderid_orderid_map.get(kbs_orderid, None)
            if orderid is None:
                # KSB注文番号作为orderid使用
                orderid = kbs_orderid
                self.gateway.orderid_kbs_orderid_map[orderid] = kbs_orderid
                self.gateway.kbs_orderid_orderid_map[kbs_orderid] = orderid

            symbol_kbs = d["Symbol"]
            symbol = symbol_kbs2vt(SYMBOL_VT2KBS, symbol_kbs)
            if symbol is None:
                self.gateway.write_log(f"[NG] 注文約定照会 銘柄コード変換：{symbol_kbs}")
                continue

            order: OrderData = OrderData(
                orderid=orderid,
                symbol=symbol,
                exchange=Exchange.JPX,
                price=float(d["Price"]),
                volume=float(d["OrderQty"]),
                type=OrderType.LIMIT,                   # 指値注文 (limit order)に固定
                direction=DIRECTION_KBS2VT[d["Side"]],
                offset=CASHMARGIN_KBS2VT[d["CashMargin"]], # 2: 新規(OPEN) 3: 返済(CLOSE)
                traded=d["CumQty"],
                status=status,
                datetime=change_datetime(d["RecvTime"]),
                gateway_name=self.gateway_name
            )
            self.gateway.on_order(order)

            # kbs_orderid作为tradeid使用
            if status == Status.ALLTRADED:
                if kbs_orderid in self.gateway.trade_ids:
                    continue
                self.gateway.trade_ids.add(kbs_orderid)

                trade: TradeData = TradeData(
                    symbol=order.symbol,
                    exchange=order.exchange,
                    direction=order.direction,
                    orderid=orderid,
                    tradeid=kbs_orderid,
                    offset=order.offset,
                    price=order.price,
                    volume=order.volume,
                    datetime=order.datetime,
                    gateway_name=order.gateway_name
                )
                self.gateway.on_trade(trade)

        # self.gateway.write_log("委托信息查询成功")

    def on_query_order_failed(self, status_code: int, request: Request):
        """注文約定照会"""
        msg = f"[NG] 注文約定照会，状态码：{status_code}，信息：{request.response.text}"
        print(msg)
        self.gateway.write_log(msg)

    def on_query_contract(self, data: dict, request: Request):
        """銘柄情報取得成功"""
        print(f"on_query_contract: {data}")
        symbol = request.extra
        contract: ContractData = ContractData(
            symbol=symbol,
            exchange=Exchange.JPX,
            name=data["SymbolName"],
            pricetick=5.0,
            size=1,
            min_volume=data["TradingUnit"],
            product=Product.FUTURES,  # 先物に固定
            net_position=False,
            history_data=False,
            gateway_name=self.gateway_name,
        )

        # 期权相关
        if data.get("StrikePrice", None) is not None:
            product_id   = "nk_o"              # 'nk_o'
            deriv_month  = data["DerivMonth"]  # '2025/06'
            deriv_month  = deriv_month[2:4] + deriv_month[5:7]   # '2506'
            deriv_weekly = data.get("DerivWeekly", None)
            # 获取期权标的
            underlyer    = f"nk-{deriv_month}"                   # nk-2506
            # 期权周限月
            # if deriv_weekly is not None:
            #     underlyer = f"{underlyer}-{deriv_weekly}"        # nk-2505-3
            contract.product = Product.OPTION                    # 期权
            contract.option_portfolio = product_id               # ProductID:         nk_o            # (portfolio)
            contract.option_underlying = underlyer               # UnderlyingInstrID: nk-2506         # (chain)
            contract.option_type = OPTIONTYPE_KBS2VT.get(data["PutOrCall"], None)
            contract.option_strike = data["StrikePrice"]
            contract.option_index = str(data["StrikePrice"])
            contract.option_listed = datetime.strptime(str(data["TradeStart"]), "%Y%m%d")
            contract.option_expiry = datetime.strptime(str(data["TradeEnd"]), "%Y%m%d")
        else:
            contract.product = Product.FUTURES
            deriv_month  = data["DerivMonth"]  # '2025/06'
            deriv_month  = deriv_month[2:4] + deriv_month[5:7]   # '2506'
            underlyer    = f"nk-{deriv_month}"                   # nk-2506
            contract.option_underlying = underlyer               # UnderlyingInstrID: nk-2506  # (chain)


        self.gateway.on_contract(contract)

        symbol_contract_map[contract.symbol] = contract

        self.gateway.write_log("[OK] contract: " + contract.symbol)
        # Tickデータ受信登録
        # time.sleep(0.2)
        # self.register_symbol(symbol)

    def on_query_contract_failed(self, status_code: int, request: Request):
        """銘柄情報取得失敗"""
        symbol = request.extra
        msg = f"[NG] contract: {symbol}，状态码：{status_code}，信息：{request.response.text}"
        print(msg)
        self.gateway.write_log(msg)
        # retry query contract
        time.sleep(0.2)
        self.query_contract(symbol)

    def on_register_symbol(self, data: dict, request: Request) -> None:
        """Tickデータ受信登録成功"""
        print(f"on_register_symbol: count={len(data['RegistList'])}")
        # for s in data["RegistList"]:
        #     pprint.pprint(s)

        symbol = request.extra
        self.rate_limit_retry.pop(symbol, None)
        self.register_retry.pop(symbol, None)
        msg = f"[OK] register: {symbol} (count={len(data['RegistList'])})"
        print(msg)
        self.gateway.write_log(msg)

    def on_register_failed(self, status_code: int, request: Request) -> None:
        """Tickデータ受信登録失敗"""
        symbol = request.extra
        text: str = request.response.text if request.response is not None else ""
        msg = f"[NG] register: {symbol}，状态码：{status_code}，信息：{text}"
        print(msg)
        self.gateway.write_log(msg)

        # 429 / 4001006 は流量制限。枠が埋まったわけではないので、
        # 少し待って投げ直す（諦める対象にしない）。
        if status_code == 429 or "4001006" in text:
            count: int = self.rate_limit_retry.get(symbol, 0) + 1
            self.rate_limit_retry[symbol] = count
            if count <= MAX_RATE_LIMIT_RETRY:
                time.sleep(RATE_LIMIT_WAIT)
                self.register_symbol(symbol)
                return
            self.rate_limit_retry.pop(symbol, None)

        count: int = self.register_retry.get(symbol, 0) + 1
        self.register_retry[symbol] = count
        if count > MAX_REGISTER_RETRY:
            # 50銘柄の枠が埋まっているときはここに来る。諦めて楽天RSSへ回す。
            self.register_retry.pop(symbol, None)
            self.gateway.write_log(
                f"[NG] 登録を{MAX_REGISTER_RETRY}回で諦め、楽天RSSへ回します: {symbol}"
            )
            self.handoff_to_rakuten(self.get_setting_from_symbol(symbol))
            return

        time.sleep(0.2)
        self.register_symbol(symbol)

    def on_send_order(self, data: dict, request: Request) -> None:
        """委托下单回报"""
        if data["Result"] == 0:
            order: OrderData = request.extra
            self.gateway.orderid_kbs_orderid_map[order.orderid] = data["OrderId"]
            self.gateway.kbs_orderid_orderid_map[data["OrderId"]] = order.orderid
            order.status = Status.NOTTRADED
            self.gateway.on_order(order)

    def on_send_order_error(
        self, exception_type: type, exception_value: Exception, tb, request: Request
    ) -> None:
        """委托下单回报函数报错回报"""
        order: OrderData = request.extra
        order.status = Status.REJECTED
        self.gateway.on_order(order)

        if not issubclass(exception_type, ConnectionError):
            self.on_error(exception_type, exception_value, tb, request)

    def on_send_order_failed(self, status_code: str, request: Request) -> None:
        """委托下单失败服务器报错回报"""
        order: OrderData = request.extra
        order.status = Status.REJECTED
        self.gateway.on_order(order)

        msg: str = f"[NG] 委托，orderid: {order.orderid}, 状态码：{status_code}，信息：{request.response.text}"
        self.gateway.write_log(msg)

    def on_cancel_order(self, data: dict, request: Request) -> None:
        """委托撤单回报"""
        if data["Result"] == 0:
            order: OrderData = request.extra
            order.status = Status.CANCELLED
            self.gateway.on_order(order)

    def on_cancel_failed(self, status_code: str, request: Request):
        """撤单回报函数报错回报"""
        if request.extra:
            order = request.extra

        kbs_orderid = self.gateway.orderid_kbs_orderid_map.get(order.orderid, None)
        msg = f"[NG] 撤单，orderid: {order.orderid}, kbs: {kbs_orderid}, 状态码：{status_code}，信息：{request.response.text}"
        self.gateway.write_log(msg)

    def on_failed(self, status_code: int, request: Request) -> None:
        """失败回报"""
        msg = f"[NG] 状态码：{status_code}，信息：{request.response.text}"
        print(msg)
        self.gateway.write_log(msg)

    def query_history(self, req: HistoryRequest) -> List[BarData]:
        """查询历史数据"""
        self.gateway.write_log("[NG] KBS不支持历史数据查询")
        history: List[BarData] = []
        return history



class KabusViEngine:
    """kabus の気配から日経VIを計算し、楽天RSSの代わりに配信する。

    銘柄（nk-vin1 / nk-vim1）、契約、ティックの中身は RakutenWebsocketApi が
    流すものと同じにしてあるので、受け取る側は供給元を区別しなくてよい。
    楽天RSSを使う設定のときは start() されず、何もしない。

    気配の更新も計算も kabus の Websocket スレッドだけで行う。
    """

    def __init__(self, gateway: KabusGateway) -> None:
        """构造函数"""
        self.gateway: KabusGateway = gateway
        self.active: bool = False
        self.quotes: Dict[str, vi_calculator.Quote] = {}
        self.last_time: float = 0
        # ログを一度だけ出すための印
        self.started_symbols: Set[str] = set()
        self.error_logged: bool = False

    def start(self) -> None:
        """契約を出して計算を始める。"""
        for symbol, name in (
            (SYMBOL_NVI_MONTH, "NVI-E"),
            (SYMBOL_NVI_MONTH_M1, "NVI-M1"),
        ):
            contract: ContractData = ContractData(
                symbol=symbol,
                exchange=Exchange.JPX,
                name=name,
                pricetick=5.0,
                size=1,
                min_volume=1,
                product=Product.FUTURES,
                net_position=False,
                history_data=False,
                gateway_name=self.gateway.gateway_name,
            )
            contract.option_underlying = symbol
            symbol_contract_map[symbol] = contract
            self.gateway.on_contract(contract)

        self.active = True
        self.gateway.write_log("[__] 日経VIは kabus の気配から計算します")

    def on_packet(self, symbol: str, packet: dict) -> None:
        """気配を覚え、間隔が空いていれば計算し直す。"""
        if not self.active:
            return

        # ここで例外を出すと、肝心の先物・オプションのティックまで止まる。
        try:
            self.quotes.setdefault(symbol, vi_calculator.Quote()).update(packet)

            now: float = time.monotonic()
            if now - self.last_time < VI_INTERVAL:
                return
            self.last_time = now
            self.calculate()
        except Exception:
            if not self.error_logged:
                self.error_logged = True
                self.gateway.write_log(
                    "[NG] VI計算で例外: " + traceback.format_exc(limit=3)
                )

    def calculate(self) -> None:
        """2つのVIを計算して配信する。出せないものは前回の値のまま。"""
        self.drop_unregistered()

        future1 = self.quotes.get(SYMBOL_NK225_MONTH)
        if future1 is None:
            return
        now: datetime = datetime.now(JAPAN_TZ).replace(tzinfo=None)

        t1: float = vi_calculator.years_to_expiry(NK225_OP_MONTH, now)
        variance1: float = vi_calculator.term_variance(
            self.get_options(NK225_OP_MONTH), future1.month1_future_price(), t1
        )
        if not variance1:
            return
        self.publish(
            SYMBOL_NVI_MONTH_M1, "NVI-M1", vi_calculator.single_term_vi(variance1)
        )

        future2 = self.quotes.get(SYMBOL_NK225_MONTH2)
        if future2 is None:
            return
        t2: float = vi_calculator.years_to_expiry(NK225_OP_MONTH2, now)
        variance2: float = vi_calculator.term_variance(
            self.get_options(NK225_OP_MONTH2), future2.month2_future_price(), t2
        )
        self.publish(
            SYMBOL_NVI_MONTH, "NVI-E",
            vi_calculator.interpolate_vi(variance1, variance2, t1, t2)
        )

    def drop_unregistered(self) -> None:
        """登録を外したオプションの気配を捨てる（もう更新されないため）。"""
        rest_api: KabusRestApi = self.gateway.rest_api
        registered: set = set(rest_api.queried_symbol_settings)
        for symbol in list(self.quotes):
            if symbol in (SYMBOL_NK225_MONTH, SYMBOL_NK225_MONTH2):
                continue
            if rest_api.get_setting_from_symbol(symbol) not in registered:
                del self.quotes[symbol]

    def get_options(self, month: int) -> dict:
        """この限月の、使える気配の仲値。{(行使価格, "C"/"P"): 仲値}"""
        options: dict = {}
        for symbol, quote in self.quotes.items():
            parts: list = symbol.split("-")     # nk-2701-C-68000
            if len(parts) != 4 or parts[1] != str(month):
                continue
            mid: float = quote.option_mid()
            if mid:
                options[(float(parts[3]), parts[2])] = mid
        return options

    def publish(self, symbol: str, name: str, value: float) -> None:
        """最新値を覚えて（先物・オプションのティックに載る）、VIのティックを流す。"""
        value = round(value, 2)
        if not value:
            return

        tick: TickData = TickData(
            gateway_name=self.gateway.gateway_name,
            symbol=symbol,
            exchange=Exchange.JPX,
            datetime=datetime.now(JAPAN_TZ),
            name=name,
            open_price=value,
            high_price=value,
            low_price=value,
            pre_close=value,
            last_price=value,
            ask_price_1=value,
            ask_volume_1=1,
            bid_price_1=value,
            bid_volume_1=1,
        )
        if symbol == SYMBOL_NVI_MONTH:
            self.gateway.rest_rakuten_api.n225_vi = value
            tick.n225_vi = value
        else:
            self.gateway.rest_rakuten_api.n225_vi_m1 = value
            tick.n225_vi_m1 = value

        if symbol not in self.started_symbols:
            self.started_symbols.add(symbol)
            self.gateway.write_log(f"[OK] {name} 計算開始: {value}")
        self.gateway.on_tick(tick)


class KabusWebsocketApi(WebsocketClient):
    """FTX交易Websocket API"""

    def __init__(self, gateway: KabusGateway) -> None:
        """构造函数"""
        super().__init__()

        self.gateway: KabusGateway = gateway
        self.gateway_name: str = gateway.gateway_name

        self.subscribed: Dict[str, SubscribeRequest] = {}

        # 銘柄ごとの、最後に受け取った累計出来高／売買代金。kabus の PUSH は
        # 変わった項目しか送ってこないので、入っていない回はここの値を使う
        # （0 に落とすと、約定の無い行使価格の出来高が消えてしまう）。
        self.last_trading_volume: Dict[str, float] = {}
        self.last_trading_value: Dict[str, float] = {}

        self.vi_engine: KabusViEngine = KabusViEngine(gateway)

        self.start_time = datetime.utcnow().date()
        self.count = 0
        # heartbeat を送れなかったことを知らせ済みか（繋がり直したら戻す）
        self.ping_failed: bool = False

        # Database历史Tick数据模拟实盘行情
        self.history_data: list = []
        self.active: bool = False
        self.thread: threading.Thread = None
        self.lock: threading.Lock = threading.Lock()

    def connect(
        self,
        api_key: str
    ) -> None:
        """连接Websocket交易频道"""
        self.api_key = api_key
        self.init(WEBSOCKET_HOST)
        self.start()

        self.gateway.write_log("[__] 時価Websocket 接続")

        # Database历史Tick数据模拟实盘行情
        # self.load_data()
        # self.active: bool = True
        # self.thread = threading.Thread(target=self.run_tickdata_thread)
        # self.thread.start()

    def on_connected(self) -> None:
        """连接成功回报"""
        self.gateway.write_log("[OK] 時価Websocket 接続")
        self.ping_failed = False

        self.ping()

        for req in list(self.subscribed.values()):
            self.resubscribe(req)


    def on_disconnected(self, status_code: int = 0, msg: str = "") -> None:
        """切断回报。

        基底は on_disconnected(status_code, msg) で呼ぶ。引数なしで定義して
        いたため TypeError になり、切断のログが一度も出ていなかった。
        """
        self.gateway.write_log(
            f"[OK] 時価Websocket 切断 (code={status_code} {msg})"
        )


    def subscribe(self, req: SubscribeRequest) -> None:
        """订阅行情"""
        if req.symbol not in symbol_contract_map:
            self.gateway.write_log(f"[NG] 找不到该合约代码{req.symbol}")
            return

        if req.vt_symbol in self.subscribed:
            return

        self.subscribed[req.vt_symbol] = req


    def unsubscribe(self, req: SubscribeRequest) -> None:
        """取消订阅行情"""
        if req.symbol not in symbol_contract_map:
            self.gateway.write_log(f"[NG] 找不到该合约代码{req.symbol}")
            return

        if req.vt_symbol in self.subscribed:
            self.subscribed.pop(req.vt_symbol)

    def resubscribe(self, req: SubscribeRequest) -> None:
        """重连后订阅行情"""
        if req.symbol not in symbol_contract_map:
            self.gateway.write_log(f"[NG] 找不到该合约代码{req.symbol}")
            return

        self.subscribed[req.vt_symbol] = req


    def ping(self) -> None:
        """发送心跳

        切断された直後は wsapp が残ったままソケットだけ死んでいることが
        あり、そこへ送ると ConnectionResetError が飛ぶ。これはタイマー
        イベントの中で起きるので、素通しするとイベントエンジンごと落ちる。

        再接続は WebsocketClient が run_forever(reconnect=1) で自前で
        やるので、ここでは送れないことを一度知らせて見送るだけでよい。
        """
        wsapp = self.wsapp
        if wsapp is None or getattr(wsapp, "sock", None) is None:
            self._warn_ping("まだ繋がっていません")
            return

        try:
            self.send_packet({'op': 'ping'})
        except Exception as exc:
            self._warn_ping(f"{type(exc).__name__}: {exc}")
            return

        self.ping_failed = False

    def _warn_ping(self, reason: str) -> None:
        """pingを送れないことを一度だけ知らせる（毎回出すとログが埋まる）。"""
        if self.ping_failed:
            return
        self.ping_failed = True
        self.gateway.write_log(
            f"[NG] 時価Websocket heartbeat 見送り（{reason}）。再接続を待ちます。"
        )


    def on_packet(self, packet: Any) -> None:
        """推送数据回报"""
        # print(f"on_packet: {packet}")
        if not packet or not isinstance(packet, dict):
            return

        symbol_kbs = packet.get('Symbol')
        if not symbol_kbs:
            return

        symbol = symbol_kbs2vt(SYMBOL_VT2KBS, symbol_kbs)
        if symbol is None:
            self.gateway.write_log(f"[NG] 推送数据 銘柄コード変換：{symbol_kbs}")
            return

        self.vi_engine.on_packet(symbol, packet)

        # if symbol != self.gateway.rest_api.trading_future_symbol:
        #     print(f"on_packet: {packet}")
        last_price = None
        bid_price_1 = packet.get("Buy1", {}).get("Price")
        bid_volume_1 = packet.get("Buy1", {}).get("Qty")
        ask_price_1 = packet.get("Sell1", {}).get("Price")
        ask_volume_1 = packet.get("Sell1", {}).get("Qty")

        # if bid_price_1 and ask_price_1 and (ask_price_1 - bid_price_1 >= 45):
        #     # 过滤点差过大的期权行情
        #     contract: ContractData = symbol_contract_map.get(symbol, None)
        #     if contract and contract.product == Product.OPTION:
        #         return

        if bid_price_1 and ask_price_1 and bid_volume_1 and ask_volume_1:
            total_volume = bid_volume_1 + ask_volume_1
            if total_volume:
                last_price = bid_price_1 + (ask_price_1 - bid_price_1) * bid_volume_1 / total_volume
        if last_price is None:
            last_price = packet.get("CurrentPrice")

        # 項目が無い＝「前回から増えていない」。0 ではないので、最後に
        # 受け取った累計をそのまま引き継ぐ。セッションが変わって累計が戻る
        # ときは、その回の PUSH に新しい値が入ってくるので上書きされる。
        volume = packet.get("TradingVolume")
        if volume is None:
            volume = self.last_trading_volume.get(symbol_kbs, 0)
        else:
            self.last_trading_volume[symbol_kbs] = volume
        turnover = packet.get("TradingValue")
        if turnover is None:
            turnover = self.last_trading_value.get(symbol_kbs, 0)
        else:
            self.last_trading_value[symbol_kbs] = turnover

        open_price = packet.get("OpeningPrice")
        if open_price is None:
            open_price = last_price
        high_price = packet.get("HighPrice")
        if high_price is None:
            high_price = last_price
        low_price = packet.get("LowPrice")
        if low_price is None:
            low_price = last_price

        tick: TickData = TickData(
            gateway_name=self.gateway_name,
            symbol=symbol,
            exchange=Exchange.JPX,
            datetime=datetime.now(JAPAN_TZ),

            name=packet.get("SymbolName"),
            volume=volume,
            turnover=turnover,
            open_price=open_price,
            high_price=high_price,
            low_price=low_price,
            pre_close=packet.get("PreviousClose"),
            last_price=last_price,
            last_volume=volume,
            # last_price は上の板加重midなので、約定値そのものは別に持つ
            trade_price=packet.get("CurrentPrice") or 0,
            # kabus のPUSHに建玉残高は無い。楽天RSSから引いた表を載せる。
            open_interest=self.gateway.open_interest.get(symbol, 0),

            ask_price_1=packet.get("Sell1", {}).get("Price"),
            ask_volume_1=packet.get("Sell1", {}).get("Qty"),
            ask_price_2=packet.get("Sell2", {}).get("Price"),
            ask_volume_2=packet.get("Sell2", {}).get("Qty"),
            ask_price_3=packet.get("Sell3", {}).get("Price"),
            ask_volume_3=packet.get("Sell3", {}).get("Qty"),
            ask_price_4=packet.get("Sell4", {}).get("Price"),
            ask_volume_4=packet.get("Sell4", {}).get("Qty"),
            ask_price_5=packet.get("Sell5", {}).get("Price"),
            ask_volume_5=packet.get("Sell5", {}).get("Qty"),

            bid_price_1=packet.get("Buy1", {}).get("Price"),
            bid_volume_1=packet.get("Buy1", {}).get("Qty"),
            bid_price_2=packet.get("Buy2", {}).get("Price"),
            bid_volume_2=packet.get("Buy2", {}).get("Qty"),
            bid_price_3=packet.get("Buy3", {}).get("Price"),
            bid_volume_3=packet.get("Buy3", {}).get("Qty"),
            bid_price_4=packet.get("Buy4", {}).get("Price"),
            bid_volume_4=packet.get("Buy4", {}).get("Qty"),
            bid_price_5=packet.get("Buy5", {}).get("Price"),
            bid_volume_5=packet.get("Buy5", {}).get("Qty"),
        )

        # Handle future to update ATM price
        if symbol == SYMBOL_NK225_MONTH and not self.gateway.rest_api.atm_price:
            if tick.last_price:
                atm_price = round(tick.last_price / 1000) * 1000
                self.gateway.rest_api.atm_price = atm_price
                self.gateway.write_log(f"[OK] 1限月 ATM {symbol}: {tick.last_price} -> {atm_price}")
                self.gateway.rest_api.create_option_symbol_settings(
                    NK225_OP_CODE,
                    NK225_OP_MONTH,
                    atm_price,
                    NK225_OP_STRIKE_SCOPE_CALL,
                    NK225_OP_STRIKE_SCOPE_PUT,
                    NK225_OP_RSS_SCOPE_CALL,
                    NK225_OP_RSS_SCOPE_PUT
                )

        if symbol == SYMBOL_NK225_MONTH2 and not self.gateway.rest_api.atm_price2:
            if tick.last_price:
                atm_price = round(tick.last_price / 1000) * 1000
                self.gateway.rest_api.atm_price2 = atm_price
                self.gateway.write_log(f"[OK] 2限月 ATM {symbol}: {tick.last_price} -> {atm_price}")
                self.gateway.rest_api.create_option_symbol_settings(
                    NK225_OP_CODE,
                    NK225_OP_MONTH2,
                    atm_price,
                    NK225_OP_STRIKE_SCOPE2_CALL,
                    NK225_OP_STRIKE_SCOPE2_PUT,
                    NK225_OP_RSS_SCOPE2_CALL,
                    NK225_OP_RSS_SCOPE2_PUT
                )

        # 过滤还没有收到合约数据前的行情推送
        contract: ContractData = symbol_contract_map.get(tick.symbol, None)
        if not contract:
            return

        if tick.last_price:
            tick.n225_vi = self.gateway.rest_rakuten_api.n225_vi
            tick.n225_vi_m1 = self.gateway.rest_rakuten_api.n225_vi_m1
            self.gateway.on_tick(copy(tick))

    # Database历史Tick数据模拟实盘行情
    def load_data(self) -> None:
        data: List[TickData] = self.load_tick_data(
            symbol='160060023',
            exchange=Exchange.JPX,
            start=datetime(2025, 2, 6),
            end=datetime(2025, 2, 7)
        )
        self.history_data.extend(data)

    @lru_cache(maxsize=999)
    def load_tick_data(
            self,
            symbol: str,
            exchange: Exchange,
            start: datetime,
            end: datetime
    ) -> List[TickData]:
        """"""
        database: BaseDatabase = get_database()

        return database.load_tick_data(
            symbol, exchange, start, end
        )

    def run_tickdata_thread(self) -> None:
        """Function run in the thread"""
        self.gateway.write_log("[OK] Database历史Tick数据模拟实盘行情线程启动")
        total_size: int = len(self.history_data)
        batch_size: int = max(int(total_size / 10), 1)
        for ix, i in enumerate(range(0, total_size, batch_size)):
            batch_data: list = self.history_data[i: i + batch_size]
            for data in batch_data:
                if self.active:
                    data.datetime = datetime.now(JAPAN_TZ)
                    data.gateway_name = self.gateway_name
                    if data.last_price:
                        self.gateway.on_tick(copy(data))
                    time.sleep(0.2) # 0.2s  5件/秒
                else:
                    break
            if not self.active:
                break

        self.gateway.write_log("[OK] Database历史Tick数据模拟实盘行情线程结束")

    def stop_tickdata_thread(self) -> None:
        """Stop tickdata_thread"""
        if not self.active:
            return
        self.active = False

    def join_tickdata_thread(self) -> None:
        """Join to wait the thread exit loop"""
        if self.thread and self.thread.is_alive():
            self.thread.join()
        self.thread = None


def rss_name_to_symbol(name: str) -> str | None:
    """楽天RSSアドインの銘柄名キーを vn.py の銘柄に直す。

        26-11-C-68000 -> nk-2611-C-68000
        26-11-F-0     -> nk-2611
        vi-n1-V-0     -> None（指数はここでは扱わない）
    """
    parts: list = name.split("-")
    if len(parts) != 4:
        return None
    year, month, put_or_call, strike = parts
    if put_or_call in ("C", "P"):
        return f"nk-{year}{month}-{put_or_call}-{strike}"
    if put_or_call == "F":
        return f"nk-{year}{month}"
    return None


class RakutenRestApi(RestClient):
    """Rakuten的REST API"""

    def __init__(self, gateway: KabusGateway) -> None:
        """构造函数"""
        super().__init__()

        self.gateway: KabusGateway = gateway
        self.gateway_name: str = gateway.gateway_name

        self.ws_rakuten_api: RakutenWebsocketApi = self.gateway.ws_rakuten_api

        # 保存用户登陆信息
        self.key: str = ""
        self.token: str = ""

        # 确保生成的orderid不发生冲突
        self.order_count: int = 2_000_000
        self.order_count_lock: Lock = Lock()
        self.connect_time: int = 0

        self.active: bool = False
        self.thread_order: threading.Thread = None
        self.lock: threading.Lock = threading.Lock()

        self.thread_open_interest: threading.Thread = None

        self.trading_future_symbol: str = "nk-YYMM"
        self.atm_price: int = 0
        self.atm_price2: int = 0
        self.n225_vi: float = 0.0
        self.n225_vi_m1: float = 0.0

        # 日経225先物・オプション取得リスト
        self.symbol_settings: list = [
            f"{NVI_CODE}-{NVI_MONTH}",
            f"{NVI_CODE_M1}-{NVI_MONTH_M1}"
        ]
        self.queried_symbol_settings: list = []
        # 登録をやり直した回数。無限に投げ直さないための歯止め。
        self.register_retry: dict = {}
        self.thread_symbol: threading.Thread = None
        # 限月ごとに、いま登録している行使価格。ATMが動いたら差分を取って、
        # 増えたぶんを登録し、減ったぶんを解除する。
        self.option_settings: dict = {}
        # 楽天RSSが全部を受け持つときだけ働く（ハンドラの先頭で判定）。
        self.gateway.event_engine.register(EVENT_ATM, self.process_atm_event)
        self.gateway.event_engine.register(EVENT_VI, self.process_vi_event)

    def process_atm_event(self, event) -> None:
        """ATM价格变动事件处理

        kabus が動いているときは、窓の内側は kabus、外側だけを楽天RSSが
        持つ（KabusRestApi._add_rss_option_settings が差分で面倒を見る）。
        こちらが出ていくと二重に登録してしまうので、楽天RSSが全部を
        受け持つときだけ動く。
        """
        if not self.gateway.rss_only():
            return

        atm: AtmData = event.data
        print(f"[OK] rakuten process_atm_event: {atm}")
        atm_price: int = atm.atm_strike
        atm_price = round(atm_price / 1000) * 1000
        chain_symbol: str = atm.chain_symbol
        chain_symbol = chain_symbol.split(".")[0]  # 去掉(nk-2601.JPX) JPX部分
        self.gateway.write_log(f"[OK] rakuten {chain_symbol} ATM価格: {atm_price}")
        if (chain_symbol == SYMBOL_NK225_MONTH) and (self.atm_price != atm_price):
            self.gateway.write_log(f"[OK] rakuten {chain_symbol} ATM価格変更: {self.atm_price} -> {atm_price}")
            self.atm_price = atm_price
            self.create_option_symbol_settings(
                NK225_OP_CODE,
                NK225_OP_MONTH,
                atm_price,
                NK225_OP_RSS_SCOPE_CALL,
                NK225_OP_RSS_SCOPE_PUT
            )
        elif (chain_symbol == SYMBOL_NK225_MONTH2) and (self.atm_price2 != atm_price):
            self.gateway.write_log(f"[OK] rakuten {chain_symbol} ATM価格変更: {self.atm_price2} -> {atm_price}")
            self.atm_price2 = atm_price
            self.create_option_symbol_settings(
                NK225_OP_CODE,
                NK225_OP_MONTH2,
                atm_price,
                NK225_OP_RSS_SCOPE2_CALL,
                NK225_OP_RSS_SCOPE2_PUT
            )

    def process_vi_event(self, event) -> None:
        """N225VI变动事件处理"""
        vi: ViData = event.data
        print(f"[OK] rakuten process_vi_event: {vi}")
        # self.n225_vi = vi.n225_vi


    def create_option_symbol_settings(
        self, symbol_code: str, month: int, atm_price: int,
        call_scope: int, put_scope: int | None = None
    ) -> None:
        """生成option symbol settings（楽天RSS側）

        こちらは休場モードで呼ばれる。板が無い時間帯は kabus のPUSHが来ない
        ので、楽天RSSがオプションを全部受け持つ。したがって幅は kabus の窓
        （NK225_OP_STRIKE_SCOPE_*）ではなく、受け持ちの全体である
        NK225_OP_RSS_SCOPE_* を渡すこと。

        call_scope … ATMより上をいくつまで取るか（コール）
        put_scope  … ATMより下をいくつまで取るか（プット）。省略したら
                     コールと同じ幅。
        """
        if put_scope is None:
            put_scope = call_scope

        # 今回欲しい銘柄の一覧。前回と比べて、増えたぶんを取りに行き、
        # 減ったぶんは受信を止める。止めないと、ATMが動くたびに登録が
        # 増え続け、アドインが2秒おきに流す行数がどんどん膨らむ。
        wanted: set = set()
        for strike_price in range(atm_price - 1000, atm_price + call_scope + 1, 1000):
            wanted.add(f"{symbol_code}-{month}-C-{strike_price}")
        for strike_price in range(atm_price + 1000, atm_price - put_scope - 1, -1000):
            wanted.add(f"{symbol_code}-{month}-P-{strike_price}")

        previous: set = self.option_settings.get(month, set())
        self.option_settings[month] = wanted

        for symbol_setting in sorted(previous - wanted):
            self.release_symbol(symbol_setting, True)

        # 生成 call option symbol strike_price in range [atm_price, atm_price + call_scope] with interval 500
        for strike_price in range(atm_price - 1000, atm_price + call_scope + 1, 1000):
            symbol_setting = f"{symbol_code}-{month}-C-{strike_price}"
            if (symbol_setting not in self.queried_symbol_settings
                    and symbol_setting not in self.symbol_settings):
                self.symbol_settings.append(symbol_setting)
            # # strike_price with interval 500
            # strike_price += 500
            # symbol_setting = f"{symbol_code}-{month}-C-{strike_price}"
            # if symbol_setting not in self.queried_symbol_settings:
            #     self.symbol_settings.append(symbol_setting)

        # 生成 put option symbol strike_price in range [atm_price, atm_price - put_scope] with interval -500
        for strike_price in range(atm_price + 1000, atm_price - put_scope - 1, -1000):
            symbol_setting = f"{symbol_code}-{month}-P-{strike_price}"
            if (symbol_setting not in self.queried_symbol_settings
                    and symbol_setting not in self.symbol_settings):
                self.symbol_settings.append(symbol_setting)
            # # strike_price with interval 500
            # strike_price -= 500
            # symbol_setting = f"{symbol_code}-{month}-P-{strike_price}"
            # if symbol_setting not in self.queried_symbol_settings:
            #     self.symbol_settings.append(symbol_setting)



    def sign(self, request: Request) -> Request:
        """生成FTX签名"""
        if request.data:
            request.data = json.dumps(request.data).encode('utf8')
        if request.headers is None:
            request.headers = {'Content-Type': 'application/json'}
        if self.token:
            request.headers['X-API-KEY'] = self.token

        return request

    def connect(
        self,
        key: str
    ) -> None:
        """连接REST服务器"""
        self.key = key

        # 生成本地委托号
        self.connect_time = (
            int(datetime.now().strftime("%y%m%d%H%M%S")) * self.order_count
        )

        # 楽天RSSが全部を受け持つときは、先物もこちらで取りに行く
        # （ふだんは kabus が先物を持っていて、ATMの基準もそちらから来る）。
        if self.gateway.rss_only():
            for s in (f"{NK225_CODE}-{NK225_MONTH}", f"{NK225_CODE}-{NK225_MONTH2}"):
                if s not in self.symbol_settings:
                    self.symbol_settings.insert(0, s)

        self.init(RAKUTEN_RSS_REST_HOST)
        self.start()

        self.gateway.write_log("[__] rakuten REST API启动")
        print("[__] rakuten REST API启动")

        self.query_token()

    def query_token(self) -> None:
        """トークン発行"""
        data: dict = {"APIPassword": self.key}

        path: str = "/rakutenapi/token"

        self.add_request(
            method="POST",
            path=path,
            callback=self.on_query_token,
            data=data,
            on_failed = self.on_query_token_failed
        )
        print("[__] rakuten query_token")

    def on_query_token(self, data: dict, request: Request) -> None:
        """トークン発行"""
        print(f"rakuten on_query_token: {data}")
        if data["ResultCode"] == 0:
            self.token = data["Token"]
            self.gateway.write_log("[OK] rakuten トークン取得")

            self.unregister_all()

            # Start the thread to process incoming data
            self.active: bool = True
            self.thread_symbol = threading.Thread(target=self.run_query_symbol_thread)
            self.thread_symbol.start()
            self.thread_open_interest = threading.Thread(
                target=self.run_query_open_interest_thread
            )
            self.thread_open_interest.start()
        else:
            self.gateway.write_log("[NG] rakuten トークン取得")

    def on_query_token_failed(self, status_code: int, request: Request):
        """トークン発行失敗"""
        msg = f"[NG] rakuten トークン発行, 状态码：{status_code}，信息：{request.response.text}"
        print(msg)
        self.gateway.write_log(msg)


    def unregister_all(self):
        """全銘柄登録解除"""
        path: str = "/rakutenapi/unregister/all"

        self.add_request(
            method="PUT",
            path=path,
            callback=self.on_unregister_all,
            on_failed=self.on_unregister_all_failed
        )
        print("[__] rakuten unregister_all")


    def on_unregister_all(self, data: dict, request: Request) -> None:
        """全銘柄登録解除成功"""
        print(f"rakuten on_unregister_all: {data}")
        self.gateway.write_log("[OK] rakuten 全銘柄登録解除")

    def on_unregister_all_failed(self, status_code: int, request: Request) -> None:
        """全銘柄登録解除失敗"""
        msg = f"[NG] rakuten 全銘柄登録解除，状态码：{status_code}，信息：{request.response.text}"
        print(msg)
        self.gateway.write_log(msg)

    def query_open_interest(self) -> None:
        """設定シートの全銘柄の建玉残高を一括で取る。

        アドインは登録銘柄しかWebsocketに流さないので、kabus が受け持って
        いる内側の行使価格は配信に乗らない。建玉は1日1回しか変わらないため、
        シート全体をRESTで読むほうが安く、取りこぼしも無い。
        """
        self.add_request(
            method="GET",
            path="/rakutenapi/openinterest",
            callback=self.on_query_open_interest,
            on_failed=self.on_query_open_interest_failed,
        )

    def on_query_open_interest(self, data: dict, request: Request) -> None:
        """建玉残高取得成功。銘柄名キーを vn.py の銘柄に直して覚える。"""
        updated: int = 0
        for name, value in (data or {}).items():
            symbol: str | None = rss_name_to_symbol(name)
            if symbol is None:
                continue
            try:
                open_interest: float = float(str(value).replace(",", ""))
            except (TypeError, ValueError):
                continue
            self.gateway.open_interest[symbol] = open_interest
            updated += 1
        self.gateway.write_log(f"[OK] rakuten 建玉残高 {updated}銘柄")

    def on_query_open_interest_failed(self, status_code: int, request: Request) -> None:
        """建玉残高取得失敗。1回だけ知らせる（アドインが古いと404になる）。"""
        if getattr(self.gateway, "_oi_failed_logged", False):
            return
        self.gateway._oi_failed_logged = True
        text: str = request.response.text if request.response is not None else ""
        self.gateway.write_log(
            f"[NG] rakuten 建玉残高の取得に失敗（{status_code}）: {text[:120]} / "
            "アドインに /rakutenapi/openinterest が無い場合は、"
            "RakutenRssVnpyAddIn を再ビルドしてください。"
        )

    def run_query_open_interest_thread(self) -> None:
        """建玉残高を定期的に引き直すスレッド。"""
        self.gateway.write_log("[__] rakuten 建玉残高取得スレッド起動")
        waited: float = OPEN_INTEREST_INTERVAL
        while self.active:
            if waited >= OPEN_INTEREST_INTERVAL:
                waited = 0.0
                self.query_open_interest()
            time.sleep(1.0)
            waited += 1.0
        self.gateway.write_log("[OK] rakuten 建玉残高取得スレッド終了")

    def query_symbol(self, symbol_setting: str) -> None:
    # def query_symbol(self, code: str, month: int, op_weekly: int=None, op_type: str=None, op_strike_price: int=None) -> None:
        """銘柄コード取得"""
        # 'http://localhost:18080/kabusapi/symbolname/{future|option|minioptionweekly}'
        # OptionCode - NK225op:日経225オプション、NK225miniop:日経225ミニオプション
        # PutOrCall - P: PUT, C: CALL
        # Result
        # 200 OK
        # {'Symbol': '130195526', 'SymbolName': '日経平均ミニオプション 25/05 2週限 プット 35500'}
        # HTTP Error 400: Bad Request
        # {'Code': 4002001, 'Message': '銘柄が見つからない'}
        # split the string into parts
        parts = symbol_setting.split("-")
        code = parts[0]  # NK225mini, NK225op, NVI
        month = parts[1]  # 2506, vin1, vim1

        # DerivMonth: 限月はyyyyMM形式で指定します。0を指定した場合、直近限月となります。
        deriv_month = month[0:2] + "-" + month[2:4]  # '26-01', 'vi-n1', 'vi-m1'
        if code in ['NK225', 'NK225mini', 'NK225micro']:
            op_type               = "F"        # Future
            op_strike_price       = "0"
        elif code in ['NK225op', 'NK225miniop']:
            op_type               = parts[2]   # P, C
            op_strike_price       = parts[3]
        elif code in ['NVI']:
            op_type               = "V"        # Volatility Index
            op_strike_price       = "0"
        elif code in ['NVI_M1']:
            op_type               = "V"        # Volatility Index
            op_strike_price       = "1"
        elif code in ['VIX']:
            op_type               = "V"        # VIX Index
            op_strike_price       = "0"

        name = deriv_month + "-" + op_type + "-" + op_strike_price
        path: str = f"/rakutenapi/symbolname/{name}"

        self.add_request(
            method="GET",
            path=path,
            callback=self.on_query_symbol,
            on_failed=self.on_query_symbol_failed,
            extra=symbol_setting
        )
        print(f"[__] rakuten symbol: {symbol_setting}")
        self.gateway.write_log("[__] rakuten symbol: " + symbol_setting)

    def run_query_symbol_thread(self) -> None:
        """Function run in the thread"""
        self.gateway.write_log("[__] rakuten Symbol取得スレッド起動")
        # symbol_setting = self.symbol_settings.pop(0)
        # self.query_symbol(symbol_setting)
        while self.active:
            time.sleep(0.2)
            if self.symbol_settings:
                symbol_setting = self.symbol_settings.pop(0)
                self.query_symbol(symbol_setting)
        self.gateway.write_log("[OK] rakuten Symbol取得スレッド終了")

    def stop_query_order(self) -> None:
        """Stop query_order"""
        if not self.active:
            return
        self.active = False

    def join_query_order(self) -> None:
        """Join to wait the thread exit loop"""
        if self.thread_symbol and self.thread_symbol.is_alive():
            self.thread_symbol.join()
        self.thread_symbol = None


    def get_symbol_from_setting(self, symbol_setting: str) -> str:
        """从symbol_command中获取symbol"""
        parts = symbol_setting.split("-")
        parts[0] = "nk"
        # partsを結合してsymbolを作成
        symbol = "-".join(parts)
        return symbol

    def on_query_symbol(self, data: dict, request: Request) -> None:
        """銘柄コード取得成功"""
        symbol_setting = request.extra # ex. NK225op-2512-P-47000
        self.queried_symbol_settings.append(symbol_setting)

        symbol_kbs = data["Symbol"] # ex. 180247018
        symbol = self.get_symbol_from_setting(symbol_setting) # ex. nk-2512-P-47000
        SYMBOL_VT2KBS[symbol] = symbol_kbs
        msg = f"[OK] rakuten symbol: {symbol_setting} -> {symbol_kbs}"
        self.gateway.write_log(msg)
        print(f"rakuten on_query_symbol: {symbol_setting} {data}")
        # 銘柄情報取得
        self.query_contract(symbol)
        self.register_symbol(symbol)


    def on_query_symbol_failed(self, status_code: int, request: Request):
        """銘柄コード取得失敗"""
        symbol_setting = request.extra
        msg = f"[NG] rakuten symbol: {symbol_setting}，状态码：{status_code}，信息：{request.response.text}"
        print(msg)
        self.gateway.write_log(msg)
        # "Code":4002001 "Message":"銘柄が見つからない"
        # strike_price with interval 500 is not found, exit without retry
        if request.response.text.find("4002001") != -1:
            return
        # retry query symbol
        time.sleep(0.2)
        self.query_symbol(symbol_setting)


    def query_contract(self, symbol: str) -> None:
        """銘柄情報取得"""
        # 'http://localhost:18080/kabusapi/symbol/160060023@2?addinfo=false'
        symbol_ksb = SYMBOL_VT2KBS.get(symbol, None)
        if symbol_ksb is None:
            self.gateway.write_log(f"[NG] rakuten 銘柄情報取得 銘柄コード変換：{symbol}")
            return

        path: str = f"/rakutenapi/symbol/{symbol_ksb}"

        self.add_request(
            method="GET",
            path=path,
            callback=self.on_query_contract,
            on_failed=self.on_query_contract_failed,
            extra=symbol
        )
        print(f"[__] rakuten query_contract: {symbol}")
        self.gateway.write_log("[__] rakuten contract: " + symbol)

    def on_query_contract(self, data: dict, request: Request):
        """銘柄情報取得成功"""
        print(f"rakuten on_query_contract: {data}")
        symbol = request.extra
        contract: ContractData = ContractData(
            symbol=symbol,
            exchange=Exchange.JPX,
            name=data["SymbolName"],
            pricetick=5.0,
            size=1,
            min_volume=float(data["TradingUnit"]),
            product=Product.FUTURES,  # 先物に固定
            net_position=False,
            history_data=False,
            gateway_name=self.gateway_name,
        )

        # 期权相关
        strike_price = float(data.get("StrikePrice", 0))
        if strike_price:
            product_id   = "nk_o"              # 'nk_o'
            deriv_month  = data["DerivMonth"]  # '26-01'
            deriv_month  = deriv_month[0:2] + deriv_month[3:5]   # '2601'
            deriv_weekly = data.get("DerivWeekly", None) # No Data
            # 获取期权标的
            underlyer    = f"nk-{deriv_month}"                   # nk-2601
            # 期权周限月
            # if deriv_weekly is not None:
            #     underlyer = f"{underlyer}-{deriv_weekly}"        # nk-2505-3
            contract.product = Product.OPTION                    # 期权
            contract.option_portfolio = product_id               # ProductID:         nk_o            # (portfolio)
            contract.option_underlying = underlyer               # UnderlyingInstrID: nk-2506         # (chain)
            contract.option_type = OPTIONTYPE_RKT2VT.get(data["PutOrCall"], None)
            contract.option_strike = float(data["StrikePrice"])
            contract.option_index = str(data["StrikePrice"])
            contract.option_expiry = datetime.strptime(str(data["TradeEnd"]), "%Y/%m/%d")
            contract.option_listed = contract.option_expiry - timedelta(days=60)  # 60日前に設定
        else:
            contract.product = Product.FUTURES
            deriv_month  = data["DerivMonth"]  # '26-01'
            deriv_month  = deriv_month[0:2] + deriv_month[3:5]   # '2601'
            underlyer    = f"nk-{deriv_month}"                   # nk-2601
            contract.option_underlying = underlyer               # UnderlyingInstrID: nk-2601  # (chain)


        self.gateway.on_contract(contract)

        symbol_contract_map[contract.symbol] = contract

        self.gateway.write_log("[OK] rakuten contract: " + contract.symbol)
        # Tickデータ受信登録
        # time.sleep(0.2)
        # self.register_symbol(symbol)

    def on_query_contract_failed(self, status_code: int, request: Request):
        """銘柄情報取得失敗"""
        symbol = request.extra
        msg = f"[NG] rakuten contract: {symbol}，状态码：{status_code}，信息：{request.response.text}"
        print(msg)
        self.gateway.write_log(msg)
        # "Code":4002001 "Message":"銘柄が見つからない"
        # strike_price with interval 500 is not found, exit without retry
        if request.response.text.find("4002001") != -1:
            return
        # retry query contract
        time.sleep(0.2)
        self.query_contract(symbol)


    def ensure_symbol(self, symbol_setting: str) -> None:
        """この銘柄を楽天RSSで受けられる状態にする。

        まだ引いていなければ取得待ちの列に積む。すでに引いてあるなら、kabus
        側の登録解除で契約が消えている場合があるので、契約を引き直して受信
        登録をやり直す（RSSには1銘柄ずつの解除APIが無いので、重複登録は
        受信側で捨てる）。
        """
        if symbol_setting in self.symbol_settings:
            return

        if symbol_setting in self.queried_symbol_settings:
            symbol: str = self.get_symbol_from_setting(symbol_setting)
            if SYMBOL_VT2KBS.get(symbol):
                self.query_contract(symbol)
                self.register_symbol(symbol)
                return
            # 銘柄コードが取れていない＝引き直しが要る
            self.queried_symbol_settings.remove(symbol_setting)

        self.symbol_settings.append(symbol_setting)

    def on_error(self, exc, value, tb, request=None) -> None:
        """リクエストで例外。UIのログにも出す（基底は print だけ）。"""
        if issubclass(exc, ConnectionError) or "ConnectionError" in exc.__name__:
            self.warn_rss_down(f"REST {RAKUTEN_RSS_REST_HOST}")
            return
        self.gateway.write_log(f"[NG] rakuten REST 例外: {exc.__name__}: {value}")
        super().on_error(exc, value, tb, request)

    def warn_rss_down(self, where: str) -> None:
        """RSSに繋がらないことを一度だけ知らせる。"""
        if getattr(self.gateway, "_rss_down_logged", None) == where:
            return
        self.gateway._rss_down_logged = where
        self.gateway.write_log(
            f"[NG] 楽天RSSに接続できません（{where}）。"
            "Excel と vnpy_rakuten_rss_option.xlsm を開いてアドインを"
            "起動してください。使わない場合は接続設定の rakuten_rss を"
            "False にしてください。"
        )

    def release_symbol(self, symbol_setting: str, drop_contract: bool) -> None:
        """この銘柄を楽天RSSの受信から外す。

        drop_contract が True なら、kabus 側も持っていない＝もうどこからも
        来ない銘柄なので、契約と OptionMaster の建玉行も片づける。
        """
        symbol: str = self.get_symbol_from_setting(symbol_setting)
        if symbol_setting in self.queried_symbol_settings:
            self.queried_symbol_settings.remove(symbol_setting)
        if symbol_setting in self.symbol_settings:
            self.symbol_settings.remove(symbol_setting)
        self.register_retry.pop(symbol, None)

        self.unregister_symbol(symbol)

        if not drop_contract:
            return
        if symbol in symbol_contract_map:
            del symbol_contract_map[symbol]
        event = Event(EVENT_OPTION_INSTRUMENT_REMOVE, f"{symbol}.JPX")
        self.gateway.event_engine.put(event)

    def unregister_symbol(self, symbol: str):
        """Tickデータ受信解除"""
        symbol_ksb = SYMBOL_VT2KBS.get(symbol, None)
        if symbol_ksb is None:
            self.gateway.write_log(f"[NG] rakuten Tickデータ受信解除 銘柄コード変換：{symbol}")
            return

        market = '2'
        data = {'Symbols': [{'Symbol': symbol_ksb, 'Exchange': market}]}

        self.add_request(
            method="PUT",
            path="/rakutenapi/unregister",
            callback=self.on_unregister_symbol,
            data=data,
            on_failed=self.on_unregister_failed,
            extra=symbol
        )
        print(f"[__] rakuten unregister_symbol: {symbol}")
        self.gateway.write_log("[__] rakuten unregister: " + symbol)

    def on_unregister_symbol(self, data: dict, request: Request) -> None:
        """Tickデータ受信解除成功"""
        msg = (f"[OK] rakuten unregister: {request.extra} "
               f"(count={len(data.get('RegistList', []))})")
        print(msg)
        self.gateway.write_log(msg)

    def on_unregister_failed(self, status_code: int, request: Request) -> None:
        """Tickデータ受信解除失敗。投げ直さない（登録が無いだけのことが多い）。"""
        text: str = request.response.text if request.response is not None else ""
        msg = f"[NG] rakuten unregister: {request.extra}，状态码：{status_code}，信息：{text}"
        print(msg)
        self.gateway.write_log(msg)

    def register_symbol(self, symbol: str):
        """Tickデータ受信登録"""
        symbol_ksb = SYMBOL_VT2KBS.get(symbol, None)
        if symbol_ksb is None:
            self.gateway.write_log(f"[NG] rakuten Tickデータ受信登録 銘柄コード変換：{symbol}")
            return

        # symbol = '160060023'
        market = '2' # 1: 東証、3: 名証、5: 福証、6: 札証、2: 日通し、23: 日中、24: 夜間
        data = {'Symbols':
            [
                {'Symbol': symbol_ksb, 'Exchange': market}
            ]}

        path: str = "/rakutenapi/register"

        self.add_request(
            method="PUT",
            path=path,
            callback=self.on_register_symbol,
            data=data,
            on_failed=self.on_register_failed,
            extra=symbol
        )
        print(f"[__] rakuten register_symbol: {symbol}")
        self.gateway.write_log("[__] rakuten register: " + symbol)


    def on_register_symbol(self, data: dict, request: Request) -> None:
        """Tickデータ受信登録成功"""
        print(f"rakuten on_register_symbol: count={len(data['RegistList'])}")
        # for s in data["RegistList"]:
        #     pprint.pprint(s)

        symbol = request.extra
        self.gateway.write_log("[OK] rakuten register " + symbol + f" (count={len(data['RegistList'])})")


    def on_register_failed(self, status_code: int, request: Request) -> None:
        """Tickデータ受信登録失敗"""
        symbol = request.extra
        text: str = request.response.text if request.response is not None else ""
        msg = f"[NG] rakuten register: {symbol}，状态码：{status_code}，信息：{text}"
        print(msg)
        self.gateway.write_log(msg)

        # 無限に投げ直さない（Excelのアドインが落ちていると永久に失敗する）
        count: int = self.register_retry.get(symbol, 0) + 1
        self.register_retry[symbol] = count
        if count > MAX_REGISTER_RETRY:
            self.register_retry.pop(symbol, None)
            self.gateway.write_log(
                f"[NG] rakuten 登録を{MAX_REGISTER_RETRY}回で諦めます: {symbol}"
            )
            return

        time.sleep(0.2)
        self.register_symbol(symbol)

    def on_failed(self, status_code: int, request: Request) -> None:
        """失败回报"""
        msg = f"[NG] rakuten 状态码：{status_code}，信息：{request.response.text}"
        print(msg)
        self.gateway.write_log(msg)



class RakutenWebsocketApi(WebsocketClient):
    """Rakuten RSS交易Websocket API"""

    def __init__(self, gateway: KabusGateway) -> None:
        """构造函数"""
        super().__init__()

        self.gateway: KabusGateway = gateway
        self.gateway_name: str = gateway.gateway_name

        self.subscribed: Dict[str, SubscribeRequest] = {}

        self.start_time = datetime.utcnow().date()
        self.count = 0
        # heartbeat を送れなかったことを知らせ済みか（繋がり直したら戻す）
        self.ping_failed: bool = False

        # Database历史Tick数据模拟实盘行情
        self.history_data: list = []
        self.active: bool = False
        self.thread: threading.Thread = None
        self.lock: threading.Lock = threading.Lock()

    def connect(
        self,
        api_key: str
    ) -> None:
        """连接Websocket交易频道"""
        self.api_key = api_key
        self.init(RAKUTEN_RSS_WEBSOCKET_HOST)
        self.start()

        self.gateway.write_log("[__] rakuten 時価Websocket 接続")

        # Database历史Tick数据模拟实盘行情
        # self.load_data()
        # self.active: bool = True
        # self.thread = threading.Thread(target=self.run_tickdata_thread)
        # self.thread.start()

    def on_error(self, e: Exception) -> None:
        """Websocketで例外。UIのログにも出す（基底は print だけ）。"""
        if isinstance(e, (ConnectionRefusedError, OSError)):
            self.gateway.rest_rakuten_api.warn_rss_down(
                f"Websocket {RAKUTEN_RSS_WEBSOCKET_HOST}"
            )
            return
        self.gateway.write_log(f"[NG] rakuten Websocket 例外: {e}")
        super().on_error(e)

    def on_connected(self) -> None:
        """连接成功回报"""
        self.gateway.write_log("[OK] rakuten 時価Websocket 接続")
        self.gateway._rss_down_logged = None     # 繋がったので次回また出す
        self.ping_failed = False

        # self.ping()

        for req in list(self.subscribed.values()):
            self.resubscribe(req)


    def on_disconnected(self, status_code: int = 0, msg: str = "") -> None:
        """切断回报（引数は基底に合わせる）。"""
        self.gateway.write_log(
            f"[OK] rakuten 時価Websocket 切断 (code={status_code} {msg})"
        )


    def subscribe(self, req: SubscribeRequest) -> None:
        """订阅行情"""
        if req.symbol not in symbol_contract_map:
            self.gateway.write_log(f"[NG] rakuten 找不到该合约代码{req.symbol}")
            return

        if req.vt_symbol in self.subscribed:
            return

        self.subscribed[req.vt_symbol] = req


    def unsubscribe(self, req: SubscribeRequest) -> None:
        """取消订阅行情"""
        if req.symbol not in symbol_contract_map:
            self.gateway.write_log(f"[NG] rakuten 找不到该合约代码{req.symbol}")
            return

        if req.vt_symbol in self.subscribed:
            self.subscribed.pop(req.vt_symbol)

    def resubscribe(self, req: SubscribeRequest) -> None:
        """重连后订阅行情"""
        if req.symbol not in symbol_contract_map:
            self.gateway.write_log(f"[NG] rakuten 找不到该合约代码{req.symbol}")
            return

        self.subscribed[req.vt_symbol] = req


    def ping(self) -> None:
        """发送心跳

        切断された直後は wsapp が残ったままソケットだけ死んでいることが
        あり、そこへ送ると ConnectionResetError が飛ぶ。これはタイマー
        イベントの中で起きるので、素通しするとイベントエンジンごと落ちる。

        再接続は WebsocketClient が run_forever(reconnect=1) で自前で
        やるので、ここでは送れないことを一度知らせて見送るだけでよい。
        """
        wsapp = self.wsapp
        if wsapp is None or getattr(wsapp, "sock", None) is None:
            self._warn_ping("まだ繋がっていません")
            return

        try:
            self.send_packet({'op': 'ping'})
        except Exception as exc:
            self._warn_ping(f"{type(exc).__name__}: {exc}")
            return

        self.ping_failed = False

    def _warn_ping(self, reason: str) -> None:
        """pingを送れないことを一度だけ知らせる（毎回出すとログが埋まる）。"""
        if self.ping_failed:
            return
        self.ping_failed = True
        self.gateway.write_log(
            f"[NG] rakuten 時価Websocket heartbeat 見送り（{reason}）。再接続を待ちます。"
        )


    def on_packet(self, packet: Any) -> None:
        """推送数据回报"""
        # print(f"rakuten on_packet: {packet}")

        if not packet or not isinstance(packet, dict):
            return

        symbol_kbs = packet.get('Symbol')
        if not symbol_kbs:
            return

        symbol = symbol_kbs2vt(SYMBOL_VT2KBS, symbol_kbs)
        if symbol is None:
            self.gateway.write_log(f"[NG] rakuten 推送数据 銘柄コード変換：{symbol_kbs}")
            return

        # 建玉残高は kabus のPUSHに無いので、捨てる前に取り出して覚える。
        # 配信に入っていない（アドインが古い）ときは何もしない。
        open_interest_text = packet.get("OpenInterest")
        if open_interest_text not in (None, ""):
            try:
                self.gateway.open_interest[symbol] = float(
                    str(open_interest_text).replace(",", "")
                )
            except ValueError:
                pass

        # kabus に登録されている銘柄は、そちらの速いPUSHで受けている。RSSは
        # 2秒おきなので、同じ銘柄を両方から入れると遅い値で上書きしてしまう。
        if self.gateway.rest_api.serves_symbol(symbol):
            return

        # if symbol != self.gateway.rest_api.trading_future_symbol:
        #     print(f"on_packet: {packet}")
        last_price = None
        bid_price_1  = float(packet.get("Buy1_Price"))
        bid_volume_1 = float(packet.get("Buy1_Qty"))
        ask_price_1  = float(packet.get("Sell1_Price"))
        ask_volume_1 = float(packet.get("Sell1_Qty"))

        if bid_price_1 and ask_price_1 and (ask_price_1 - bid_price_1 >= 45):
            # 点差过大: 休場モードでは CurrentPrice を使用 (先物/オプション)
            if getattr(self.gateway, "market_closed_mode", False):
                last_price = float(packet.get("CurrentPrice"))
            elif self.gateway.rss_only():
                # 楽天RSSしか供給元が無いので捨てない。捨てると次が来ず、
                # 板の広い深いOTMの値がその時間ずっと止まったままになる。
                # 下の加重中値で、広いなりの値を入れる。
                pass
            else:
                # 过滤点差过大的期权行情
                # （kabus が同じ銘柄をもっと速いPUSHで送ってくるので、
                #   ここで捨てても値は止まらない。）
                contract: ContractData = symbol_contract_map.get(symbol, None)
                if contract and contract.product == Product.OPTION:
                    return

        if last_price is None and bid_price_1 and ask_price_1 and bid_volume_1 and ask_volume_1:
            total_volume = bid_volume_1 + ask_volume_1
            if total_volume:
                last_price = bid_price_1 + (ask_price_1 - bid_price_1) * bid_volume_1 / total_volume
        if last_price is None:
            last_price = float(packet.get("CurrentPrice"))

        if getattr(self.gateway, "market_closed_mode", False) and last_price:
            bid_price_1 = last_price
            ask_price_1 = last_price

        volume = float(packet.get("TradingVolume"))
        turnover = float(packet.get("TradingValue"))

        open_price = float(packet.get("OpeningPrice"))
        if not open_price:
            open_price = last_price
        high_price = float(packet.get("HighPrice"))
        if not high_price:
            high_price = last_price
        low_price = float(packet.get("LowPrice"))
        if not low_price:
            low_price = last_price

        tick: TickData = TickData(
            gateway_name=self.gateway_name,
            symbol=symbol,
            exchange=Exchange.JPX,
            datetime=datetime.now(JAPAN_TZ),

            name=packet.get("SymbolName"),
            volume=volume,
            turnover=turnover,
            open_price=open_price,
            high_price=high_price,
            low_price=low_price,
            pre_close=float(packet.get("PreviousClose")),
            last_price=last_price,
            last_volume=volume,
            open_interest=self.gateway.open_interest.get(symbol, 0),

            ask_price_1=ask_price_1,
            ask_volume_1=ask_volume_1,

            bid_price_1=bid_price_1,
            bid_volume_1=bid_volume_1,

        )

        # Handle future to update ATM price
        if symbol == SYMBOL_NK225_MONTH and not self.gateway.rest_rakuten_api.atm_price:
            if tick.last_price:
                atm_price = round(tick.last_price / 1000) * 1000
                self.gateway.rest_rakuten_api.atm_price = atm_price
                self.gateway.write_log(f"[OK] rakuten 1限月 ATM {symbol}: {tick.last_price} -> {atm_price}")
                self.gateway.rest_rakuten_api.create_option_symbol_settings(
                    NK225_OP_CODE,
                    NK225_OP_MONTH,
                    atm_price,
                    NK225_OP_RSS_SCOPE_CALL,
                    NK225_OP_RSS_SCOPE_PUT
                )

        if symbol == SYMBOL_NK225_MONTH2 and not self.gateway.rest_rakuten_api.atm_price2:
            if tick.last_price:
                atm_price = round(tick.last_price / 1000) * 1000
                self.gateway.rest_rakuten_api.atm_price2 = atm_price
                self.gateway.write_log(f"[OK] rakuten 2限月 ATM {symbol}: {tick.last_price} -> {atm_price}")
                self.gateway.rest_rakuten_api.create_option_symbol_settings(
                    NK225_OP_CODE,
                    NK225_OP_MONTH2,
                    atm_price,
                    NK225_OP_RSS_SCOPE2_CALL,
                    NK225_OP_RSS_SCOPE2_PUT
                )

        # 过滤还没有收到合约数据前的行情推送
        contract: ContractData = symbol_contract_map.get(tick.symbol, None)
        if not contract:
            return

        if symbol == SYMBOL_NVI_MONTH:
            if tick.last_price:
                self.gateway.rest_rakuten_api.n225_vi = tick.last_price
                tick.n225_vi = tick.last_price
                self.gateway.on_tick(copy(tick))
                # prev_n225_vi = self.gateway.rest_rakuten_api.n225_vi
                # if prev_n225_vi == 0:
                #     self.gateway.rest_rakuten_api.n225_vi = tick.last_price
                # if abs(tick.last_price - prev_n225_vi) < 1.2:
                #     self.gateway.rest_rakuten_api.n225_vi = tick.last_price
                #     tick.n225_vi = tick.last_price
                #     self.gateway.on_tick(copy(tick))
        elif symbol == SYMBOL_NVI_MONTH_M1:
            if tick.last_price:
                self.gateway.rest_rakuten_api.n225_vi_m1 = tick.last_price
                tick.n225_vi_m1 = tick.last_price
                self.gateway.on_tick(copy(tick))
        else:
            if tick.last_price:
                tick.n225_vi = self.gateway.rest_rakuten_api.n225_vi
                tick.n225_vi_m1 = self.gateway.rest_rakuten_api.n225_vi_m1
                self.gateway.on_tick(copy(tick))


def change_datetime(created_time: str) -> datetime:
    """更改时区"""
    # "RecvTime":"2025-02-05T03:55:01.0588722+09:00"
    # %fでは6桁までしか対応
    dt = datetime.strptime(created_time[:-7], "%Y-%m-%dT%H:%M:%S.%f")
    dt: datetime = JAPAN_TZ.localize(dt)
    return dt
    # created_time = created_time.replace(tzinfo=timezone.utc)
    # created_time = created_time.astimezone(pytz.timezone(str(CHINA_TZ)))
    # return created_time


def generate_datetime(timestamp: str) -> datetime:
    """生成时间"""
    # "CurrentPriceTime": "2025-02-05T03:09:43+09:00"
    dt = datetime.strptime(timestamp[:-6], "%Y-%m-%dT%H:%M:%S")
    # dt: datetime = datetime.strptime(str(timestamp), "%Y-%m-%dT%H:%M:%S%z")
    dt: datetime = JAPAN_TZ.localize(dt)
    return dt
