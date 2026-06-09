import os
import sys
import csv
import subprocess
import time
import math
import traceback
from datetime import datetime, timedelta, timezone
import xml.etree.ElementTree as ET

# ═══════════════════════════════════════════════════════════════
# AUTO-INSTALLER & BULLETPROOF IMPORTS
# ═══════════════════════════════════════════════════════════════
def auto_install():
    print("\n" + "="*60)
    print("🛠️  AUTO-INSTALLING MISSING LIBRARIES...")
    print("="*60)
    print(f"Targeting specific Python at: {sys.executable}")
    print("Please wait a minute while we download the required files...\n")
    try:
        packages = ["rich", "requests", "pandas", "numpy", "MetaTrader5"]
        subprocess.check_call([sys.executable, "-m", "pip", "install"] + packages)
        print("\n✅ SUCCESS! All libraries installed properly.")
        print("Restarting the bot in 3 seconds...")
        time.sleep(3)
    except Exception as e:
        print(f"\n❌ Auto-install failed. Error: {e}")
        input("Press Enter to exit...")
        sys.exit()

try:
    import numpy as np
    import pandas as pd
    import MetaTrader5 as mt5
    import requests
    from rich.live import Live
    from rich.layout import Layout
    from rich.panel import Panel
    from rich.table import Table
    from rich.text import Text
    from rich.console import Console
    from rich.align import Align
except ImportError:
    auto_install()
    import numpy as np
    import pandas as pd
    import MetaTrader5 as mt5
    import requests
    from rich.live import Live
    from rich.layout import Layout
    from rich.panel import Panel
    from rich.table import Table
    from rich.text import Text
    from rich.console import Console
    from rich.align import Align

# ═══════════════════════════════════════════════════════════════
# SPYRO GOLD FIBONACCI 5M MASTER CONFIGURATION
# ═══════════════════════════════════════════════════════════════
SYMBOL          = "XAUUSD-VIP"
TIMEFRAME_M5    = mt5.TIMEFRAME_M5   # ✅ FIXED: True 5-minute
TIMEFRAME_H1    = mt5.TIMEFRAME_M15   # ✅ FIXED: True 1-hour

# Signal & Filters
ALMA_PERIOD     = 9
ALMA_SIGMA      = 6
ALMA_OFFSET     = 0.85
ADX_PERIOD      = 14
ADX_MIN         = 20       
ATR_PERIOD      = 14          
H1_EMA_FAST     = 21
H1_EMA_SLOW     = 55   

# Session Settings
USE_SESSION_FILTER = False
SESSION_START      = 0
SESSION_END        = 23

# Risk & Lot sizing
RISK_PCT           = 2.5
USE_FIXED_LOT      = True
FIXED_LOT_SIZE     = 0.03

# ═══════════════════════════════════════════════════════════════
# FIBONACCI 5M STRATEGY - COMPLETE CONFIGURATION
# ═══════════════════════════════════════════════════════════════
FIB_LEVELS = {
    'EXTENSION_618': -0.618,    # TP3 - Maximum runner (20%)
    'EXTENSION_272': -0.272,    # TP2 - Extended target (30%)
    'SWING_HIGH': 0.000,        # TP1 - Capital preservation (50%)
    'FIB_382': 0.382,           # Trail Level 1 anchor
    'FIB_500': 0.500,           # Midpoint equilibrium / Trail Level 2
    'FIB_618': 0.618,           # Golden Ratio - Critical validation
    'SWING_LOW': 1.000          # Initial SL origin
}

# Trailing Stop Settings
TRAIL_START_PROFIT    = 15.0        # $15 profit before trailing activates
FIB_TRAIL_LEVEL      = 0.382       # Trail at 61.8% retracement
FIB_LOOKBACK         = 10          # Swing pivot lookback bars
FIB_MIN_ATR_MULT     = 1.5         # Minimum stop distance from entry

# ✅ FIXED: Gold Point Math (1 point = $0.01 on standard XAUUSD)
MIN_TRAIL_DIST_POINTS = 250        # 250 points = $2.50 USD buffer
SL_BUFFER_POINTS      = 50         # 3-5 pip structural buffer (50 points)

# Scale-Out Percentages (must sum to 100%)
TP1_PERCENT = 50    # Close 50% at 0.000 Fibonacci
TP2_PERCENT = 30    # Close 30% at -0.272 Extension
TP3_PERCENT = 20    # Close 20% at -0.618 Extension (runner)

# Emergency Exit Rules
FIB_500_BREACH_ENABLED = True      # Exit if 5M candle closes past 0.500
TIME_DECAY_CANDLES     = 2         # 6 candles (30 min) without TP1
TIME_DECAY_MINUTES     = 10        # Time decay threshold

# Risk Alignment
ATR_STOP_MULTIPLIER = FIB_MIN_ATR_MULT

MAX_LOTS        = 10.0
MIN_LOTS        = 0.01
MAGIC           = 777
RECOVERY_EXTRA  = 1.0

# News Management
NEWS_PRE_MINS     = 30             
NEWS_POST_MINS    = 15             
NEWS_OFFSET_HOURS = 0             
NEWS_REFRESH_HOURS= 12            
STOP_ALGO_DURING_NEWS   = True     
CLOSE_OPEN_BEFORE_NEWS  = True     
CLOSE_PENDING_BEFORE_NEWS = True   
CLOSE_ZERO_PROFIT       = True     
CLOSE_PROFIT_THRESHOLD  = 1.0      
NEWS_PRE_ZERO_MINS      = 60       
CLOSE_CHARTS            = False    
SEND_NOTIFICATION       = True     
SEND_ALERT              = True     
CHECK_INTERVAL  = 1.0    

# Daily Protection
DAILY_LOSS_LIMIT_PCT = 50.0      
MAX_TRADES_PER_DAY   = 100

# File Logging
LOG_FILE = "spyro_gold.log"
RECOVERY_CSV = "spyro_recovery.csv"

# ═══════════════════════════════════════════════════════════════
# GLOBAL STATE VARIABLES
# ═══════════════════════════════════════════════════════════════
console = Console()
EVENT_LOG = []
UPCOMING_NEWS = []
BOT_STATE = "INITIALIZING"
last_trade_bar = None
market_data = {"adx": 0.0, "h1_trend": "WAITING", "alma_status": "SCANNING", "atr": 0.0}

# Fibonacci Trading State
fib_trail_stops = {}          # ticket -> current stop price
fib_entry_swings = {}         # ticket -> swing high/low at entry
fib_tp_levels = {}            # ticket -> dict of all TP price levels
fib_position_state = {}       # ticket -> scale-out & time decay tracking
_last_stop_log_time = {}      # throttle logging per ticket

_daily_open_balance = None
_trades_today = 0
_last_trade_date = None
_news_shutdown_done = False
UNRECOVERED_LOSSES = []

# ═══════════════════════════════════════════════════════════════
# RECOVERY LOGIC - CSV PERSISTENCE
# ═══════════════════════════════════════════════════════════════
def load_recovery_csv():
    global UNRECOVERED_LOSSES
    if not os.path.exists(RECOVERY_CSV):
        log_event("No recovery CSV found. Starting fresh.", "INFO")
        return
    try:
        with open(RECOVERY_CSV, 'r', newline='') as f:
            reader = csv.reader(f)
            next(reader, None)
            UNRECOVERED_LOSSES = []
            for row in reader:
                if row and len(row) >= 5:
                    ticket = int(row[0])
                    loss_amount = float(row[1])
                    date = row[2]
                    symbol = row[3]
                    recovered = row[4].strip().lower() == 'true'
                    if not recovered:
                        UNRECOVERED_LOSSES.append({
                            'ticket': ticket, 'amount': loss_amount,
                            'date': date, 'symbol': symbol
                        })
        log_event(f"Loaded {len(UNRECOVERED_LOSSES)} unrecovered losses.", "SUCCESS")
        if UNRECOVERED_LOSSES:
            total = sum(l['amount'] for l in UNRECOVERED_LOSSES)
            log_event(f"Total unrecovered: ${total:.2f}", "WARN")
    except Exception as e:
        log_event(f"Error loading recovery CSV: {e}", "ERROR")

def save_loss_to_csv(ticket, loss_amount):
    try:
        file_exists = os.path.exists(RECOVERY_CSV)
        with open(RECOVERY_CSV, 'a', newline='') as f:
            writer = csv.writer(f)
            if not file_exists:
                writer.writerow(['Ticket', 'Loss_Amount', 'Date', 'Symbol', 'Recovered'])
            writer.writerow([ticket, f"{loss_amount:.2f}",
                           datetime.now().strftime("%Y-%m-%d %H:%M:%S"), SYMBOL, 'False'])
        log_event(f"Saved loss ${loss_amount:.2f} (Ticket #{ticket}) to CSV.", "WARN")
    except Exception as e:
        log_event(f"Error saving loss to CSV: {e}", "ERROR")

def mark_loss_recovered(ticket, recovery_profit):
    try:
        if not os.path.exists(RECOVERY_CSV): return
        rows = []
        with open(RECOVERY_CSV, 'r', newline='') as f:
            reader = csv.reader(f)
            rows = list(reader)
        modified = False
        for i, row in enumerate(rows):
            if i == 0: continue
            if row and int(row[0]) == ticket and row[4].strip().lower() == 'false':
                rows[i][4] = 'True'
                modified = True
                log_event(f"Marked loss #{ticket} as recovered (${recovery_profit:.2f})", "SUCCESS")
                break
        if modified:
            with open(RECOVERY_CSV, 'w', newline='') as f:
                writer = csv.writer(f)
                writer.writerows(rows)
    except Exception as e:
        log_event(f"Error marking loss recovered: {e}", "ERROR")

def get_total_unrecovered():
    return sum(loss['amount'] for loss in UNRECOVERED_LOSSES)

# ═══════════════════════════════════════════════════════════════
# LOGGING & DAILY TRACKING
# ═══════════════════════════════════════════════════════════════
def log_event(message, level="INFO"):
    timestamp = datetime.now().strftime("%H:%M:%S")
    color = "green" if level == "SUCCESS" else "red" if level == "ERROR" else "yellow" if level == "WARN" else "white"
    EVENT_LOG.append(f"[{timestamp}] [{color}]{message}[/{color}]")
    if len(EVENT_LOG) > 8: EVENT_LOG.pop(0)
    try:
        with open(LOG_FILE, "a", encoding="utf-8") as f:
            f.write(f"[{datetime.now().strftime('%Y-%m-%d %H:%M:%S')}] [{level}] {message}\n")
    except: pass

def reset_daily_tracking_if_new_day():
    global _daily_open_balance, _trades_today, _last_trade_date
    today = datetime.now().date()
    if _last_trade_date != today:
        acc = mt5.account_info()
        if acc:
            _daily_open_balance = acc.balance
            from_t = datetime(today.year, today.month, today.day)
            history = mt5.history_deals_get(from_t, datetime.now())
            _trades_today = sum(1 for d in history if history and d.magic == MAGIC 
                              and d.deal_type in [mt5.DEAL_TYPE_BUY, mt5.DEAL_TYPE_SELL]) if history else 0
            _last_trade_date = today
            log_event(f"New day. Balance: ${_daily_open_balance:,.2f}, Trades: {_trades_today}", "INFO")

def is_daily_loss_limit_hit():
    if _daily_open_balance is None: return False
    acc = mt5.account_info()
    if not acc: return False
    return (_daily_open_balance - acc.equity) / _daily_open_balance * 100 >= DAILY_LOSS_LIMIT_PCT

def is_max_trades_reached():
    return _trades_today >= MAX_TRADES_PER_DAY

# ═══════════════════════════════════════════════════════════════
# NEWS FETCH & MANAGEMENT
# ═══════════════════════════════════════════════════════════════
def fetch_high_impact_news():
    global UPCOMING_NEWS
    log_event("Fetching ForexFactory USD news...", "WARN")
    cache_file = os.path.join(os.path.expanduser("~"), "spyro_news_cache.xml")
    xml_content = None
    try:
        url = "https://nfs.faireconomy.media/ff_calendar_thisweek.xml"
        headers = {
            'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36',
            'Accept': 'text/xml,application/xml,*/*;q=0.9'
        }
        response = requests.get(url, headers=headers, timeout=10)
        if response.status_code == 200:
            xml_content = response.content
            with open(cache_file, "wb") as f: f.write(xml_content)
        else:
            if os.path.exists(cache_file):
                with open(cache_file, "rb") as f: xml_content = f.read()
                log_event("Using cached news data.", "WARN")
            else: return
        if not xml_content: return
        root = ET.fromstring(xml_content)
        news_list = []
        for event in root.findall('event'):
            country = event.find('country')
            impact = event.find('impact')
            if country is not None and impact is not None and country.text == "USD" and impact.text == "High":
                date_node = event.find('date')
                time_node = event.find('time')
                title_node = event.find('title')
                if date_node is not None and time_node is not None and title_node is not None:
                    date_str = date_node.text
                    time_str = time_node.text
                    title = title_node.text
                    if time_str and "All Day" not in time_str and "Tentative" not in time_str:
                        try:
                            dt_str = f"{date_str.strip()} {time_str.strip()}"
                            news_dt = datetime.strptime(dt_str, "%m-%d-%Y %I:%M%p") + timedelta(hours=NEWS_OFFSET_HOURS)
                            if news_dt > datetime.now(): 
                                news_list.append({"time": news_dt, "title": title.strip()})
                        except: pass
        UPCOMING_NEWS = sorted(news_list, key=lambda x: x['time'])
        log_event(f"Loaded {len(UPCOMING_NEWS)} upcoming High-Impact events.", "SUCCESS")
    except Exception as e:
        log_event(f"News fetch error: {str(e)[:50]}", "ERROR")

def close_all_positions(pair="all"):
    positions = mt5.positions_get()
    if not positions: return
    for pos in positions:
        if pos.magic != MAGIC: continue
        if pair == "all" or pos.symbol == pair:
            close_type = mt5.ORDER_TYPE_SELL if pos.type == mt5.ORDER_TYPE_BUY else mt5.ORDER_TYPE_BUY
            close_price = mt5.symbol_info_tick(pos.symbol).bid if pos.type == mt5.ORDER_TYPE_BUY else mt5.symbol_info_tick(pos.symbol).ask
            req = {
                "action": mt5.TRADE_ACTION_DEAL, "symbol": pos.symbol, "volume": pos.volume,
                "type": close_type, "position": pos.ticket, "price": close_price,
                "deviation": 10, "magic": MAGIC, "comment": "NewsClose",
                "type_time": mt5.ORDER_TIME_GTC, "type_filling": mt5.ORDER_FILLING_IOC,
            }
            res = mt5.order_send(req)
            if res and res.retcode == mt5.TRADE_RETCODE_DONE:
                log_event(f"Closed #{pos.ticket} for news. PnL: ${pos.profit:,.2f}", "SUCCESS")
            else:
                log_event(f"Failed to close #{pos.ticket}", "ERROR")
            time.sleep(0.2)

def delete_all_pending_orders(pair="all"):
    orders = mt5.orders_get()
    if not orders: return
    for order in orders:
        if order.magic != MAGIC: continue
        if pair == "all" or order.symbol == pair:
            mt5.order_remove(order.ticket)

def resume_algo_trading():
    global last_trade_bar, fib_trail_stops, fib_entry_swings, fib_tp_levels, fib_position_state, _last_stop_log_time
    last_trade_bar = None
    fib_trail_stops.clear()
    fib_entry_swings.clear()
    fib_tp_levels.clear()
    fib_position_state.clear()
    _last_stop_log_time.clear()
    log_event("Trading resumed. Ready for new signals.", "SUCCESS")

def execute_shutdown():
    global _news_shutdown_done, BOT_STATE
    if CLOSE_OPEN_BEFORE_NEWS: close_all_positions(SYMBOL)
    if CLOSE_PENDING_BEFORE_NEWS: delete_all_pending_orders(SYMBOL)
    _news_shutdown_done = True
    BOT_STATE = "[red]NEWS BLACKOUT - TRADING HALTED[/red]"

# ═══════════════════════════════════════════════════════════════
# TECHNICAL INDICATORS
# ═══════════════════════════════════════════════════════════════
def alma(series, period, offset, sigma):
    out = np.full(len(series), np.nan)
    m = offset * (period - 1)
    s = period / sigma
    w = np.array([math.exp(-((i-m)**2)/(2*s*s)) for i in range(period)])
    w /= w.sum()
    for b in range(period-1, len(series)):
        out[b] = np.dot(w, series[b-period+1:b+1])
    return out

def calc_atr(df, period=14):
    high, low, close = df['high'].values, df['low'].values, df['close'].values
    tr = np.maximum(high[1:] - low[1:], np.maximum(abs(high[1:] - close[:-1]), abs(low[1:] - close[:-1])))
    return pd.Series(np.insert(tr, 0, np.nan)).rolling(window=period).mean().values

def calc_adx(df, period=14):
    high, low, close = df['high'].values, df['low'].values, df['close'].values
    n = len(df)
    adx = np.full(n, np.nan)
    if n < period*2: return adx
    tr = np.maximum(high[1:] - low[1:], np.maximum(abs(high[1:] - close[:-1]), abs(low[1:] - close[:-1])))
    tr = np.insert(tr, 0, 0.0)
    up = np.insert(high[1:] - high[:-1], 0, 0.0)
    dn = np.insert(low[:-1] - low[1:], 0, 0.0)
    dmp = np.where((up > dn) & (up > 0), up, 0.0)
    dmm = np.where((dn > up) & (dn > 0), dn, 0.0)
    tr_smooth = pd.Series(tr).rolling(period).sum().values.copy()
    dmp_smooth = pd.Series(dmp).rolling(period).sum().values.copy()
    dmm_smooth = pd.Series(dmm).rolling(period).sum().values.copy()
    for i in range(period+1, n):
        tr_smooth[i] = tr_smooth[i-1] - (tr_smooth[i-1]/period) + tr[i]
        dmp_smooth[i] = dmp_smooth[i-1] - (dmp_smooth[i-1]/period) + dmp[i]
        dmm_smooth[i] = dmm_smooth[i-1] - (dmm_smooth[i-1]/period) + dmm[i]
    with np.errstate(invalid='ignore', divide='ignore'):
        dip = np.where(tr_smooth > 0, 100 * dmp_smooth / tr_smooth, 0.0)
        dim = np.where(tr_smooth > 0, 100 * dmm_smooth / tr_smooth, 0.0)
        dx = np.where((dip + dim) > 0, 100 * np.abs(dip - dim) / (dip + dim), 0.0)
    adx[period*2-1] = np.mean(dx[period:period*2])
    for i in range(period*2, n):
        adx[i] = (adx[i-1] * (period-1) + dx[i]) / period
    return adx

# ═══════════════════════════════════════════════════════════════
# FIBONACCI CALCULATIONS
# ═══════════════════════════════════════════════════════════════
def find_last_swing(prices, direction, lookback=10):
    """Find the most recent swing low (for longs) or swing high (for shorts)."""
    if len(prices) < lookback*2 + 1: return None
    if direction == 'long':
        for i in range(len(prices)-lookback-1, lookback, -1):
            if all(prices[i] <= prices[i-j] for j in range(1, lookback+1)) and \
               all(prices[i] <= prices[i+j] for j in range(1, lookback+1)):
                return prices[i]
        return min(prices[-lookback:])
    else:
        for i in range(len(prices)-lookback-1, lookback, -1):
            if all(prices[i] >= prices[i-j] for j in range(1, lookback+1)) and \
               all(prices[i] >= prices[i+j] for j in range(1, lookback+1)):
                return prices[i]
        return max(prices[-lookback:])

def calculate_fibonacci_levels(swing_low, swing_high):
    """Calculate all Fibonacci levels between swing low and swing high."""
    diff = swing_high - swing_low
    return {
        '-0.618': swing_high + diff * 0.618,   # TP3 Extension
        '-0.272': swing_high + diff * 0.272,   # TP2 Extension
        '0.000': swing_high,                     # TP1 - Current Swing High
        '0.382': swing_high - diff * 0.382,     # Trail Level 1
        '0.500': swing_high - diff * 0.500,     # Midpoint
        '0.618': swing_high - diff * 0.618,     # Golden Ratio
        '1.000': swing_low                       # Origin - Initial SL
    }

def calculate_fib_levels_short(swing_high, swing_low):
    """Calculate all Fibonacci levels for short trades."""
    diff = swing_high - swing_low
    return {
        '-0.618': swing_low - diff * 0.618,     # TP3 Extension
        '-0.272': swing_low - diff * 0.272,     # TP2 Extension
        '0.000': swing_low,                       # TP1 - Current Swing Low
        '0.382': swing_low + diff * 0.382,       # Trail Level 1
        '0.500': swing_low + diff * 0.500,       # Midpoint
        '0.618': swing_low + diff * 0.618,       # Golden Ratio
        '1.000': swing_high                       # Origin - Initial SL
    }

# ═══════════════════════════════════════════════════════════════
# RISK & LOT SIZING
# ═══════════════════════════════════════════════════════════════
def calc_lots(atr_value):
    info = mt5.symbol_info(SYMBOL)
    if not info: return MIN_LOTS
    if USE_FIXED_LOT:
        return max(info.volume_min, min(MAX_LOTS, round(FIXED_LOT_SIZE / info.volume_step) * info.volume_step))
    acc = mt5.account_info()
    if not acc or atr_value <= 0: return MIN_LOTS
    tick_val = info.trade_tick_value / info.trade_tick_size
    risk_cash = acc.balance * (RISK_PCT / 100.0)
    stop_distance = ATR_STOP_MULTIPLIER * atr_value
    if stop_distance <= 0: return MIN_LOTS
    lots = risk_cash / (stop_distance * tick_val)
    return max(info.volume_min, min(MAX_LOTS, round(lots / info.volume_step) * info.volume_step))

def place_trade(direction, entry_price, atr):
    order_type = mt5.ORDER_TYPE_BUY if direction == "long" else mt5.ORDER_TYPE_SELL
    lots = calc_lots(atr)
    if entry_price is None or entry_price <= 0:
        log_event(f"Order Failed: Invalid entry price ({entry_price})", "ERROR")
        return 0
    req = {
        "action": mt5.TRADE_ACTION_DEAL, "symbol": SYMBOL, "volume": lots,
        "type": order_type, "price": entry_price, "sl": 0.0, "tp": 0.0,
        "deviation": 10, "magic": MAGIC, "comment": f"Spyro{direction}"[:20],
        "type_time": mt5.ORDER_TIME_GTC, "type_filling": mt5.ORDER_FILLING_IOC,
    }
    for attempt in range(3):
        res = mt5.order_send(req)
        if res is None:
            log_event(f"Order attempt {attempt+1}: None result", "WARN")
            time.sleep(0.5)
            continue
        if res.retcode == mt5.TRADE_RETCODE_DONE:
            log_event(f"{direction.upper()} Opened | Ticket: {res.order} | Lots: {lots:.2f}", "SUCCESS")
            return res.order
        elif res.retcode == mt5.TRADE_RETCODE_REQUOTE:
            tick = mt5.symbol_info_tick(SYMBOL)
            entry_price = tick.ask if direction == "long" else tick.bid
            req['price'] = entry_price
            time.sleep(0.2)
        else:
            log_event(f"Order Failed: {res.comment} (Code: {res.retcode})", "ERROR")
            return 0
    return 0

# ═══════════════════════════════════════════════════════════════
# FIBONACCI TRADE MANAGEMENT
# ═══════════════════════════════════════════════════════════════
def initialize_fib_levels(pos, m5_data):
    """Set up all Fibonacci levels when a trade is first opened."""
    ticket = pos.ticket
    if pos.type == mt5.ORDER_TYPE_BUY:
        swing_low = find_last_swing(m5_data['low'].values, 'long', FIB_LOOKBACK)
        swing_high = m5_data['high'].iloc[-1]
        if swing_low is None: return None
        fib_levels = calculate_fibonacci_levels(swing_low, swing_high)
        fib_entry_swings[ticket] = {'low': swing_low, 'high': swing_high}
    else:
        swing_high = find_last_swing(m5_data['high'].values, 'short', FIB_LOOKBACK)
        swing_low = m5_data['low'].iloc[-1]
        if swing_high is None: return None
        fib_levels = calculate_fib_levels_short(swing_high, swing_low)
        fib_entry_swings[ticket] = {'low': swing_low, 'high': swing_high}
    
    fib_tp_levels[ticket] = fib_levels
    
    # Initialize position state
    point = mt5.symbol_info(SYMBOL).point
    fib_position_state[ticket] = {
        'tp1_hit': False, 'tp2_hit': False, 'tp3_hit': False,
        'be_set': False, 'trail_level1': False, 'trail_level2': False,
        'entry_time': datetime.now(), 'candles_since_entry': 0,
        'last_candle_time': m5_data['time'].iloc[-1] if len(m5_data) > 0 else None,
        'initial_sl': fib_levels['1.000'] - SL_BUFFER_POINTS * point if pos.type == mt5.ORDER_TYPE_BUY 
                      else fib_levels['1.000'] + SL_BUFFER_POINTS * point
    }
    return fib_levels

def check_time_decay(ticket, m5_data):
    """Check if trade has exceeded time decay limit without hitting TP1."""
    state = fib_position_state.get(ticket)
    if not state: return False
    
    current_time = m5_data['time'].iloc[-1] if len(m5_data) > 0 else None
    if current_time and state['last_candle_time'] and current_time > state['last_candle_time']:
        state['candles_since_entry'] += 1
        state['last_candle_time'] = current_time
    
    return state['candles_since_entry'] >= TIME_DECAY_CANDLES and not state['tp1_hit']

def check_fib_500_breach(pos, m5_data):
    """Check if a 5M candle body closes past the 0.500 Fibonacci level."""
    if not FIB_500_BREACH_ENABLED: return False
    if len(m5_data) < 2: return False
    
    fib_levels = fib_tp_levels.get(pos.ticket)
    if not fib_levels: return False
    
    last_candle = m5_data.iloc[-1]
    fib_500 = fib_levels['0.500']
    
    if pos.type == mt5.ORDER_TYPE_BUY:
        # For longs: breach is when close is below 0.500
        return last_candle['close'] < fib_500 and last_candle['close'] < last_candle['open']
    else:
        # For shorts: breach is when close is above 0.500
        return last_candle['close'] > fib_500 and last_candle['close'] > last_candle['open']

def check_scale_out_levels(pos, m5_data):
    """Check and execute scale-outs at TP1, TP2, TP3 levels."""
    ticket = pos.ticket
    fib_levels = fib_tp_levels.get(ticket)
    state = fib_position_state.get(ticket)
    if not fib_levels or not state: return False
    
    current_price = mt5.symbol_info_tick(SYMBOL).bid if pos.type == mt5.ORDER_TYPE_BUY else mt5.symbol_info_tick(SYMBOL).ask
    closed = False
    
    # TP1 - Scale out 50%
    if not state['tp1_hit']:
        if (pos.type == mt5.ORDER_TYPE_BUY and current_price >= fib_levels['0.000']) or \
           (pos.type == mt5.ORDER_TYPE_SELL and current_price <= fib_levels['0.000']):
            close_percentage(pos, TP1_PERCENT, "TP1")
            state['tp1_hit'] = True
            state['be_set'] = True
            log_event(f"#{ticket} TP1 Hit! Scaled 50% | Move to Break-Even", "SUCCESS")
            closed = True
    
    # TP2 - Scale out 30%
    if state['tp1_hit'] and not state['tp2_hit']:
        if (pos.type == mt5.ORDER_TYPE_BUY and current_price >= fib_levels['-0.272']) or \
           (pos.type == mt5.ORDER_TYPE_SELL and current_price <= fib_levels['-0.272']):
            close_percentage(pos, TP2_PERCENT, "TP2")
            state['tp2_hit'] = True
            state['trail_level1'] = True
            log_event(f"#{ticket} TP2 Hit! Scaled 30% | Trail Level 1 Active", "SUCCESS")
            closed = True
    
    # TP3 - Scale out final 20%
    if state['tp2_hit'] and not state['tp3_hit']:
        if (pos.type == mt5.ORDER_TYPE_BUY and current_price >= fib_levels['-0.618']) or \
           (pos.type == mt5.ORDER_TYPE_SELL and current_price <= fib_levels['-0.618']):
            close_percentage(pos, TP3_PERCENT, "TP3")
            state['tp3_hit'] = True
            state['trail_level2'] = True
            log_event(f"#{ticket} TP3 Hit! Runner closed | Trade Complete", "SUCCESS")
            closed = True
    
    return closed

def close_percentage(pos, percent, reason):
    """Close a percentage of the position."""
    close_volume = round(pos.volume * percent / 100, 2)
    if close_volume < 0.01: close_volume = 0.01
    
    if pos.type == mt5.ORDER_TYPE_BUY:
        close_type = mt5.ORDER_TYPE_SELL
        close_price = mt5.symbol_info_tick(SYMBOL).bid
    else:
        close_type = mt5.ORDER_TYPE_BUY
        close_price = mt5.symbol_info_tick(SYMBOL).ask
    
    req = {
        "action": mt5.TRADE_ACTION_DEAL, "symbol": SYMBOL, "volume": close_volume,
        "type": close_type, "position": pos.ticket, "price": close_price,
        "deviation": 10, "magic": MAGIC, "comment": reason[:27],
        "type_time": mt5.ORDER_TIME_GTC, "type_filling": mt5.ORDER_FILLING_IOC,
    }
    res = mt5.order_send(req)
    if res and res.retcode == mt5.TRADE_RETCODE_DONE:
        log_event(f"#{pos.ticket} Partial close {percent}% ({reason}) at {close_price}", "SUCCESS")
    else:
        log_event(f"#{pos.ticket} Failed partial close", "ERROR")

def update_fibonacci_trail(pos, m5_data):
    """Update trailing stop based on Fibonacci levels and candle closes."""
    ticket = pos.ticket
    state = fib_position_state.get(ticket)
    fib_levels = fib_tp_levels.get(ticket)
    if not state or not fib_levels: return
    
    current_stop = fib_trail_stops.get(ticket)
    new_stop = None
    
    # Move to Break-Even after TP1 hit
    if state['tp1_hit'] and not state['be_set']:
        new_stop = pos.price_open
        state['be_set'] = True
        log_event(f"#{ticket} Stop moved to Break-Even", "SUCCESS")
    
    # Trail Level 1: After TP2, move stop to 0.382 retracement
    elif state['trail_level1'] and not state['trail_level2']:
        # Check if 5M candle closes above -0.272 extension
        last_candle = m5_data.iloc[-1]
        fib_272 = fib_levels['-0.272']
        if (pos.type == mt5.ORDER_TYPE_BUY and last_candle['close'] > fib_272) or \
           (pos.type == mt5.ORDER_TYPE_SELL and last_candle['close'] < fib_272):
            new_stop = fib_levels['0.382']
            log_event(f"#{ticket} Trail Level 1 → 0.382 Fib ({new_stop:.2f})", "SUCCESS")
    
    # Trail Level 2: After TP3, move stop to 0.500 midpoint or below last 3 candle wicks
    elif state['trail_level2']:
        fib_500 = fib_levels['0.500']
        if pos.type == mt5.ORDER_TYPE_BUY:
            lowest_wick = min(m5_data['low'].iloc[-3:])
            new_stop = max(fib_500, lowest_wick)
        else:
            highest_wick = max(m5_data['high'].iloc[-3:])
            new_stop = min(fib_500, highest_wick)
        log_event(f"#{ticket} Trail Level 2 → {new_stop:.2f}", "SUCCESS")
    
    # Apply new stop if it improves the position
    if new_stop is not None:
        if pos.type == mt5.ORDER_TYPE_BUY:
            min_stop = pos.price_open + MIN_TRAIL_DIST_POINTS * mt5.symbol_info(SYMBOL).point
            new_stop = max(new_stop, min_stop)
            if current_stop is None or new_stop > current_stop:
                fib_trail_stops[ticket] = new_stop
        else:
            max_stop = pos.price_open - MIN_TRAIL_DIST_POINTS * mt5.symbol_info(SYMBOL).point
            new_stop = min(new_stop, max_stop)
            if current_stop is None or new_stop < current_stop:
                fib_trail_stops[ticket] = new_stop

def manage_trade_fibonacci(pos):
    """Main Fibonacci trade management function."""
    global BOT_STATE
    m5 = pd.DataFrame(mt5.copy_rates_from_pos(SYMBOL, TIMEFRAME_M5, 0, 100))
    if m5.empty: return
    
    ticket = pos.ticket
    tick = mt5.symbol_info_tick(SYMBOL)
    if not tick: return
    current_price = tick.bid if pos.type == mt5.ORDER_TYPE_BUY else tick.ask
    
    # Initialize Fibonacci levels on first call
    if ticket not in fib_entry_swings:
        if not initialize_fib_levels(pos, m5):
            # Fallback: use ATR-based stop
            current_atr = market_data.get('atr', calc_atr(m5, ATR_PERIOD)[-1])
            min_dist = FIB_MIN_ATR_MULT * current_atr
            if pos.type == mt5.ORDER_TYPE_BUY:
                fib_trail_stops[ticket] = pos.price_open - min_dist
            else:
                fib_trail_stops[ticket] = pos.price_open + min_dist
            fib_position_state[ticket] = {
                'tp1_hit': False, 'tp2_hit': False, 'tp3_hit': False,
                'be_set': False, 'trail_level1': False, 'trail_level2': False,
                'entry_time': datetime.now(), 'candles_since_entry': 0,
                'last_candle_time': m5['time'].iloc[-1], 'initial_sl': fib_trail_stops[ticket]
            }
            log_event(f"#{ticket} Using fallback ATR stop", "WARN")
        return
    
    # Check emergency exits
    if check_fib_500_breach(pos, m5):
        log_event(f"#{ticket} EMERGENCY EXIT: 0.500 Fib Breach!", "WARN")
        close_position_full(pos, "Fib500Breach")
        cleanup_trade(ticket)
        return
    
    if check_time_decay(ticket, m5):
        log_event(f"#{ticket} EMERGENCY EXIT: Time Decay ({TIME_DECAY_MINUTES}min)", "WARN")
        close_position_full(pos, "TimeDecay")
        cleanup_trade(ticket)
        return
    
    # Check scale-out levels
    check_scale_out_levels(pos, m5)
    
    # Refresh position (volume may have changed after partial close)
    positions = mt5.positions_get(ticket=ticket)
    if not positions or len(positions) == 0: return
    pos = positions[0]
    
    # Update Fibonacci trailing stop
    if pos.profit >= TRAIL_START_PROFIT:
        update_fibonacci_trail(pos, m5)
    
    # Check if stop hit
    trail_price = fib_trail_stops.get(ticket)
    if trail_price:
        if (pos.type == mt5.ORDER_TYPE_BUY and current_price <= trail_price) or \
           (pos.type == mt5.ORDER_TYPE_SELL and current_price >= trail_price):
            close_position_full(pos, "FibTrail")
            cleanup_trade(ticket)

def close_position_full(pos, reason):
    """Close the entire remaining position."""
    if pos.type == mt5.ORDER_TYPE_BUY:
        close_type = mt5.ORDER_TYPE_SELL
        close_price = mt5.symbol_info_tick(SYMBOL).bid
    else:
        close_type = mt5.ORDER_TYPE_BUY
        close_price = mt5.symbol_info_tick(SYMBOL).ask
    
    if close_price is None or close_price <= 0: return
    
    req = {
        "action": mt5.TRADE_ACTION_DEAL, "symbol": SYMBOL, "volume": pos.volume,
        "type": close_type, "position": pos.ticket, "price": close_price,
        "deviation": 10, "magic": MAGIC, "comment": reason[:27],
        "type_time": mt5.ORDER_TIME_GTC, "type_filling": mt5.ORDER_FILLING_IOC,
    }
    for attempt in range(3):
        res = mt5.order_send(req)
        if res and res.retcode == mt5.TRADE_RETCODE_DONE:
            log_event(f"Closed #{pos.ticket} | {reason} | PnL: ${pos.profit:+,.2f}", "SUCCESS")
            return
        elif res and res.retcode == mt5.TRADE_RETCODE_REQUOTE:
            close_price = mt5.symbol_info_tick(SYMBOL).bid if pos.type == mt5.ORDER_TYPE_BUY else mt5.symbol_info_tick(SYMBOL).ask
            req['price'] = close_price
            time.sleep(0.2)
        else:
            time.sleep(0.3)
    log_event(f"Failed to close #{pos.ticket}", "ERROR")

def cleanup_trade(ticket):
    """Remove all tracking data for a closed trade."""
    fib_trail_stops.pop(ticket, None)
    fib_entry_swings.pop(ticket, None)
    fib_tp_levels.pop(ticket, None)
    fib_position_state.pop(ticket, None)
    _last_stop_log_time.pop(ticket, None)

# ═══════════════════════════════════════════════════════════════
# RECOVERY LOGIC
# ═══════════════════════════════════════════════════════════════
def apply_recovery(pos, recovery_closed_set):
    global UNRECOVERED_LOSSES
    if not UNRECOVERED_LOSSES or pos.profit <= 0: return False
    for loss_entry in UNRECOVERED_LOSSES:
        loss_amount = loss_entry['amount']
        required_profit = loss_amount + RECOVERY_EXTRA
        if pos.profit >= required_profit:
            loss_ticket = loss_entry['ticket']
            close_position_full(pos, f"Recovery{loss_ticket}")
            recovery_closed_set.add(pos.ticket)
            mark_loss_recovered(loss_ticket, pos.profit)
            UNRECOVERED_LOSSES.remove(loss_entry)
            log_event(f"Recovery: Closed #{pos.ticket} | ${pos.profit:.2f} >= ${required_profit:.2f}", "SUCCESS")
            return True
    return False

# ═══════════════════════════════════════════════════════════════
# TERMINAL LAYOUT
# ═══════════════════════════════════════════════════════════════
def generate_layout():
    layout = Layout()
    layout.split_column(Layout(name="header", size=3), Layout(name="main", ratio=1), Layout(name="log", size=10))
    layout["main"].split_row(Layout(name="left_panel", ratio=1), Layout(name="right_panel", ratio=1))
    layout["left_panel"].split_column(Layout(name="account", size=10), Layout(name="trades"))
    layout["right_panel"].split_column(Layout(name="market", size=10), Layout(name="news"))
    layout["header"].update(Panel(Align.center(Text(f"🛡️ SPYRO GOLD FIB 5M | {SYMBOL} 🛡️", style="bold cyan")), style="cyan"))
    
    acc = mt5.account_info()
    if acc:
        day_pnl = acc.equity - _daily_open_balance if _daily_open_balance else 0.0
        day_pnl_pct = (day_pnl / _daily_open_balance * 100) if _daily_open_balance else 0.0
        limit_pct = (_daily_open_balance - acc.equity) / _daily_open_balance * 100 if _daily_open_balance else 0.0
        total_unrec = get_total_unrecovered()
        
        acc_text = (
            f"[bold]Balance:[/bold] ${acc.balance:,.2f}\n"
            f"[bold]Equity:[/bold]  ${acc.equity:,.2f}\n"
            f"[bold]Day P&L:[/bold] [{'green' if day_pnl >= 0 else 'red'}]${day_pnl:+,.2f} ({day_pnl_pct:+.1f}%)[/{'green' if day_pnl >= 0 else 'red'}]\n"
            f"[bold]Trades:[/bold] {_trades_today}/{MAX_TRADES_PER_DAY}\n"
            f"[bold]Unrecovered:[/bold] [{'red' if total_unrec > 0 else 'green'}]${total_unrec:.2f}[/{'red' if total_unrec > 0 else 'green'}]"
        )
    else:
        acc_text = "Broker Disconnected."
    layout["account"].update(Panel(acc_text, title="🏦 Account", border_style="green"))
    
    market_text = (
        f"[bold]Status:[/bold] {BOT_STATE}\n"
        f"[bold]ADX:[/bold] [{'green' if market_data['adx'] >= ADX_MIN else 'red'}]{market_data['adx']:.2f}[/{'green' if market_data['adx'] >= ADX_MIN else 'red'}]\n"
        f"[bold]H1 Trend:[/bold] {market_data['h1_trend']}\n"
        f"[bold]ATR:[/bold] {market_data['atr']:.2f}"
    )
    layout["market"].update(Panel(market_text, title="⚙️ Market", border_style="yellow"))
    
    trade_table = Table(expand=True)
    for col in ["Ticket", "Type", "Lots", "Entry", "PnL", "Fib State"]: trade_table.add_column(col)
    positions = mt5.positions_get(symbol=SYMBOL)
    if positions:
        for p in [x for x in positions if x.magic == MAGIC]:
            t_type = "[green]BUY[/green]" if p.type == mt5.ORDER_TYPE_BUY else "[red]SELL[/red]"
            state = fib_position_state.get(p.ticket, {})
            fib_state = "TP3✓" if state.get('tp3_hit') else "TP2✓" if state.get('tp2_hit') else "TP1✓" if state.get('tp1_hit') else "Active"
            trade_table.add_row(str(p.ticket), t_type, str(p.volume), str(p.price_open),
                              f"[{'green' if p.profit > 0 else 'red'}]${p.profit:.2f}[/{'green' if p.profit > 0 else 'red'}]", fib_state)
    else:
        trade_table.add_row("No positions", "", "", "", "", "")
    layout["trades"].update(Panel(trade_table, title="📊 Positions", border_style="blue"))
    
    news_text = "".join([f"[red]●[/red] {n['time'].strftime('%b %d, %H:%M')} - {n['title']}\n" for n in UPCOMING_NEWS[:4]]) or "No upcoming news."
    layout["news"].update(Panel(news_text, title="📰 News", border_style="red"))
    layout["log"].update(Panel("\n".join(EVENT_LOG), title="📝 Log", border_style="white"))
    return layout

# ═══════════════════════════════════════════════════════════════
# NEWS BLACKOUT CHECK
# ═══════════════════════════════════════════════════════════════
def apply_news_order_management():
    global _news_shutdown_done, BOT_STATE
    if not UPCOMING_NEWS:
        if _news_shutdown_done:
            _news_shutdown_done = False
            BOT_STATE = "[green]SCANNING[/green]"
            resume_algo_trading()
        return False
    now = datetime.now()
    for news in UPCOMING_NEWS:
        news_time = news['time']
        blackout_start = news_time - timedelta(minutes=NEWS_PRE_MINS)
        blackout_end = news_time + timedelta(minutes=NEWS_POST_MINS)
        if blackout_start <= now <= blackout_end:
            if not _news_shutdown_done:
                execute_shutdown()
            return True
    if _news_shutdown_done:
        _news_shutdown_done = False
        BOT_STATE = "[green]SCANNING[/green]"
        resume_algo_trading()
    return False

def is_market_open(symbol):
    tick = mt5.symbol_info_tick(symbol)
    if not tick or tick.bid <= 0 or tick.ask <= 0: return False
    spread = tick.ask - tick.bid
    if spread <= 0: return False
    rates = mt5.copy_rates_from_pos(symbol, mt5.TIMEFRAME_M1, 0, 2)
    if rates is None or len(rates) < 2: return False
    latest_time = datetime.fromtimestamp(rates[-1]['time'], tz=timezone.utc)
    if (datetime.now(timezone.utc) - latest_time).total_seconds() > 300:
        now = datetime.now(timezone.utc)
        if now.weekday() >= 5: return False
    return True

# ═══════════════════════════════════════════════════════════════
# MAIN SCAN LOOP
# ═══════════════════════════════════════════════════════════════
def scan_market():
    global BOT_STATE, last_trade_bar, _trades_today, market_data
    
    reset_daily_tracking_if_new_day()
    
    if is_daily_loss_limit_hit():
        BOT_STATE = "[bold red]DAILY LIMIT HIT — HALTED[/bold red]"
        return
    if is_max_trades_reached():
        BOT_STATE = "[yellow]MAX TRADES REACHED[/yellow]"
        return
    if apply_news_order_management() and _news_shutdown_done:
        return
    if USE_SESSION_FILTER and not (SESSION_START <= datetime.now(timezone.utc).hour < SESSION_END):
        BOT_STATE = "[yellow]OUTSIDE SESSION[/yellow]"
        return
    if not is_market_open(SYMBOL):
        BOT_STATE = "[red]MARKET CLOSED[/red]"
        return
    
    # Recovery pre-processing
    positions = mt5.positions_get(symbol=SYMBOL)
    recovery_closed = set()
    if positions:
        for p in positions:
            if p.magic == MAGIC and apply_recovery(p, recovery_closed):
                pass
        positions = mt5.positions_get(symbol=SYMBOL)
    
    # Manage existing positions
    if positions:
        for p in positions:
            if p.magic == MAGIC:
                manage_trade_fibonacci(p)
        
        # Loss detection
        current_tickets = {p.ticket for p in (mt5.positions_get(symbol=SYMBOL) or [])}
        for p in positions:
            if p.magic == MAGIC and p.ticket not in current_tickets and p.ticket not in recovery_closed:
                hp = mt5.history_deals_get(position=p.ticket)
                if hp:
                    profit = sum(d.profit for d in hp)
                    if profit < 0:
                        save_loss_to_csv(p.ticket, abs(profit))
                        UNRECOVERED_LOSSES.append({
                            'ticket': p.ticket, 'amount': abs(profit),
                            'date': datetime.now().strftime("%Y-%m-%d %H:%M:%S"), 'symbol': SYMBOL
                        })
        
        if any(p.magic == MAGIC for p in (mt5.positions_get(symbol=SYMBOL) or [])):
            BOT_STATE = "[cyan]MANAGING FIB 5M[/cyan]"
            return
    
    # Scan for new entries
    BOT_STATE = "[green]SCANNING[/green]"
    m5 = pd.DataFrame(mt5.copy_rates_from_pos(SYMBOL, TIMEFRAME_M5, 0, 100))
    h1 = pd.DataFrame(mt5.copy_rates_from_pos(SYMBOL, TIMEFRAME_H1, 0, 50))
    if m5.empty or h1.empty: return
    if last_trade_bar == m5['time'].iloc[-1]: return
    
    alma_vals = alma(m5['close'].values, ALMA_PERIOD, ALMA_OFFSET, ALMA_SIGMA)
    market_data['adx'] = calc_adx(m5, ADX_PERIOD)[-1]
    market_data['atr'] = calc_atr(m5, ATR_PERIOD)[-1]
    
    h1_fast = h1['close'].ewm(span=H1_EMA_FAST, adjust=False).mean().iloc[-1]
    h1_slow = h1['close'].ewm(span=H1_EMA_SLOW, adjust=False).mean().iloc[-1]
    h1_bull = h1_fast > h1_slow
    market_data['h1_trend'] = "[green]BULLISH[/green]" if h1_bull else "[red]BEARISH[/red]"
    
    cross_up = m5['close'].iloc[-2] < alma_vals[-2] and m5['close'].iloc[-1] > alma_vals[-1]
    cross_dn = m5['close'].iloc[-2] > alma_vals[-2] and m5['close'].iloc[-1] < alma_vals[-1]
    
    if market_data['adx'] < ADX_MIN: return
    
    tick = mt5.symbol_info_tick(SYMBOL)
    atr = market_data['atr']
    
    if cross_up and h1_bull:
        ticket = place_trade("long", tick.ask, atr)
        if ticket:
            last_trade_bar = m5['time'].iloc[-1]
            _trades_today += 1
    elif cross_dn and not h1_bull:
        ticket = place_trade("short", tick.bid, atr)
        if ticket:
            last_trade_bar = m5['time'].iloc[-1]
            _trades_today += 1

# ═══════════════════════════════════════════════════════════════
# BOOT SEQUENCE
# ═══════════════════════════════════════════════════════════════
if __name__ == "__main__":
    try:
        print("Initializing MetaTrader 5...")
        if not mt5.initialize():
            print("❌ MT5 Initialization Failed.")
            input("Press Enter to exit...")
            sys.exit()
        print(f"Selecting {SYMBOL}...")
        if not mt5.symbol_select(SYMBOL, True):
            print(f"❌ {SYMBOL} not found.")
            mt5.shutdown()
            input("Press Enter to exit...")
            sys.exit()
        
        load_recovery_csv()
        acc = mt5.account_info()
        if acc:
            _daily_open_balance = acc.balance
            _last_trade_date = datetime.now().date()
            print(f"Balance: ${acc.balance:,.2f}")
        
        fetch_high_impact_news()
        last_news_refresh = datetime.now()
        
        log_event("Spyro Gold Fibonacci 5M Strategy Started", "SUCCESS")
        log_event(f"Fib Trail: {FIB_TRAIL_LEVEL*100:.0f}% retrace | Scale: {TP1_PERCENT}/{TP2_PERCENT}/{TP3_PERCENT}", "INFO")
        log_event(f"Trail Start: ${TRAIL_START_PROFIT} | Min Trail Dist: {MIN_TRAIL_DIST_POINTS}pts", "INFO")
        
        with Live(generate_layout(), refresh_per_second=2, screen=True) as live:
            while True:
                if (datetime.now() - last_news_refresh).total_seconds() >= NEWS_REFRESH_HOURS * 3600:
                    fetch_high_impact_news()
                    last_news_refresh = datetime.now()
                scan_market()
                live.update(generate_layout())
                time.sleep(CHECK_INTERVAL)
    except KeyboardInterrupt:
        log_event("Bot stopped by user.", "WARN")
    except Exception as e:
        error_msg = f"CRITICAL CRASH: {str(e)}\n{traceback.format_exc()}"
        print("\n" + "!"*50 + "\n" + error_msg + "\n" + "!"*50)
        log_event(error_msg, "ERROR")
        input("Press Enter to exit...")
    finally:
        mt5.shutdown()
