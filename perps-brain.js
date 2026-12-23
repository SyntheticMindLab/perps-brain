#!/usr/bin/env node
// Perps Shadow — Brain server v2
// Scans every Pump.fun perp market (Hyperliquid crypto + trade.xyz stocks/commodities/indexes) on every timeframe,
// scores each signal like a human trader (confidence 0-100), sizes risk + leverage from that score,
// paper-trades it in several $500 accounts with realistic fills, tests exit rules side by side,
// and learns weekly (5 methods + walk-forward safeguards + champion/challenger). Optional OpenRouter weekly review.
// Radar signal logic is copied verbatim from the Perps Shadow app.
'use strict';
const fs = require('fs'), path = require('path'), http = require('http'), zlib = require('zlib'), crypto = require('crypto'), readline = require('readline');

// ===== Perps Shadow engine: pure math, no DOM =====
// Bars: { timestamp, open, high, low, close, volume }
const Engine = (() => {
  // EMA seeded with SMA of first p closes (same as TradingView / KLineChart)
  function ema(values, p) {
    const out = new Array(values.length).fill(null);
    let sum = 0, prev = null;
    for (let i = 0; i < values.length; i++) {
      sum += values[i];
      if (i === p - 1) { prev = sum / p; out[i] = prev; }
      else if (i >= p) { prev = (2 * values[i] + (p - 1) * prev) / (p + 1); out[i] = prev; }
    }
    return out;
  }
  function sma(values, p) {
    const out = new Array(values.length).fill(null);
    let sum = 0;
    for (let i = 0; i < values.length; i++) {
      sum += values[i];
      if (i >= p) sum -= values[i - p];
      if (i >= p - 1) out[i] = sum / p;
    }
    return out;
  }
  // Wilder RSI (RMA), seeded with SMA of first p changes
  function rsi(closes, p = 14) {
    const out = new Array(closes.length).fill(null);
    let g = 0, l = 0, ag = null, al = null;
    for (let i = 1; i < closes.length; i++) {
      const ch = closes[i] - closes[i - 1];
      const gain = Math.max(ch, 0), loss = Math.max(-ch, 0);
      if (ag === null) {
        g += gain; l += loss;
        if (i === p) { ag = g / p; al = l / p; }
        else continue;
      } else {
        ag = (ag * (p - 1) + gain) / p;
        al = (al * (p - 1) + loss) / p;
      }
      out[i] = al === 0 ? 100 : (ag === 0 ? 0 : 100 - 100 / (1 + ag / al));
    }
    return out;
  }
  // Wilder ATR
  function atr(bars, p = 14) {
    const out = new Array(bars.length).fill(null);
    let sum = 0, prev = null;
    for (let i = 0; i < bars.length; i++) {
      const b = bars[i];
      const tr = i === 0 ? b.high - b.low : Math.max(b.high - b.low, Math.abs(b.high - bars[i - 1].close), Math.abs(b.low - bars[i - 1].close));
      if (prev === null) {
        sum += tr;
        if (i === p - 1) { prev = sum / p; out[i] = prev; }
      } else { prev = (prev * (p - 1) + tr) / p; out[i] = prev; }
    }
    return out;
  }
  function series(bars) {
    const c = bars.map(b => b.close), v = bars.map(b => b.volume || 0);
    return {
      ema20: ema(c, 20), ema50: ema(c, 50), ema200: ema(c, 200),
      rsi: rsi(c, 14), atr: atr(bars, 14), volAvg: sma(v, 20)
    };
  }
  const lowest = (bars, a, b) => { let m = Infinity; for (let k = Math.max(0, a); k <= b; k++) m = Math.min(m, bars[k].low); return m; };
  const highest = (bars, a, b) => { let m = -Infinity; for (let k = Math.max(0, a); k <= b; k++) m = Math.max(m, bars[k].high); return m; };

  // Trend of a bar set at closed index i
  function trendAt(bars, S, i) {
    const e20 = S.ema20[i], e50 = S.ema50[i], c = bars[i].close;
    if (e20 == null || e50 == null) return 'UNKNOWN';
    if (c > e50 && e20 > e50) return 'BULL';
    if (c < e50 && e20 < e50) return 'BEAR';
    return 'MIXED';
  }

  // Candle shape helpers (dir: 1 long, -1 short)
  function shape(b) {
    const body = Math.abs(b.close - b.open), range = Math.max(b.high - b.low, 1e-12);
    return { body, range, upper: b.high - Math.max(b.open, b.close), lower: Math.min(b.open, b.close) - b.low, bull: b.close > b.open, bear: b.close < b.open };
  }
  function rejection(b, dir) { // hammer for long, shooting star for short
    const s = shape(b);
    return dir === 1 ? (s.lower >= 2 * s.body && s.lower >= 0.5 * s.range && b.close >= b.low + 0.55 * s.range)
                     : (s.upper >= 2 * s.body && s.upper >= 0.5 * s.range && b.close <= b.high - 0.55 * s.range);
  }
  function engulf(prev, b, dir) {
    return dir === 1 ? (b.close > b.open && prev.close < prev.open && b.close >= prev.open && b.open <= prev.close)
                     : (b.close < b.open && prev.close > prev.open && b.close <= prev.open && b.open >= prev.close);
  }

  // ---- Entry setups on CLOSED bar i. htfAt(ts) -> 'BULL'|'BEAR'|'MIXED'|'UNKNOWN'
  // Returns null or { dir, name, counter, stop, checks[], grade, score }
  function detectSetup(bars, S, i, ctx = {}) {
    if (i < 52 || S.atr[i] == null || S.ema50[i] == null) return null;
    const b = bars[i], prev = bars[i - 1], A = S.atr[i];
    const found = [];
    for (const dir of [1, -1]) {
      const L = dir === 1;
      const ext = L ? lowest(bars, i - 20, i - 1) : highest(bars, i - 20, i - 1);
      const sh = shape(b);
      // 1) Stop-hunt / liquidity sweep reclaim
      const swept = L ? (b.low < ext && b.close > ext) : (b.high > ext && b.close < ext);
      const closesStrong = L ? (b.close - b.low) >= 0.6 * sh.range : (b.high - b.close) >= 0.6 * sh.range;
      if (swept && closesStrong) {
        found.push({ dir, name: 'Stop-Hunt Reclaim', counter: false, stop: L ? b.low - 0.1 * A : b.high + 0.1 * A, level: ext });
        continue;
      }
      // 2) Breakout retest
      let lvl = null;
      for (let j = i - 2; j >= i - 10 && j > 21; j--) {
        const pri = L ? highest(bars, j - 20, j - 1) : lowest(bars, j - 20, j - 1);
        const brk = L ? bars[j].close > pri : bars[j].close < pri;
        const vOk = S.volAvg[j] != null && (bars[j].volume || 0) >= 1.3 * S.volAvg[j];
        if (brk && vOk) { lvl = pri; break; }
      }
      if (lvl !== null) {
        const retest = L ? (b.low <= lvl + 0.3 * A && b.close > lvl && b.close > b.open)
                         : (b.high >= lvl - 0.3 * A && b.close < lvl && b.close < b.open);
        if (retest) {
          found.push({ dir, name: 'Breakout Retest', counter: false, stop: L ? Math.min(b.low, lvl - 0.3 * A) - 0.1 * A : Math.max(b.high, lvl + 0.3 * A) + 0.1 * A, level: lvl });
          continue;
        }
      }
      // 3) 20 EMA pullback in trend
      const e20 = S.ema20[i], e50 = S.ema50[i], r = S.rsi[i];
      const trendOk = L ? (e20 > e50 && b.close > e20) : (e20 < e50 && b.close < e20);
      const touched = L ? b.low <= e20 + 0.3 * A : b.high >= e20 - 0.3 * A;
      const candleOk = L ? (b.close > b.open && b.close >= (b.high + b.low) / 2) : (b.close < b.open && b.close <= (b.high + b.low) / 2);
      const rsiOk = r != null && (L ? r >= 40 && r <= 70 : r >= 30 && r <= 60);
      // there must have been an impulse away from the EMA first, and this is the first reclaim candle
      let impulse = false;
      for (let k = i - 8; k <= i - 2; k++) if (S.ema20[k] != null && S.atr[k] != null && (L ? bars[k].close - S.ema20[k] >= S.atr[k] : S.ema20[k] - bars[k].close >= S.atr[k])) impulse = true;
      const prevE = S.ema20[i - 1], prevA = S.atr[i - 1] || A;
      const prevWasSignal = prevE != null && (L ? (prev.low <= prevE + 0.3 * prevA && prev.close > prevE && prev.close > prev.open)
                                               : (prev.high >= prevE - 0.3 * prevA && prev.close < prevE && prev.close < prev.open));
      if (trendOk && touched && candleOk && rsiOk && impulse && !prevWasSignal) {
        found.push({ dir, name: '20 EMA Pullback', counter: false, stop: L ? Math.min(b.low, prev.low) - 0.1 * A : Math.max(b.high, prev.high) + 0.1 * A });
        continue;
      }
      // 4) Counter-trend exhaustion: Dump Bounce (long) / Pump Fade (short)
      let extreme = false;
      for (let k = i - 3; k <= i; k++) { const rk = S.rsi[k]; if (rk != null && (L ? rk <= 28 : rk >= 75)) extreme = true; }
      if (extreme && (rejection(b, dir) || engulf(prev, b, dir))) {
        found.push({ dir, name: L ? 'Dump Bounce' : 'Pump Fade', counter: true, stop: L ? b.low - 0.2 * A : b.high + 0.2 * A });
      }
    }
    if (!found.length) return null;
    // Score each, keep best
    const scored = found.map(s => grade(bars, S, i, s, ctx));
    scored.sort((a, b2) => b2.score - a.score);
    return scored[0];
  }

  function grade(bars, S, i, s, ctx) {
    const b = bars[i], A = S.atr[i], L = s.dir === 1;
    const htf = ctx.htfAt ? ctx.htfAt(b.timestamp) : 'UNKNOWN';
    const ltf = trendAt(bars, S, i);
    const checks = [];
    const want = L ? 'BULL' : 'BEAR', against = L ? 'BEAR' : 'BULL';
    const htfName = ctx.htfLabel || 'HTF';
    checks.push(htf === want ? { ok: true, t: `${htfName} trend agrees (${htf})` }
      : htf === against ? { ok: false, t: `${htfName} trend is AGAINST you (${htf})` }
      : { ok: null, t: `${htfName} trend ${htf === 'UNKNOWN' ? 'unknown' : 'mixed'}` });
    checks.push(ltf === want ? { ok: true, t: `Chart trend agrees (${ltf})` } : ltf === against ? { ok: false, t: `Chart trend against (${ltf})` } : { ok: null, t: 'Chart trend mixed' });
    const vOk = S.volAvg[i] != null && (b.volume || 0) >= S.volAvg[i];
    checks.push({ ok: vOk, t: vOk ? 'Signal candle volume ≥ average' : 'Low volume on signal candle' });
    const r = S.rsi[i];
    const rOk = r != null && (L ? r < 70 : r > 30);
    checks.push({ ok: rOk, t: `RSI ${r != null ? r.toFixed(0) : '--'} ${rOk ? 'has room' : (L ? 'already overbought' : 'already oversold')}` });
    const entry = b.close, risk = Math.abs(entry - s.stop);
    const riskAtr = risk / A;
    const stopOk = riskAtr >= 0.4 && riskAtr <= 3;
    checks.push({ ok: stopOk, t: `Stop ${riskAtr.toFixed(1)}× ATR ${stopOk ? '(sane)' : riskAtr < 0.4 ? '(too tight — noise will hit it)' : '(too wide)'}` });
    // Room to TP1 (1.5R) before the nearest opposite swing of last 50 bars
    const opp = L ? highest(bars, i - 50, i - 1) : lowest(bars, i - 50, i - 1);
    const room = L ? opp - entry : entry - opp;
    const roomOk = room >= 1.5 * risk || room <= 0; // <=0 means price already beyond the range (open air)
    checks.push({ ok: roomOk, t: roomOk ? 'Room to TP1 (1.5× risk) before recent swing' : `Recent swing is only ${(room / risk).toFixed(1)}× your risk away — TP1 may stall` });
    if (ctx.funding != null) {
      const f = ctx.funding; // hourly
      const crowded = L ? f >= 0.00005 : f <= -0.00005;
      checks.push({ ok: !crowded, t: crowded ? `Funding crowded on your side (${(f * 100).toFixed(4)}%/h)` : 'Funding not crowded on your side' });
    }
    const passed = checks.filter(c => c.ok === true).length;
    const failed = checks.filter(c => c.ok === false).length;
    let g = passed >= checks.length - 1 && htf === want ? 'A' : passed >= checks.length - 2 && htf !== against ? 'B' : 'C';
    if (s.counter) g = 'C';
    return { ...s, entry, risk, checks, grade: g, score: passed * 2 - failed + (g === 'A' ? 3 : g === 'B' ? 1 : 0), htf, ltf, index: i, timestamp: b.timestamp };
  }

  // ---- In-trade management on CLOSED bar i, plus live price
  // trade: { dir, entry, stop (current), initStop, tp1, tp2, tp1Done }
  function manage(bars, S, i, trade, live, ctx = {}) {
    const b = bars[i], prev = bars[i - 1], L = trade.dir === 1;
    const R = Math.abs(trade.entry - trade.initStop) || 1e-12;
    const openR = ((live - trade.entry) * trade.dir) / R;
    const rTxt = `${openR >= 0 ? '+' : '−'}${Math.abs(openR * 100).toFixed(0)}% of risk open`;
    if (live != null && (L ? live <= trade.stop : live >= trade.stop))
      return { action: 'LEAVE', reason: `Stop level hit — exit now (${rTxt})`, level: 3 };
    if (!trade.tp2Done && live != null && (L ? live >= trade.tp2 : live <= trade.tp2))
      return { action: 'TRIM', reason: `TP2 (3× risk) reached — close the rest`, level: 2 };
    if (!trade.tp1Done && live != null && (L ? live >= trade.tp1 : live <= trade.tp1))
      return { action: 'TRIM', reason: `TP1 (1.5× risk) reached — close 50%, move stop to entry`, level: 2 };
    if (i < 1 || S.ema20[i] == null) return { action: 'STAY', reason: rTxt, level: 0 };
    const e20 = S.ema20[i], e50 = S.ema50[i];
    if (e50 != null && (L ? b.close < e50 : b.close > e50))
      return { action: 'LEAVE', reason: `Closed ${L ? 'below' : 'above'} 50 EMA — trend support lost (${rTxt})`, level: 3 };
    if (engulf(prev, b, -trade.dir) && (L ? b.close < e20 : b.close > e20))
      return { action: 'LEAVE', reason: `${L ? 'Bearish' : 'Bullish'} engulfing through 20 EMA (${rTxt})`, level: 3 };
    const r = S.rsi[i];
    if (r != null && (L ? r >= 75 : r <= 25) && rejection(b, -trade.dir))
      return { action: 'TRIM', reason: `RSI ${r.toFixed(0)} + rejection wick — lock partial profit`, level: 2 };
    if (L ? b.close < e20 : b.close > e20)
      return { action: 'CAUTION', reason: `Closed ${L ? 'below' : 'above'} 20 EMA — tighten stop, don't add (${rTxt})`, level: 1 };
    const htf = ctx.htfAt ? ctx.htfAt(b.timestamp) : 'UNKNOWN';
    if (htf === (L ? 'BEAR' : 'BULL'))
      return { action: 'CAUTION', reason: `${ctx.htfLabel || 'HTF'} trend flipped against you (${rTxt})`, level: 1 };
    return { action: 'STAY', reason: `Holding ${L ? 'above' : 'below'} 20 EMA, structure intact (${rTxt})`, level: 0 };
  }

  // ---- Structure stop (last confirmed pivot beyond entry side)
  function structureStop(bars, S, i, dir) {
    const A = S.atr[i] || 0;
    for (let k = i - 2; k >= Math.max(2, i - 40); k--) {
      const b = bars[k];
      const piv = dir === 1
        ? b.low <= bars[k - 1].low && b.low <= bars[k - 2].low && b.low <= bars[k + 1].low && (k + 2 > i || b.low <= bars[k + 2].low)
        : b.high >= bars[k - 1].high && b.high >= bars[k - 2].high && b.high >= bars[k + 1].high && (k + 2 > i || b.high >= bars[k + 2].high);
      if (piv) {
        const lvl = dir === 1 ? b.low - 0.1 * A : b.high + 0.1 * A;
        if (dir === 1 ? lvl < bars[i].close : lvl > bars[i].close) return lvl;
      }
    }
    return null;
  }

  // ---- Hyperliquid isolated liquidation (docs formula), l = 1 / (2 * maxLev)
  function liqPrice(entry, dir, lev, maxLev) {
    const l = 1 / (2 * maxLev);
    const m = 1 / lev - l;
    if (m <= 0) return entry;
    return entry - dir * entry * m / (1 - l * dir);
  }

  // ---- Position plan from risk
  function plan({ balance, riskPct, entry, stop, dir, lev, maxLev, feeIn, feeOut, funding }) {
    const riskUsd = balance * riskPct / 100;
    const sd = Math.abs(entry - stop) / entry;
    const valid = sd > 0 && entry > 0 && (dir === 1 ? stop < entry : stop > entry);
    const notional = valid ? riskUsd / (sd + feeIn + feeOut) : 0;
    const coins = notional / (entry || 1);
    const margin = notional / lev;
    const Rpx = Math.abs(entry - stop);
    const tp1 = entry + dir * 1.5 * Rpx, tp2 = entry + dir * 3 * Rpx;
    const half = notional / 2;
    const tp1Usd = half * (1.5 * sd - feeIn - feeOut * (1 + 1.5 * sd));
    const tp2Usd = half * (3 * sd - feeIn - feeOut * (1 + 3 * sd));
    const beUsd = -half * (feeIn + feeOut);
    const liq = liqPrice(entry, dir, lev, maxLev);
    const liqBeyondStop = dir === 1 ? liq < stop : liq > stop;
    const fundPer8h = funding != null ? -dir * notional * funding * 8 : null; // + = you receive
    return { valid, riskUsd, sd, notional, coins, margin, tp1, tp2, tp1Usd, tp2Usd, beUsd, liq, liqBeyondStop,
      liqGapPct: Math.abs(liq - stop) / entry * 100, fundPer8h, totalBoth: tp1Usd + tp2Usd, totalTp1ThenBE: tp1Usd + beUsd };
  }

  // ---- Realised P&L for a journal trade
  function realised(t, exitPrice, fundingUsd = 0) {
    const coins = t.coins, d = t.dir;
    let pnl;
    if (t.tp1Done) {
      pnl = 0.5 * coins * d * (t.tp1 - t.entry) + 0.5 * coins * d * (exitPrice - t.entry)
        - t.notional * t.feeIn - 0.5 * coins * t.tp1 * t.feeOut - 0.5 * coins * exitPrice * t.feeOut;
    } else {
      pnl = coins * d * (exitPrice - t.entry) - t.notional * t.feeIn - coins * exitPrice * t.feeOut;
    }
    pnl += fundingUsd; // + received / − paid
    return { pnl, r: pnl / (t.riskUsd || 1) };
  }

  function stats(trades) {
    const closed = trades.filter(t => t.status === 'CLOSED' && isFinite(t.r));
    const out = (list) => {
      if (!list.length) return null;
      const wins = list.filter(t => t.r > 0), losses = list.filter(t => t.r <= 0);
      const sum = list.reduce((a, t) => a + t.r, 0);
      const gw = wins.reduce((a, t) => a + t.pnl, 0), gl = -losses.reduce((a, t) => a + t.pnl, 0);
      return { n: list.length, win: wins.length / list.length, avgWin: wins.length ? wins.reduce((a, t) => a + t.r, 0) / wins.length : 0,
        avgLoss: losses.length ? losses.reduce((a, t) => a + t.r, 0) / losses.length : 0, exp: sum / list.length,
        pnl: list.reduce((a, t) => a + t.pnl, 0), pf: gl > 0 ? gw / gl : (gw > 0 ? Infinity : 0) };
    };
    const group = (key) => { const m = {}; closed.forEach(t => { const k = key(t); (m[k] = m[k] || []).push(t); }); return Object.entries(m).map(([k, l]) => [k, out(l)]); };
    return { all: out(closed), bySetup: group(t => t.setup || '—'), byAgree: group(t => t.agreed ? 'Followed the tool' : 'Against / no tool signal'), byGrade: group(t => t.grade ? 'Grade ' + t.grade : 'No grade') };
  }

  // ---- What happened after a past signal (closed candles after the signal only)
  // Plan: half off at TP1 (1.5R) then stop to entry; rest at TP2 (3R). Same-candle stop+target = counted as stop (conservative). Before fees.
  function outcome(bars, i, dir, entry, stop, lastClosed) {
    const R = Math.abs(entry - stop); if (!(R > 0)) return null;
    const tp1 = entry + dir * 1.5 * R, tp2 = entry + dir * 3 * R;
    let tp1Hit = false;
    for (let k = i + 1; k <= lastClosed; k++) {
      const b = bars[k];
      const hitStop = dir === 1 ? b.low <= (tp1Hit ? entry : stop) : b.high >= (tp1Hit ? entry : stop);
      const hit1 = dir === 1 ? b.high >= tp1 : b.low <= tp1;
      const hit2 = dir === 1 ? b.high >= tp2 : b.low <= tp2;
      if (!tp1Hit) {
        if (hitStop) return { status: 'STOP', r: -1, bars: k - i };
        if (hit1) { tp1Hit = true; if (hit2) return { status: 'TP2', r: 2.25, bars: k - i }; continue; }
      } else {
        if (hitStop) return { status: 'TP1', r: 0.75, bars: k - i };
        if (hit2) return { status: 'TP2', r: 2.25, bars: k - i };
      }
    }
    return { status: tp1Hit ? 'TP1_OPEN' : 'OPEN', r: tp1Hit ? 0.75 : null, bars: lastClosed - i };
  }

  // ---- "Why did they take this trade?" Reads the chart as it looked when a trade was opened, and after it closed what actually happened.
  // It can only describe what was visible on the chart. Nobody but the trader knows the real reason, so the wording stays careful.
  function whyTrade(o) {                                                     // o: {dir, entry, exit, t0, t1, pnl, coin, bars (15m, oldest first), hi (4h bars), btc (1h bars), funding (hourly)}
    const bars = (o.bars || []).filter(b => b.timestamp + 9e5 <= o.t0), n = bars.length, L = o.dir === 1, pc = (a, b) => (a - b) / b * 100, P = (v, d = 1) => Math.abs(v).toFixed(d) + '%';
    if (n < 60) return null;
    const i = n - 1, S = series(bars), A = S.atr[i] || (bars[i].high - bars[i].low) || o.entry * 0.002, e20 = S.ema20[i], rs = S.rsi[i], why = [], did = [], tags = [];
    const trend = trendAt(bars, S, i), day = bars[Math.max(0, i - 96)].close, ch24 = pc(o.entry, day), ch3 = pc(o.entry, bars[Math.max(0, i - 12)].close);
    const win = bars.slice(-49, -1), hi = Math.max(...win.map(b => b.high)), lo = Math.min(...win.map(b => b.low)), vol = bars.slice(-3).reduce((a, b) => a + b.volume, 0) / 3, av = bars.slice(-53, -3).reduce((a, b) => a + b.volume, 0) / 50, vr = av > 0 ? vol / av : 1;
    let big = 'UNKNOWN'; if (o.hi) { const h = o.hi.filter(b => b.timestamp + 144e5 <= o.t0); if (h.length > 55) big = trendAt(h, series(h), h.length - 1); }
    const withTrend = trend === (L ? 'BULL' : 'BEAR'), against = trend === (L ? 'BEAR' : 'BULL'), bigWith = big === (L ? 'BULL' : 'BEAR'), bigAgainst = big === (L ? 'BEAR' : 'BULL');
    const brk = L ? o.entry >= hi - 0.15 * A : o.entry <= lo + 0.15 * A, edge = L ? o.entry - lo <= 0.8 * A : hi - o.entry <= 0.8 * A, pull = withTrend && e20 != null && Math.abs(o.entry - e20) <= 0.7 * A, stretch = L ? ch3 <= -3 * A / o.entry * 100 : ch3 >= 3 * A / o.entry * 100;
    if (brk) { tags.push('breakout'); why.push(`Price was ${L ? 'pushing above the highest price' : 'falling below the lowest price'} of the last 12 hours, a breakout.`); did.push(`Marked the 12-hour ${L ? 'high' : 'low'} and waited for price to break it.`); }
    else if (pull) { tags.push('pullback'); why.push(`The trend was ${L ? 'up' : 'down'} and price had come back to its average (EMA 20), often seen as a cheaper place to join.`); did.push('Checked the trend first, then waited for a pullback instead of chasing.'); }
    else if (edge) { tags.push(L ? 'support' : 'resistance'); why.push(`Price was close to the ${L ? 'floor (support)' : 'ceiling (resistance)'} of the last 12 hours, where it had turned before.`); did.push(`Looked for a level where price had ${L ? 'bounced' : 'been rejected'} earlier.`); }
    if (stretch) { tags.push('reversal'); why.push(`Price had just ${L ? 'dropped' : 'jumped'} ${P(ch3)} in three hours. They may have expected it to snap back.`); did.push('Looked at how far price had moved from normal and bet on a bounce back.'); }
    if (rs != null && (L ? rs <= 32 : rs >= 68)) { why.push(`RSI was ${rs.toFixed(0)}, which many traders call ${L ? 'oversold' : 'overbought'}.`); did.push('Checked RSI for an exhausted move.'); }
    if (vr >= 1.8) { tags.push('volume'); why.push(`Trading volume was ${vr.toFixed(1)}× normal, so something was attracting people.`); did.push('Noticed the volume spike.'); }
    if (o.funding != null && Math.abs(o.funding) >= 0.00005 && (o.funding > 0) !== L) { why.push(`Funding was ${o.funding > 0 ? 'high, so most traders were long' : 'negative, so most traders were short'}. They took the other side and got paid for it.`); did.push('Looked at funding to see which side was crowded.'); }
    if (o.btc && !/^(BN:)?BTC/.test(o.coin || '')) { const b = o.btc.filter(x => x.timestamp + 36e5 <= o.t0); if (b.length > 5) { const c = pc(b[b.length - 1].close, b[b.length - 5].close); if (Math.abs(c) >= 0.8 && (c > 0) === L) why.push(`Bitcoin was ${c > 0 ? 'up' : 'down'} ${P(c)} in four hours, pulling other coins the same way.`); } }
    if (bigWith) did.push(`Compared with the 4-hour chart, which was also pointing ${L ? 'up' : 'down'}.`);
    if (!why.length) { tags.push(withTrend ? 'trend' : 'unclear'); why.push(withTrend ? `The trend was already ${L ? 'up' : 'down'} (${P(ch24)} in 24 hours) and they joined it.` : 'Nothing on the chart stood out. It could be news, a bigger plan, or one part of a hedge.'); }
    if (!did.length) did.push(withTrend ? 'Simple trend following: the direction of the moving averages.' : 'Nothing obvious from the chart, so probably something we cannot see.');
    if (against || bigAgainst) tags.push('counter-trend');
    const out = { tags: [...new Set(tags)], influence: why.slice(0, 3).join(' '), analysis: did.slice(0, 3).join(' ') };
    if (o.t1 && o.exit) {
      const mv = pc(o.exit, o.entry) * o.dir, path = (o.bars || []).filter(b => b.timestamp + 9e5 > o.t0 && b.timestamp < o.t1), top = path.length ? Math.max(...path.map(b => pc(L ? b.high : b.low, o.entry) * o.dir)) : Math.max(0, mv), bot = path.length ? Math.min(...path.map(b => pc(L ? b.low : b.high, o.entry) * o.dir)) : Math.min(0, mv), a = A / o.entry * 100, hrs = (o.t1 - o.t0) / 36e5, held = hrs < 1 ? Math.max(1, Math.round(hrs * 60)) + ' minutes' : hrs < 48 ? hrs.toFixed(1) + ' hours' : (hrs / 24).toFixed(1) + ' days';
      const after = (o.bars || []).filter(b => b.timestamp >= o.t1).slice(0, 16), later = after.length >= 4 ? pc(after[after.length - 1].close, o.exit) * o.dir : null, w = (o.pnl != null ? o.pnl : mv) > 0; let r = `Held ${held}. Price moved ${P(mv, 2)} ${mv >= 0 ? 'their way' : 'against them'}. `, les;
      if (w) {
        r += bot > -0.5 * a ? 'It went right almost immediately, so the timing was good.' : `It first went ${P(bot)} against them, and they sat through it.`; if (withTrend) r += ' The trend helped.';
        les = top > 0 && mv < top * 0.45 ? `At its best the trade was up ${P(top)}, and they kept less than half. A trailing stop would have saved more.` : later != null && later > a ? `Price kept going another ${P(later)} after they left. Letting a small part run could have paid.` : tags.includes('breakout') ? 'A breakout with room ahead can work. The entry was near the level, so being wrong would have been cheap.' : pull ? 'Waiting for the pullback gave a better price than chasing.' : tags.includes('reversal') ? 'A bounce trade worked this time. These are quick: take the profit and leave.' : 'Entry and exit were both sensible. Nothing to change.';
      } else {
        r += top >= a ? `It was up ${P(top)} at one point and they gave it back.` : 'It never really went their way.'; if (against) r += ' It was against the trend.'; else if (bigAgainst) r += ' The 4-hour trend was pointing the other way.';
        les = top >= a ? 'Moving the stop to the entry price once the trade was well ahead would have avoided this loss.' : tags.includes('breakout') ? 'The breakout failed. Waiting for the candle to close beyond the level filters some of these.' : against || bigAgainst ? 'Trades against the trend fail more often. Use a smaller amount or skip them.' : later != null && later > a * 1.5 ? `Price turned their way after they left (${P(later)}). The idea was fine, the exit was too tight or too early.` : Math.abs(mv) > 4 * a ? 'The loss was allowed to grow large. A stop set at the start would have kept it small.' : 'A normal small loss. Cutting it quickly was right.';
      }
      out.result = r; out.lesson = les; out.best = +top.toFixed(2); out.worst = +bot.toFixed(2);
    }
    return out;
  }
  return { whyTrade, outcome, ema, sma, rsi, atr, series, trendAt, detectSetup, manage, structureStop, liqPrice, plan, realised, stats, shape };
})();



// ===================================================================================
const VERSION = '2.0.0';
const DIR = process.env.PERPS_DIR || __dirname;
const MOCK = process.argv.includes('--mock');
const ONCE = process.argv.includes('--once');   // one-shot run (GitHub Actions): catch up, trade, save, exit
const API = 'https://api.hyperliquid.xyz/info';
const WS_URL = 'wss://api.hyperliquid.xyz/ws';
const MIN = 6e4, HOUR = 36e5, DAY = 864e5;
const IV_MS = { '1m': 6e4, '5m': 3e5, '15m': 9e5, '30m': 18e5, '1h': 36e5, '4h': 144e5, '1d': 864e5, '1w': 6048e5, '1M': 2592e6 };
const HTF = { '1m': '15m', '5m': '1h', '15m': '1h', '30m': '1h', '1h': '4h', '4h': '1d', '1d': '1w' };
const HTF2 = { '1m': '1h', '5m': '4h', '15m': '4h', '30m': '4h', '1h': '1d', '4h': '1w', '1d': '1w' };
const TF_LABEL = { '1m': '1m', '5m': '5m', '15m': '15m', '30m': '30m', '1h': '1H', '4h': '4H', '1d': '1D', '1w': '1W', '1M': '1M' };
const STYLE = { '1m': 'Scalp', '5m': 'Scalp', '15m': 'Day', '30m': 'Day', '1h': 'Day', '4h': 'Swing', '1d': 'Swing' };

// ---------- config ----------
const CFG_FILE = path.join(DIR, 'config.json');
const DEFAULTS = {
  port: 8080, key: '',
  startBalance: 500,
  feeTakerPct: 0.095, feeMakerPct: 0.065,          // Pump.fun ≈ Hyperliquid fee + Pump.fun surcharge (edit if yours differ)
  slippagePct: { crypto: 0.02, tradfi: 0.05 },
  timeframes: ['1m', '5m', '15m', '30m', '1h', '4h', '1d'],
  research: { riskPct: 1, maxLev: 3, maxFeeShare: 0.1, dailyLossPct: 3, weeklyLossPct: 6, ddHalvePct: 10, ddPausePct: 20, maxOpen: 4, maxOpenRiskPct: 5 },
  venues: ['pump', 'binance'], binanceMax: 40, binFeeTaker: 0.05, binFeeMaker: 0.02,   // Binance USDT-M futures, regular tier (BNB discount makes it lower)
  dexes: ['core', 'xyz'], maxMarkets: 400, bars: 300,
  openrouterKey: '', openrouterModel: 'openrouter/free',
  // AI second opinion on every signal (advice only — never changes a trade). Cheap, fast model; daily cap keeps the bill bounded.
  noPauses: true,   // paper accounts never stop trading after losses: no drawdown pause, cooldown, daily or weekly loss limit (sizing rules and max-open stay)
  aiSignals: true, aiSignalModel: 'openrouter/free', aiDailyMax: 0 /* 0 = automatic, see aiCap() */, aiMaxPerRun: 12, aiConcurrency: 1,
  telegramToken: '', telegramChatId: '',
  brain: { maxOpen: 12, dailyLossPct: 6, cooldownLosses: 3, cooldownMin: 60, sameSideRiskPct: 8, minScore: 40, ddBreakPct: 15, maxSameSide: 5,
    maxFeeShare: 0.2,          // skip when round-trip fees would eat more than 20% of the risk (fees were ~0.78R per scalp)
    scalpOnlyIfProven: true },  // 1m/5m setups only once their after-fee record is positive (combo ON)
  dailySummaryHourIST: 21,
  aggressive: { maxRiskPct: 20 },
  scalper: { riskPct: 1, maxOpen: 10, holdMin: 30, maxFeeShare: 0.5 },   // the only bot that takes 1m/5m scalps; every scalp is out within 30 minutes
};
function readJson(f, d) { try { return JSON.parse(fs.readFileSync(f, 'utf8')); } catch (e) { return d; } }
function writeJsonAtomic(f, v) { const t = f + '.tmp'; fs.writeFileSync(t, JSON.stringify(v)); fs.renameSync(t, f); }
let cfg = Object.assign({}, DEFAULTS, readJson(CFG_FILE, {}));
cfg.brain = Object.assign({}, DEFAULTS.brain, cfg.brain || {});
cfg.aggressive = Object.assign({}, DEFAULTS.aggressive, cfg.aggressive || {});
cfg.scalper = Object.assign({}, DEFAULTS.scalper, cfg.scalper || {});
cfg.slippagePct = Object.assign({}, DEFAULTS.slippagePct, cfg.slippagePct || {});
if (!cfg.key) cfg.key = crypto.randomBytes(9).toString('base64url');
function saveCfg() { writeJsonAtomic(CFG_FILE, cfg); }
if (!MOCK && !ONCE) saveCfg();
cfg.timeframes = cfg.timeframes.filter(t => HTF[t]);
if (!Array.isArray(cfg.venues) || !cfg.venues.length) cfg.venues = ['pump'];
if (process.env.OPENROUTER_KEY) cfg.openrouterKey = process.env.OPENROUTER_KEY;
// One secret does it all: the provider is picked from the key's prefix, so swapping the key (even to another provider) needs no code change.
const AIP = () => { const k = cfg.openrouterKey || ''; const p = k.startsWith('gsk_') ? { url: 'https://api.groq.com/openai/v1', model: 'openai/gpt-oss-120b' } : k.startsWith('AIza') ? { url: 'https://generativelanguage.googleapis.com/v1beta/openai', model: 'gemini-2.5-flash' } : { url: 'https://openrouter.ai/api/v1', model: cfg.aiSignalModel };
  if (process.env.AI_BASE_URL) p.url = process.env.AI_BASE_URL.replace(/\/$/, ''); if (process.env.AI_MODEL) p.model = process.env.AI_MODEL; return p; };      // secrets come from the environment in one-shot mode and are never written to disk
if (process.env.TELEGRAM_TOKEN) cfg.telegramToken = process.env.TELEGRAM_TOKEN;
if (process.env.TELEGRAM_CHAT_ID) cfg.telegramChatId = process.env.TELEGRAM_CHAT_ID;
if (ONCE) { if (!cfg.timeframes.includes('1m')) cfg.timeframes.unshift('1m');   // 1m candles are fetched anyway for exits; their signals feed the Scalper
  cfg.maxMarkets = Math.min(cfg.maxMarkets, +(process.env.PERPS_MAX_MARKETS || 60)); }
const INTERVALS = [...new Set([...cfg.timeframes, ...cfg.timeframes.map(t => HTF[t]), ...cfg.timeframes.map(t => HTF2[t]), '1m'])].sort((a, b) => IV_MS[a] - IV_MS[b]);

// ---------- utils ----------
const sleep = (ms) => new Promise(r => setTimeout(r, ms));
let clock = () => Date.now();
const now = () => clock();
function log(...a) { console.log(new Date(now()).toISOString().slice(0, 19).replace('T', ' '), ...a); }
const fmt = (n, d = 2) => (n >= 0 ? '+' : '') + n.toFixed(d);
const istDay = (t) => new Date(t + 330 * MIN).toISOString().slice(0, 10);
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
const mean = (a) => a.length ? a.reduce((x, y) => x + y, 0) / a.length : 0;
const uid = () => crypto.randomBytes(5).toString('hex');
function px(v) { if (!isFinite(v)) return '--'; const a = Math.abs(v); const d = a >= 1000 ? 1 : a >= 100 ? 2 : a >= 1 ? 4 : a >= 0.01 ? 5 : 7; return v.toFixed(d); }
const nyFmt = new Intl.DateTimeFormat('en-US', { timeZone: 'America/New_York', hour12: false, year: 'numeric', month: '2-digit', day: '2-digit', hour: '2-digit', minute: '2-digit', weekday: 'short' });
function nyParts(t) { const o = {}; for (const p of nyFmt.formatToParts(new Date(t))) o[p.type] = p.value; return { day: `${o.year}-${o.month}-${o.day}`, mins: (+o.hour % 24) * 60 + +o.minute, wd: o.weekday }; }
// ---------- real-market hours for TradFi perps (trade.xyz trades 24/7, but the real market behind it does not) ----------
// Stocks, ETFs and indexes: NYSE regular hours 9:30–16:00 New York time, Mon–Fri, minus NYSE holidays (13:00 close on early-close days).
// Commodities (oil, gold, silver…): CME Globex hours, Sun 18:00 → Fri 17:00 New York time with a daily 17:00–18:00 break, closed on NYSE holidays.
// Add next year's dates here each December (source: nyse.com/markets/hours-calendars).
const NYSE_HOLIDAYS = new Set(['2026-01-01', '2026-01-19', '2026-02-16', '2026-04-03', '2026-05-25', '2026-06-19', '2026-07-03', '2026-09-07', '2026-11-26', '2026-12-25',
  '2027-01-01', '2027-01-18', '2027-02-15', '2027-03-26', '2027-05-31', '2027-06-18', '2027-07-05', '2027-09-06', '2027-11-25', '2027-12-24']);
const NYSE_EARLY_CLOSE = new Set(['2026-11-27', '2026-12-24', '2027-11-26']);
const COMMODITIES = new Set(['CL', 'BRENTOIL', 'GOLD', 'SILVER', 'NATGAS', 'COPPER', 'PLATINUM', 'PALLADIUM']);
function tradfiOpen(coin, t) {
  const p = nyParts(t), sym = String(coin).split(':').pop().replace(/^(TSLA|MSTR|AMZN|COIN|PLTR|HOOD|INTC|CRCL|SOXL|CRWV)USDT$/, '$1'), wd = p.wd;
  if (NYSE_HOLIDAYS.has(p.day)) return false;
  if (COMMODITIES.has(sym)) {
    if (wd === 'Sat') return false;
    if (wd === 'Sun') return p.mins >= 18 * 60;
    if (wd === 'Fri') return p.mins < 17 * 60;
    return p.mins < 17 * 60 || p.mins >= 18 * 60;
  }
  if (wd === 'Sat' || wd === 'Sun') return false;
  const close = NYSE_EARLY_CLOSE.has(p.day) ? 13 * 60 : 16 * 60;
  return p.mins >= 9 * 60 + 30 && p.mins < close;
}
const marketClosed = (kind, coin, t) => kind === 'tradfi' && !tradfiOpen(coin, t);

// ---------- Hyperliquid REST with weight budget (limit is 1200/min per IP; we use ≤ 900) ----------
const budget = { tokens: 900, last: Date.now(), rate: 900 / 60000 };
async function spend(w) {
  for (;;) {
    const t = Date.now(); budget.tokens = Math.min(900, budget.tokens + (t - budget.last) * budget.rate); budget.last = t;
    if (budget.tokens >= w) { budget.tokens -= w; return; }
    await sleep(Math.ceil((w - budget.tokens) / budget.rate));
  }
}
async function info(body, weight = 20) {
  for (let attempt = 0; ; attempt++) {
    await spend(weight);
    try {
      const ctl = new AbortController(); const to = setTimeout(() => ctl.abort(), 20000);
      const r = await fetch(API, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify(body), signal: ctl.signal });
      clearTimeout(to);
      if (r.status === 429) { await sleep(10000 * (attempt + 1)); continue; }
      if (!r.ok) throw new Error('HTTP ' + r.status);
      return await r.json();
    } catch (e) {
      if (attempt >= 4) throw e;
      await sleep(2000 * (attempt + 1));
    }
  }
}
const toBar = (k) => ({ timestamp: +k.t, open: +k.o, high: +k.h, low: +k.l, close: +k.c, volume: +k.v });

// ---------- markets ----------
const heldCoins = () => { const h = new Set(); for (const a of Object.values(ST.accounts)) for (const p of a.positions) h.add(p.coin); for (const r of ST.trackers) h.add(r.meta.coin); return h; };
const M = new Map(); // coin -> { coin, dex, kind, maxLev, funding, vol, ready, bars:{iv:[]}, part:{iv:{bar,cov}}, cur1m, evalT:{tf:ts}, lastMsg }
async function discover() {
  let dexes = [''];
  try { const d = await info({ type: 'perpDexs' }); dexes = (d || []).map(x => (x && x.name) || ''); } catch (e) { log('perpDexs failed, core only:', e.message); }
  if (Array.isArray(cfg.dexes)) dexes = dexes.filter(d => cfg.dexes.includes(d || 'core'));
  const found = [];
  for (const dex of dexes) {
    try {
      const [meta, ctxs] = await info(dex ? { type: 'metaAndAssetCtxs', dex } : { type: 'metaAndAssetCtxs' });
      meta.universe.forEach((u, i) => {
        if (u.isDelisted) return;
        const c = ctxs[i] || {};
        const coin = dex && !u.name.includes(':') ? `${dex}:${u.name}` : u.name;
        found.push({ coin, dex: dex || 'core', maxLev: u.maxLeverage || 10, funding: c.funding != null ? +c.funding : null, vol: +(c.dayNtlVlm || 0), mark: +(c.markPx || 0) });
      });
    } catch (e) { log(`meta for dex "${dex || 'core'}" failed:`, e.message); }
  }
  found.sort((a, b) => b.vol - a.vol);
  const held = heldCoins(), keep = found.slice(0, cfg.maxMarkets); keep.forEach(f => { f.held = false; });
  // a coin that fell out of the top list but still has an open trade stays on (prices and exits only, no new signals)
  for (const f of found.slice(cfg.maxMarkets)) if (held.has(f.coin)) { f.held = true; keep.push(f); }
  for (const f of keep) {
    const m = M.get(f.coin);
    if (m) Object.assign(m, { funding: f.funding, vol: f.vol, maxLev: f.maxLev, mark: f.mark, held: f.held });
    else M.set(f.coin, { ...f, kind: f.dex === 'core' ? 'crypto' : 'tradfi', ready: false, bars: {}, part: {}, cur1m: null, evalT: {}, lastMsg: 0 });
  }
  return keep.length;
}


// ---------- Binance USDT-M Futures (public market data, no key needed) ----------
const BINANCE = 'https://fapi.binance.com';
// GitHub's servers are in the US and Binance Futures refuses them (HTTP 451). Binance's public market-data mirror
// (data-api.binance.vision) is not region-blocked but only has SPOT prices — used as a stand-in for the perp price
// (usually within a few hundredths of a percent). Funding isn't available there.
const BINANCE_SPOT = 'https://data-api.binance.vision';
let BIN_MODE = 'futures';
const spotPath = (p) => p.replace('/fapi/v1/exchangeInfo', '/api/v3/exchangeInfo').replace('/fapi/v1/ticker/24hr', '/api/v3/ticker/24hr').replace('/fapi/v1/klines', '/api/v3/klines');
const venueStatus = { pump: 'unknown', binance: 'off' };
async function bget(p) {
  for (let attempt = 0; ; attempt++) {
    try {
      const ctl = new AbortController(); const to = setTimeout(() => ctl.abort(), 20000);
      if (BIN_MODE === 'spot' && p.startsWith('/fapi/v1/premiumIndex')) { clearTimeout(to); return []; }
      const viaFutures = BIN_MODE === 'futures';
      const r = await fetch(viaFutures ? BINANCE + p : BINANCE_SPOT + spotPath(p), { signal: ctl.signal }); clearTimeout(to);
      if (r.status === 429 || r.status === 418) { await sleep(5000 * (attempt + 1)); if (attempt < 4) continue; }
      if ((r.status === 451 || r.status === 403) && viaFutures) throw new Error('Binance blocks this server location (HTTP ' + r.status + ')');   // spot mirror lists coins with no perp, so use Hyperliquid twins instead
      if (r.status === 451 || r.status === 403) throw new Error('Binance blocks this server location (HTTP ' + r.status + ')');
      if (!r.ok) throw new Error('Binance HTTP ' + r.status);
      return await r.json();
    } catch (e) { if (/blocks/.test(e.message) || attempt >= 3) throw e; await sleep(1500 * (attempt + 1)); }
  }
}
// Highest leverage for each Binance coin, copied from Binance's own page (Futures → Leverage & Margin, smallest position size).
// A coin that is not in this list has no confirmed limit: it is held at 5x until someone types the number Binance shows.
const BN_LEV_AT = '21 Dec 2026', BN_LEV = {}, BN_MMR = { 150: 0.004, 100: 0.005, 75: 0.01, 50: 0.015, 25: 0.02, 20: 0.025, 10: 0.05 };
for (const [l, s] of Object.entries({
  150: 'ETH BTC',
  100: 'XRP SOL:C SOL NATGAS CL XPD XAU XAG COPPER BZ XPT USDBRL EURUSD:C USDJPY:C GBPUSD:C',
  75: 'SUSHI PENDLE 1000BONK TRX 1000BONK:C POL TRX:C MANA ONDO ZEC:C ENS ZEC TAO AR FIL PUMP TRUMP A FIL:C DOT SEI QTUM IOTA ETHFI ETHFI:C CFX EGLD SUI BCH:C BCH KAITO BOME:C KAITO:C JUP TIA THETA COMP 1000PEPE FET INJ XTZ ETC FLUID CC RAYSOL DASH RUNE LTC:C LTC RENDER XRP:C ATOM JST LDO PENGU PROVE PENGU:C LIT YFI LINK MELANIA IMX VET LINK:C ZK NEAR AAVE WIF CAKE AAVE:C SPX WLD ASTER DYDX WLD:C MON KAIA MORPHO OPEN PLUME VIRTUAL HYPE GALA HYPE:C QNT ALL CRV BIO:C WAL APT ZRO ORDI:C NEO RSR NEO:C TWT 1000SHIB AVAX:C 1000LUNC AVAX UNI UNI:C AXS CHZ KAS XPL EIGEN STABLE BNB XMR AERO BNB:C DOGE SNX S DOGE:C XLM OP FARTCOIN ENA HBAR ALGO BSV PYTH SENT 1INCH STRK ADA JTO SFP 1000XEC PAXG SAND XAUT CVX ARB GRT SKY ZEN ICP GRASS 1000FLOKI SNDK SPCX',
  50: 'CGPT CHIP REZ UMA SKL ALT MTL MANTRA 1000000MOG LISTA HOME STX GIGGLE IO AXL LINEA XVS FLUX BAND MEME HOT HYPER KGEN FOLKS ICNT NOT LUNA2 ZBT METIS AVNT MERL BIRB BRETT BEAMX SUI:C BOME BERA C BABY TURBO XVG 1000PEPE:C TIA:C AT ILV ACH ENSO ZORA ALICE GPS KAVA DOGS GLM MEGA POLYX LAYER ARPA CELO GMX CARV MOCA PHA ASTR CETUS EDGE RLC RIF JASMY LPT SAFE UB AUCTION RIVER GENIUS MASK RE WIF:C NEAR:C SSV CYBER 0G MAGIC PEOPLE HOLO DUSK SUN BNT BANK NIGHT SOMI BREV APE PROM G CATI KSM NXPC TRB W 2Z USDC FORM WLFI:C ENJ PUNDIX MANTA MET ZETA RONIN GMT GWEI SPACE RPL BIO RED KMNO FRAX MMT MOODENG AIXBT XPIN BIGTIME USTC ORDI WOO POWR MINA ON SPK LQTY COTI 1MBABYDOGE SLP ETHW 1000SHIB:C ONG ARKM RVN TOSHI NEIRO VTHO GRAM ZRX NIL MEW ME BAT CFG IOTX ATH USELESS AEVO KNC NMR SQD GAS IOST VANA FLOCK EDU DEEP ENA:C T FOGO ORCA ONE MIRA ANKR USUAL API3 AKT SOON ID ARB:C YGG ONT POPCAT BB CKB ZAMA COW ROSE SUPER CTSI CRCL MU SKHY SKHYNIX SOXL NVDA MRVL GOOGL SPY MSTR EWY DRAM',
  25: 'SPELL SLX SAPIEN HUMA PIPPIN HIVE 1000SATS TRUMP:C ZKC XAN CELR CLANKER C98 PARTI INX BANANAS31 ZIL STBL SAHARA OGN BAN BANANA VVV DOOD STEEM WET KERNEL WAXP IN OG DIA APR SIGN TNSR AZTEC MUBARAK XAI ESP BROCCOLI714 EUL SYRUP GRVT TAG FIDA CRV:C F ORDER ALLO KAT AGLD NEWT PREDICT INIT JOE JELLYJELLY CHR HBAR:C BR PIXEL AIGENSYN CVC ADA:C SXT CTK ERA 1000CHEEMS BARD OPN LA BASED WCT KORU TSLA AMD INTC TMF HYUNDAI CBRS FLEX NBIS POPMART STRC LITE HK1810 APP VRT TXN TER KSTR CRWD CRWV TENCENT MINIMAX SNOW BMNR TZA GEV TBT AAPL SOFI PANW XBI HK0700 IREN SOXS COHR BITO SAMSUNG BE QQQ TTWO CAT SNXX ZHIPU INTW MUU',
  20: 'DEXE GRIFFAIN B2 IDOL PIEVERSE ARX SWARMS B TAIKO MAGMA YB BTCDOM ACE SOLV EDEN BLUR PONS POWER DODOX AIO 4 ANIME ELSA TST BMT TRIA PHAROS GOAT 1000CAT ROBO TRUTH AIOT CT OPG STO SKR PRL COLLECT CTR IRYS JCT SAGA HEMI ARC FIGHT LSK FF DATAIP DATAIP:C BILL MARSCOIN Q UAI ALAB HK0625 NU SQQQ SOXX DKNG BRKB CSOPSKHYNIX2L KODEX200 HPE NAVER HD AMC JPM USAR ASE ZM NIO ANDD BYD HANMI MELI STXX LGELECTRONICS CYPH IGV UBER AAOI LRCX ZHONGJI KLAC MCD OXY SHOP COST PYPL CXMT EIDO EBAY SKDD NVD MEITUAN NET SMCI RUM XLE COIN GPRO UVXY TSMC VKTX IBIT PFE MRK PLTR VST QCOM NFLX NVO SECZ CRM MSFT TWST MSTU IONQ DIS GS AMZN GME HIMS BABA ASTS FOXCONN JNJ EWT FLNC SMH TEM CVNA MP MARA ZS SAMSUNGEM FTNT CCJ AXTI NOK ABBV AKAM ETN CIEN MRNA ANUU AMAT BX OKLO MEDIATEK GLW ZCSH TEAM IBKR MDT META RDDT DJT LLY DAMD PATH GTLB ARM PAYP RBLX OURA UNH XIAOMI ARTY RAM BWET ANT EWZS RIVN GDX ADBE JD HK0992 DDOG CRDO EQT STM WDC ORCL V SKUU EWZ MVLL AVGO ONDS UNITREE SMR OPENAI SONY HK1888 WEN NOW WMT RKLB IBM MDB AMDL XOM IVV TSLL ASML FRHC DELL TQQQ ACN GIGADEV SNPS RDW EWJ BBX CEG LYTE AMGN USDEX KO MOONSHOT HUT BAC IWM ANET CRML PDD APLD NVDL KUAISHOU AGPU NKE URNM TSM HOOD CSCO',
  10: 'SHELL CHILLGUY HMSTR ZEREBRO DOS KOMA HANA SYN AVA TURTLE BLUAI O AVAAI TREE M COAI RESOLV TUT HAEDAL GUN BEAT BICO AKE BSB ARIA TOWNS ALPINE ARK PLAY TAC FLOW AIA RAVE US ESPORTS TRUST LIGHT AIN GTC ACT SOPH BTR ASR BEL RARE ACU DYM CLO H BROCCOLIF3B SANTOS EVAA AWE STAR FHE SKYAI SONIC TA DRIFT TRADOOR BTW TAKE NOM THE LAB CAP ZEST AGT LUMIA MOVE SIREN COOKIE PORTAL MAVIA DOLO MAV CYS BULLA SCR XNY SPORTFUN VELVET BAS NAORIS WLFI ALCH KITE TLM MYX CSOPSAMSUNG2L BSP FWDI QNTX BNC PENG BOT SHAZ'
})) for (const x of s.split(' ')) BN_LEV[x.endsWith(':C') ? x.slice(0, -2) + 'USDC' : x + 'USDT'] = +l;
// A past battle trade that used more leverage than Binance allows is counted again at the real limit: same amount, same entry and exit, smaller position.
function capLev(t, season) {
  if (!t || t.deleted || t.legacy || t.levFix || !String(t.coin || '').startsWith('BN:') || !season) return false; const cap = BN_LEV[String(t.coin).slice(3)]; if (!cap || !(t.lev > cap)) return false;
  const k = cap / t.lev; t.levFix = { lev: t.lev, pnl: t.pnl != null ? t.pnl : null };
  for (const f of ['coins', 'notional', 'riskUsd', 'realised', 'funding', 'pnl']) if (typeof t[f] === 'number') t[f] = +(t[f] * k).toPrecision(12);
  t.lev = cap; t.maxLev = cap; t.mmr = BN_MMR[cap] || 0.05; if (t.status === 'OPEN' && t.entry) t.liq = t.entry * (1 - t.dir / cap) / (1 - t.dir * t.mmr); return true;
}
const botLev = (sym) => Math.min(50, BN_LEV[sym] || 5);   // the bots themselves never go above 50x
async function discoverBinance() {
  if (BIN_MODE === 'hl') return discoverBinanceTwins();
  try {
    const [ex, tk, pi] = await Promise.all([bget('/fapi/v1/exchangeInfo'), bget('/fapi/v1/ticker/24hr'), bget('/fapi/v1/premiumIndex')]);
    const vol = {}; for (const t of tk) vol[t.symbol] = +t.quoteVolume || 0;
    const fund = {}, mark = {}; for (const x of pi) { fund[x.symbol] = +x.lastFundingRate; mark[x.symbol] = +x.markPrice; }
    const STABLE = /^(USDC|FDUSD|TUSD|USDP|DAI|BUSD|EUR|AEUR|EURI|USD1|XUSD|BFUSD|RLUSD|USDE)USDT$/;
    const list = ex.symbols.filter(x => (BIN_MODE === 'spot' ? x.isSpotTradingAllowed !== false : x.contractType === 'PERPETUAL') && x.status === 'TRADING' && x.quoteAsset === 'USDT' && /^[A-Z0-9]+$/.test(x.symbol) && !STABLE.test(x.symbol))
      .sort((a, b) => (vol[b.symbol] || 0) - (vol[a.symbol] || 0)).slice(0, cfg.binanceMax);
    list.forEach((x, i) => {
      const coin = 'BN:' + x.symbol, f = { funding: isFinite(fund[x.symbol]) ? fund[x.symbol] / 8 : null, vol: vol[x.symbol] || 0, maxLev: botLev(x.symbol), mark: mark[x.symbol] || 0 };
      const m = M.get(coin);
      if (m) Object.assign(m, f);
      else M.set(coin, { coin, dex: 'binance', venue: 'binance', kind: 'crypto', ...f, ready: false, bars: {}, part: {}, cur1m: null, evalT: {}, lastMsg: 0 });
    });
    venueStatus.binance = BIN_MODE === 'spot' ? 'ok (spot prices as a stand-in — Binance Futures blocks GitHub servers)' : 'ok'; return list.length;
  } catch (e) { log('Binance unavailable:', e.message, '— using Hyperliquid twin prices'); BIN_MODE = 'hl'; return discoverBinanceTwins(); }
}
// Binance blocks GitHub's US servers (HTTP 451), mirror included. Fallback: the same coin's Hyperliquid perp as the price feed
// (majors track Binance within a few hundredths of a percent), with Binance's fees, $5 minimum and leverage applied.
const BN_TWINS = ['BTC','ETH','SOL','XRP','DOGE','BNB','ADA','SUI','LINK','AVAX','LTC','TRX','DOT','NEAR','WLD','HYPE','ENA','kPEPE','kBONK','WIF','TIA','OP','ARB','AAVE','UNI','FARTCOIN','TAO','ZEC','FIL','APT','INJ','SEI','BCH','ETC','TON','ONDO','JUP','PENGU','TRUMP','VIRTUAL','kSHIB','CRV','LDO','PUMP','XPL','ASTER','LINEA','WLFI'];
const BN_STOCKS = ['TSLA','MSTR','AMZN','COIN','PLTR','HOOD','INTC','CRCL','SOXL','CRWV'];
const bnSym = (hl) => (/^k[A-Z]/.test(hl) ? '1000' + hl.slice(1) : hl) + 'USDT';
async function discoverBinanceTwins() {
  try {
    const [meta, ctxs] = await info({ type: 'metaAndAssetCtxs' });
    const rows = [];
    meta.universe.forEach((u, i) => { if (!u.isDelisted && BN_TWINS.includes(u.name)) { const c = ctxs[i] || {}; rows.push({ hl: u.name, vol: +(c.dayNtlVlm || 0), funding: c.funding != null ? +c.funding : null, mark: +(c.markPx || 0) }); } });
    rows.sort((a, b) => b.vol - a.vol);
    { const held = heldCoins(), extra = rows.splice(cfg.binanceMax).filter(r => held.has('BN:' + bnSym(r.hl))); extra.forEach(r => { r.held = true; }); rows.push(...extra); }
    // Binance stock perps, priced from the matching Hyperliquid xyz: market
    try {
      const [sm, sc] = await info({ type: 'metaAndAssetCtxs', dex: 'xyz' });
      sm.universe.forEach((u, i) => { const n = u.name.replace('xyz:', ''); if (!u.isDelisted && BN_STOCKS.includes(n)) { const c = sc[i] || {}; rows.push({ hl: 'xyz:' + n, sym: n + 'USDT', kind: 'tradfi', vol: +(c.dayNtlVlm || 0), funding: c.funding != null ? +c.funding : null, mark: +(c.markPx || 0) }); } });
    } catch (e) { log('Binance stocks:', e.message); }
    rows.forEach((r, i) => {
      const sym = r.sym || bnSym(r.hl), coin = 'BN:' + sym, f = { src: r.hl, funding: r.funding, vol: r.vol, maxLev: botLev(sym), mark: r.mark, held: !!r.held };
      const m = M.get(coin);
      if (m) Object.assign(m, f);
      else M.set(coin, { coin, dex: 'binance', venue: 'binance', kind: r.kind || 'crypto', ...f, ready: false, bars: {}, part: {}, cur1m: null, evalT: {}, lastMsg: 0 });
    });
    venueStatus.binance = `ok — ${rows.filter(r => !r.held).length} markets. Binance blocks GitHub's servers, so prices come from the same coin on Hyperliquid (within ~0.05%); Binance fees and minimums are used`;
    return rows.length;
  } catch (e) { venueStatus.binance = 'error: ' + e.message; log('Binance twins unavailable:', e.message); return 0; }
}
async function discoverAll() {
  let n = 0;
  if (cfg.venues.includes('pump')) { try { n += await discover(); venueStatus.pump = n ? 'ok' : 'no markets'; } catch (e) { venueStatus.pump = 'error: ' + e.message; } }
  if (cfg.venues.includes('binance')) n += await discoverBinance();
  return n;
}
async function pollBinance1m() { for (const m of M.values()) if (m.venue === 'binance' && m.ready) { try { for (const b of await fetchBars(m.coin, '1m', 3)) on1m(m.coin, b); } catch (e) {} } }

// ---------- candles: bootstrap via REST, then live 1m via WebSocket aggregated into every interval ----------
function upsert(arr, b) {
  const n = arr.length;
  if (!n || b.timestamp > arr[n - 1].timestamp) arr.push(b);
  else if (b.timestamp === arr[n - 1].timestamp) arr[n - 1] = b;
  else { const i = arr.findIndex(x => x.timestamp === b.timestamp); if (i >= 0) arr[i] = b; else { arr.push(b); arr.sort((x, y) => x.timestamp - y.timestamp); } }
  if (arr.length > cfg.bars + 50) arr.splice(0, arr.length - cfg.bars);
}
async function fetchBars(coin, iv, count) {
  if (coin.startsWith('BN:') && M.get(coin) && M.get(coin).src) coin = M.get(coin).src;   // Hyperliquid twin price feed
  else if (coin.startsWith('BN:')) {
    const alt = 'xyz:' + coin.slice(3).replace(/USD[TC]$/, ''); if (M.has(alt)) return fetchBars(alt, iv, count);
    const rows = await bget(`/fapi/v1/klines?symbol=${coin.slice(3)}&interval=${iv}&limit=${Math.max(2, Math.min(1500, count + 1))}`);
    return rows.map(k => ({ timestamp: +k[0], open: +k[1], high: +k[2], low: +k[3], close: +k[4], volume: +k[5] }));
  }
  const end = now(), start = end - IV_MS[iv] * count;
  const rows = await info({ type: 'candleSnapshot', req: { coin, interval: iv, startTime: start, endTime: end } }, 20 + Math.ceil(count / 60));
  return (rows || []).map(toBar).sort((a, b) => a.timestamp - b.timestamp);
}
// load/refresh `count` bars of every interval for a coin; sets the aggregation base for the open bucket
async function loadCoin(m, gapMs) { // gapMs: only refill this much history (after a restart/disconnect)
  for (const iv of INTERVALS) {
    const count = gapMs ? Math.min(cfg.bars, Math.ceil(gapMs / IV_MS[iv]) + 3) : cfg.bars;
    const rows = await fetchBars(m.coin, iv, count);
    const arr = m.bars[iv] || (m.bars[iv] = []);
    rows.forEach(b => upsert(arr, b));
    if (iv !== '1m' && arr.length) {
      const last = arr[arr.length - 1];
      // REST bar covers trades up to now; 1m candles from the next minute on get folded in
      m.part[iv] = { bar: { ...last }, cov: Math.floor(now() / MIN) * MIN };
    }
  }
  m.ready = true;
}
// fold one 1m candle into all larger intervals
function aggregate(m, k) {
  for (const iv of INTERVALS) {
    if (iv === '1m') continue;
    const arr = m.bars[iv]; if (!arr || !arr.length) continue;
    const ms = IV_MS[iv];
    let p = m.part[iv];
    if (!p) continue;
    if (k.timestamp >= p.bar.timestamp + ms) { // new bucket
      const start = p.bar.timestamp + Math.floor((k.timestamp - p.bar.timestamp) / ms) * ms;
      p = m.part[iv] = { bar: { timestamp: start, open: k.open, high: -Infinity, low: Infinity, close: k.open, volume: 0 }, cov: start };
    }
    if (k.timestamp < p.cov || k.timestamp < p.bar.timestamp) continue; // already inside the REST snapshot
    p.bar.high = Math.max(p.bar.high, k.high); p.bar.low = Math.min(p.bar.low, k.low); p.bar.close = k.close; p.bar.volume += k.volume;
    p.cov = k.timestamp + MIN;
    upsert(arr, { ...p.bar });
  }
}
// live 1m candle update from WebSocket (same minute repeats while it forms)
function on1m(coin, k) {
  const m = M.get(coin); if (!m || !m.ready) return;
  m.lastMsg = now();
  upsert(m.bars['1m'], k);
  const c = m.cur1m;
  if (c && k.timestamp > c.timestamp) aggregate(m, c); // previous minute is final → fold it
  m.cur1m = k;
}
// view of interval bars including the still-forming minute
function barsOf(m, iv) {
  const arr = m.bars[iv]; if (!arr) return [];
  if (iv === '1m' || !m.cur1m) return arr;
  const p = m.part[iv]; if (!p) return arr;
  const k = m.cur1m, ms = IV_MS[iv];
  if (k.timestamp < p.cov || k.timestamp >= p.bar.timestamp + ms) return arr;
  const live = { ...p.bar, high: Math.max(p.bar.high, k.high), low: Math.min(p.bar.low, k.low), close: k.close, volume: p.bar.volume + k.volume };
  return arr.slice(0, -1).concat([live]);
}

let ws = null, wsUp = false, wsDownAt = 0;
function connectWs() {
  if (typeof WebSocket === 'undefined') { log('Node has no built-in WebSocket — install Node 22+'); process.exit(1); }
  ws = new WebSocket(WS_URL);
  ws.onopen = () => {
    wsUp = true; log('WebSocket connected, subscribing', M.size, 'markets');
    for (const [coin, mm] of M) if (mm.venue !== 'binance') ws.send(JSON.stringify({ method: 'subscribe', subscription: { type: 'candle', coin, interval: '1m' } }));
    if (wsDownAt && now() - wsDownAt > 90000) refillAfterGap().finally(() => { wsDownAt = 0; }); else wsDownAt = 0;
  };
  ws.onmessage = (e) => {
    let msg; try { msg = JSON.parse(e.data); } catch (_) { return; }
    if (msg.channel === 'candle' && msg.data) on1m(msg.data.s, toBar(msg.data));
  };
  ws.onclose = () => { if (wsUp) wsDownAt = now(); wsUp = false; setTimeout(connectWs, 5000); };
  ws.onerror = () => { try { ws.close(); } catch (_) {} };
}
setInterval(() => { if (wsUp) try { ws.send('{"method":"ping"}'); } catch (_) {} }, 30000);
async function refillAfterGap() {
  log('Refilling candles after a connection gap');
  const gap = now() - wsDownAt + 2 * MIN;
  for (const m of M.values()) { if (!m.ready) continue; try { m.ready = false; await loadCoin(m, gap); } catch (e) { } m.ready = true; }
}



// =================== SETUPS: Radar engine + 4 new families ===================
const lowestL = (bars, a, b) => { let m = Infinity; for (let k = Math.max(0, a); k <= b; k++) m = Math.min(m, bars[k].low); return m; };
const highestL = (bars, a, b) => { let m = -Infinity; for (let k = Math.max(0, a); k <= b; k++) m = Math.max(m, bars[k].high); return m; };
const shapeOf = (b) => Engine.shape(b);
function rejectionL(b, dir) { const s = shapeOf(b); return dir === 1 ? (s.lower >= 2 * s.body && s.lower >= 0.5 * s.range && b.close >= b.low + 0.55 * s.range) : (s.upper >= 2 * s.body && s.upper >= 0.5 * s.range && b.close <= b.high - 0.55 * s.range); }
function engulfL(prev, b, dir) { return dir === 1 ? (b.close > b.open && prev.close < prev.open && b.close >= prev.open && b.open <= prev.close) : (b.close < b.open && prev.close > prev.open && b.close <= prev.open && b.open >= prev.close); }

// Same checklist + grading as the app's Engine.grade (copied so new setups are graded identically)
function gradeLite(bars, S, i, s, ctx) {
  const b = bars[i], A = S.atr[i], L = s.dir === 1;
  const htf = ctx.htfAt ? ctx.htfAt(b.timestamp) : 'UNKNOWN';
  const ltf = Engine.trendAt(bars, S, i);
  const checks = [], want = L ? 'BULL' : 'BEAR', against = L ? 'BEAR' : 'BULL', htfName = ctx.htfLabel || 'HTF';
  checks.push(htf === want ? { ok: true, t: `${htfName} trend agrees (${htf})` } : htf === against ? { ok: false, t: `${htfName} trend is AGAINST you (${htf})` } : { ok: null, t: `${htfName} trend ${htf === 'UNKNOWN' ? 'unknown' : 'mixed'}` });
  checks.push(ltf === want ? { ok: true, t: `Chart trend agrees (${ltf})` } : ltf === against ? { ok: false, t: `Chart trend against (${ltf})` } : { ok: null, t: 'Chart trend mixed' });
  const vOk = S.volAvg[i] != null && (b.volume || 0) >= S.volAvg[i];
  checks.push({ ok: vOk, t: vOk ? 'Signal candle volume ≥ average' : 'Low volume on signal candle' });
  const r = S.rsi[i], rOk = r != null && (L ? r < 70 : r > 30);
  checks.push({ ok: rOk, t: `RSI ${r != null ? r.toFixed(0) : '--'} ${rOk ? 'has room' : (L ? 'already overbought' : 'already oversold')}` });
  const entry = b.close, risk = Math.abs(entry - s.stop), riskAtr = risk / A, stopOk = riskAtr >= 0.4 && riskAtr <= 3;
  checks.push({ ok: stopOk, t: `Stop ${riskAtr.toFixed(1)}× ATR ${stopOk ? '(sane)' : riskAtr < 0.4 ? '(too tight)' : '(too wide)'}` });
  const opp = L ? highestL(bars, i - 50, i - 1) : lowestL(bars, i - 50, i - 1), room = L ? opp - entry : entry - opp, roomOk = room >= 1.5 * risk || room <= 0;
  checks.push({ ok: roomOk, t: roomOk ? 'Room to 1.5× risk before recent swing' : `Recent swing is only ${(room / risk).toFixed(1)}× the risk away` });
  if (ctx.funding != null) { const f = ctx.funding, crowded = L ? f >= 0.00005 : f <= -0.00005; checks.push({ ok: !crowded, t: crowded ? `Funding crowded on your side (${(f * 100).toFixed(4)}%/h)` : 'Funding not crowded on your side' }); }
  const passed = checks.filter(c => c.ok === true).length, failed = checks.filter(c => c.ok === false).length;
  const g = passed >= checks.length - 1 && htf === want ? 'A' : passed >= checks.length - 2 && htf !== against ? 'B' : 'C';
  return { ...s, entry, risk, checks, grade: g, score: passed * 2 - failed, htf, ltf, index: i, timestamp: b.timestamp };
}

// Session VWAP (UTC day) + weighted std-dev of typical price around it, at bar i
function vwapAt(bars, i) {
  const dayStart = Math.floor(bars[i].timestamp / DAY) * DAY;
  let pv = 0, v = 0, pv2 = 0, n = 0;
  for (let k = i; k >= 0 && bars[k].timestamp >= dayStart; k--) { const b = bars[k], tp = (b.high + b.low + b.close) / 3, vol = b.volume || 0; pv += tp * vol; v += vol; pv2 += tp * tp * vol; n++; }
  if (v <= 0 || n < 30) return null;
  const vw = pv / v; return { vwap: vw, sd: Math.sqrt(Math.max(0, pv2 / v - vw * vw)), n };
}

// New setup families. Returns raw {dir,name,stop,counter} candidates on CLOSED bar i.
function extraSetups(m, tf, bars, S, i) {
  const out = [], b = bars[i], prev = bars[i - 1], A = S.atr[i];
  if (!A || i < 55) return out;
  // 1) VWAP reversion (scalp): stretched 2σ from session VWAP, then a rejection back inside
  if (tf === '1m' || tf === '5m') {
    const v = vwapAt(bars, i);
    if (v && v.sd > 0) for (const dir of [1, -1]) {
      const band = v.vwap - dir * 2 * v.sd;
      const pierced = dir === 1 ? b.low < band && b.close > band : b.high > band && b.close < band;
      if (pierced && (rejectionL(b, dir) || engulfL(prev, b, dir)) && Math.abs(b.close - v.vwap) >= 1.2 * Math.abs(b.close - (dir === 1 ? b.low : b.high)))
        out.push({ dir, name: 'VWAP Reversion', counter: true, stop: dir === 1 ? b.low - 0.2 * A : b.high + 0.2 * A });
    }
  }
  // 2) Opening-range breakout on stock/index perps at the US open (5m): first 15 min after 9:30 New York
  if (tf === '5m' && m.kind === 'tradfi') {
    const ny = nyParts(b.timestamp + IV_MS[tf]);           // time at candle close
    if (ny.wd !== 'Sat' && ny.wd !== 'Sun' && ny.mins > 585 && ny.mins <= 690) {
      const orb = [];
      for (let k = i; k >= 0 && k > i - 40; k--) { const p = nyParts(bars[k].timestamp); if (p.day === ny.day && p.mins >= 570 && p.mins < 585) orb.push(bars[k]); }
      if (orb.length >= 3) {
        const hi = Math.max(...orb.map(x => x.high)), lo = Math.min(...orb.map(x => x.low)), mid = (hi + lo) / 2;
        const volOk = S.volAvg[i] != null && b.volume >= 1.2 * S.volAvg[i];
        m.orbDone = m.orbDone || {};
        for (const dir of [1, -1]) {
          const brk = dir === 1 ? b.close > hi && prev.close <= hi : b.close < lo && prev.close >= lo;
          const k = ny.day + dir;
          if (brk && volOk && !m.orbDone[k]) { m.orbDone[k] = 1; const far = dir === 1 ? lo : hi; const stop = Math.abs(b.close - far) > 3 * A ? mid : far; out.push({ dir, name: 'Opening Range Breakout', counter: false, stop: stop - dir * 0.1 * A }); }
        }
      }
    }
  }
  // 3) Funding fade (1H): crowd paying a lot to be on one side + a rejection candle against them
  if (tf === '1h' && m.funding != null && Math.abs(m.funding) >= 0.0001) {
    const dir = m.funding > 0 ? -1 : 1;  // fade the crowd
    if (rejectionL(b, dir) || engulfL(prev, b, dir)) out.push({ dir, name: 'Funding Fade', counter: true, stop: dir === 1 ? b.low - 0.2 * A : b.high + 0.2 * A });
  }
  // 4) Cascade fade (5m/15m): a liquidation-style flush (range ≥3×ATR, volume ≥3×avg) then a reversal candle
  if ((tf === '5m' || tf === '15m') && S.volAvg[i - 1] != null && S.atr[i - 1]) {
    const c = prev, cr = c.high - c.low;
    if (cr >= 3 * S.atr[i - 1] && c.volume >= 3 * S.volAvg[i - 1]) {
      const dir = c.close < c.open ? 1 : -1;     // flush down → long, squeeze up → short
      const mid = (c.high + c.low) / 2;
      const rev = dir === 1 ? b.close > b.open && b.close > c.close && b.close >= (b.high + b.low) / 2 : b.close < b.open && b.close < c.close && b.close <= (b.high + b.low) / 2;
      if (rev && (dir === 1 ? b.close < mid : b.close > mid)) out.push({ dir, name: 'Cascade Fade', counter: true, stop: dir === 1 ? Math.min(c.low, b.low) - 0.1 * A : Math.max(c.high, b.high) + 0.1 * A });
    }
  }
  for (const x of researchSetups(m, tf, bars, S, i)) out.push(x);
  return out;
}

// ===== Research family (from the 5-volume research): rules written down before testing, tracked apart from the old setups =====
// Families: 'core' = the original setups, 'research' = research rules, 'baseline' = random entries (the null model every edge must beat).
const RESEARCH_SETUPS = new Set(['Trend Pullback (ADX)', 'Confirmed Breakout', 'Range Fade (ADX)']);
const BASELINE_SETUP = 'Random Entry (baseline)';
const famOf = (setup) => setup === BASELINE_SETUP ? 'baseline' : RESEARCH_SETUPS.has(setup) ? 'research' : 'core';
const RESEARCH_TFS = new Set(['15m', '30m', '1h', '4h', '1d']);   // research: scalps lose to fees, test day/swing only
// Wilder ADX(14); returns { adx, pdi, mdi } arrays
function adxSeries(bars, p = 14) {
  const n = bars.length, adx = new Array(n).fill(null), pdi = new Array(n).fill(null), mdi = new Array(n).fill(null);
  let tr = 0, pd = 0, md = 0, dxSum = 0, a = null;
  for (let i = 1; i < n; i++) {
    const b = bars[i], q = bars[i - 1], up = b.high - q.high, dn = q.low - b.low;
    const t = Math.max(b.high - b.low, Math.abs(b.high - q.close), Math.abs(b.low - q.close));
    const P = up > dn && up > 0 ? up : 0, Mi = dn > up && dn > 0 ? dn : 0;
    if (i <= p) { tr += t; pd += P; md += Mi; if (i < p) continue; } else { tr = tr - tr / p + t; pd = pd - pd / p + P; md = md - md / p + Mi; }
    const pi = tr ? 100 * pd / tr : 0, mi = tr ? 100 * md / tr : 0, dx = pi + mi ? 100 * Math.abs(pi - mi) / (pi + mi) : 0;
    pdi[i] = pi; mdi[i] = mi;
    if (a === null) { dxSum += dx; if (i === 2 * p - 1) a = dxSum / p; else continue; } else a = (a * (p - 1) + dx) / p;
    adx[i] = a;
  }
  return { adx, pdi, mdi };
}
function researchSetups(m, tf, bars, S, i) {
  const out = []; if (!RESEARCH_TFS.has(tf) || i < 60) return out;
  const b = bars[i], prev = bars[i - 1], A = S.atr[i]; if (!A) return out;
  const D = adxSeries(bars.slice(Math.max(0, i - 200), i + 1)), k = D.adx.length - 1, adx = D.adx[k], adx3 = D.adx[k - 3];
  if (adx == null) return out;
  const e20 = S.ema20[i], e50 = S.ema50[i], r = S.rsi[i];
  // (1) Trend Pullback (ADX): Vol 4 trend-following — trend confirmed by ADX ≥ 20 and EMA20/50 stack, buy the pullback to EMA20 that closes back with the trend
  if (adx >= 20 && e20 != null && e50 != null) {
    for (const dir of [1, -1]) {
      const stack = dir === 1 ? e20 > e50 && b.close > e50 : e20 < e50 && b.close < e50;
      const touched = dir === 1 ? Math.min(prev.low, b.low) <= e20 : Math.max(prev.high, b.high) >= e20;
      const resumed = dir === 1 ? b.close > e20 && b.close > b.open : b.close < e20 && b.close < b.open;
      const rsiOk = r != null && (dir === 1 ? r > 40 && r < 70 : r < 60 && r > 30);
      if (stack && touched && resumed && rsiOk) {
        const swing = dir === 1 ? Math.min(prev.low, b.low) : Math.max(prev.high, b.high);
        let stop = swing - dir * 0.3 * A; if (Math.abs(b.close - stop) < A) stop = b.close - dir * A;
        if (Math.abs(b.close - stop) <= 2.5 * A) out.push({ dir, name: 'Trend Pullback (ADX)', counter: false, stop, fam: 'research' });
      }
    }
  }
  // (2) Confirmed Breakout: Vol 2 — previous candle closed ≥0.25 ATR past the 20-bar range on ≥1.5× volume, this candle holds outside, ADX rising
  if (S.volAvg[i - 1] != null && S.atr[i - 1] && adx3 != null && adx > adx3) {
    let hi = -Infinity, lo = Infinity; for (let j = i - 21; j <= i - 2; j++) { hi = Math.max(hi, bars[j].high); lo = Math.min(lo, bars[j].low); }
    const A1 = S.atr[i - 1], volOk = (prev.volume || 0) >= 1.5 * S.volAvg[i - 1];
    if (volOk && prev.close >= hi + 0.25 * A1 && b.close > hi && b.low > hi - 0.25 * A) out.push({ dir: 1, name: 'Confirmed Breakout', counter: false, stop: Math.min(hi - 0.5 * A, b.low - 0.1 * A), fam: 'research' });
    if (volOk && prev.close <= lo - 0.25 * A1 && b.close < lo && b.high < lo + 0.25 * A) out.push({ dir: -1, name: 'Confirmed Breakout', counter: false, stop: Math.max(lo + 0.5 * A, b.high + 0.1 * A), fam: 'research' });
  }
  // (3) Range Fade (ADX): Vol 4 mean reversion — only when ADX < 20 (no trend), price stretched 2 SD from its 20-bar mean, then turns back
  if (adx < 20) {
    let sm = 0, sq = 0; for (let j = i - 20; j < i; j++) { sm += bars[j].close; sq += bars[j].close ** 2; }
    const mu = sm / 20, sd = Math.sqrt(Math.max(0, sq / 20 - mu * mu)), z = sd ? (prev.close - mu) / sd : 0;
    if (z <= -2 && b.close > b.open && b.close > prev.close) out.push({ dir: 1, name: 'Range Fade (ADX)', counter: true, stop: Math.min(prev.low, b.low) - 0.3 * A, fam: 'research' });
    if (z >= 2 && b.close < b.open && b.close < prev.close) out.push({ dir: -1, name: 'Range Fade (ADX)', counter: true, stop: Math.max(prev.high, b.high) + 0.3 * A, fam: 'research' });
  }
  // (4) Random entry: the research's null model — random side, 1.5 ATR stop. A strategy only has an edge if it beats this after fees.
  if (Math.random() < 0.03) { const dir = Math.random() < 0.5 ? 1 : -1; out.push({ dir, name: BASELINE_SETUP, counter: false, stop: b.close - dir * 1.5 * A, fam: 'baseline' }); }
  return out;
}

// Market regime at bar i (method 4 uses these tags)
function regimeAt(bars, S, i, t) {
  const A = S.atr[i] || 0, e20 = S.ema20[i], e50 = S.ema50[i], c = bars[i].close;
  const trending = e20 != null && e50 != null && A > 0 && Math.abs(e20 - e50) / A >= 1 ? 'trend' : 'chop';
  const atrPct = A / c; let hist = [];
  for (let k = Math.max(15, i - 100); k < i; k++) if (S.atr[k]) hist.push(S.atr[k] / bars[k].close);
  hist.sort((a, b) => a - b);
  const vol = hist.length > 20 && atrPct > hist[Math.floor(hist.length * 0.7)] ? 'hivol' : 'lovol';
  const h = new Date(t).getUTCHours(), wd = new Date(t).getUTCDay();
  const session = h < 7 ? 'Asia' : h < 13 ? 'London' : h < 21 ? 'US' : 'Late';
  return { trend: trending, vol, session, weekend: wd === 0 || wd === 6 };
}


// =================== BRAIN: score, exits, accounts ===================
const FEATS = ['gradeA', 'gradeB', 'htfAgree', 'htfAgainst', 'htf2Agree', 'htf2Against', 'ltfAgree', 'comboEdge', 'trend', 'hivol',
  'asia', 'london', 'us', 'weekend', 'fundCrowd', 'counter', 'stopAtr', 'roomOk', 'volOk', 'btcAgree', 'btcAgainst', 'streak', 'scalp', 'swing', 'mktClosed'];
const FEAT_LABEL = { gradeA: 'A grade', gradeB: 'B grade', htfAgree: 'Higher-TF trend agrees', htfAgainst: 'Higher-TF trend against', htf2Agree: '2nd higher-TF agrees', htf2Against: '2nd higher-TF against',
  ltfAgree: 'Chart trend agrees', comboEdge: 'Setup track record', trend: 'Trending market', hivol: 'High volatility', asia: 'Asia session', london: 'London session', us: 'US session', weekend: 'Weekend',
  fundCrowd: 'Funding crowded on your side', counter: 'Counter-trend setup', stopAtr: 'Wide stop (×ATR)', roomOk: 'Room to target', volOk: 'Volume above average', btcAgree: 'BTC trend agrees', btcAgainst: 'BTC trend against',
  streak: 'Bot on a losing streak', scalp: 'Scalp timeframe', swing: 'Swing timeframe', mktClosed: 'Real stock/commodity market closed' };
// Starting weights = a sensible human checklist. Learning (method 1) replaces them with what the data shows.
const PRIOR = { b: -0.35, gradeA: 0.5, gradeB: 0.2, htfAgree: 0.5, htfAgainst: -0.5, htf2Agree: 0.3, htf2Against: -0.3, ltfAgree: 0.2, comboEdge: 0.9, trend: 0, hivol: 0,
  asia: 0, london: 0, us: 0, weekend: -0.1, fundCrowd: -0.3, counter: -0.3, stopAtr: -0.1, roomOk: 0.2, volOk: 0.15, btcAgree: 0.25, btcAgainst: -0.25, streak: -0.2, scalp: -0.15, swing: 0.05, mktClosed: -0.5 };
const RULES = ['std', 'r1', 'r2', 'trail', 'leave', 'time'];
const pr = (r, d = 0) => (r >= 0 ? '+' : '−') + Math.abs(r * 100).toFixed(d) + '% of risk';   // results are shown as % of the money risked, never as "R"
const RULE_LABEL = { std: 'Half at 1.5× risk, rest at 3×', r1: 'All out at 1× risk', r2: 'All out at 2× risk', trail: 'Trail 20 EMA', leave: 'Exit on tool LEAVE', time: 'Time stop (12 candles)' };

// ---------- state ----------
const { execFileSync } = require('child_process');
const REPO = process.env.GITHUB_REPOSITORY || 'SyntheticMindLab/perps-brain', REPO_URL = process.env.PERPS_REPO_URL || `https://github.com/${REPO}.git`;
const sh = (...a) => execFileSync('git', a, { stdio: ['ignore', 'pipe', 'pipe'], timeout: 180000, maxBuffer: 64e6 }).toString();
// SAFETY: on GitHub every run starts by downloading the saved data. If that download fails, the folder is empty — and saving would wipe
// everything (this happened on 19 Dec 2026, 3:17 AM IST). So: if there is no state here but the data branch exists, stop and let the next run retry.
if (ONCE && !MOCK && process.env.GITHUB_ACTIONS && !fs.existsSync(path.join(DIR, 'state.json'))) {
  let heads = null; try { heads = sh('ls-remote', '--heads', REPO_URL, 'data'); } catch (e) { }
  if (heads === null || /refs\/heads\/data\b/.test(heads)) { console.error('STOP: the saved data did not download. Nothing was changed; the next run will try again.'); process.exit(1); }
}
if (ONCE && !MOCK && fs.existsSync(path.join(DIR, 'state.json')) && !readJson(path.join(DIR, 'state.json'), null)) { console.error('STOP: saved data is damaged (unreadable state.json). Nothing was changed.'); process.exit(1); }
const REC_DIR = path.join(DIR, 'records'); fs.mkdirSync(REC_DIR, { recursive: true });
const readLines = (f) => { try { return fs.readFileSync(f, 'utf8').split('\n').filter(x => x.trim()); } catch (e) { return []; } };
// One-time recovery of the history lost in that wipe. GitHub still keeps the last good save (commit below); it is joined with everything since.
const LOST_SAVE = process.env.PERPS_LOST || '7623ebe25061c653ac6a6b0d1289c5fa4f3c34c7';
function joinHistory(oldDir) {
  const J = (d, f) => JSON.parse(fs.readFileSync(path.join(d, f), 'utf8')), O = J(oldDir, 'state.json'), C = readJson(path.join(DIR, 'state.json'), null); if (!C) throw new Error('no current state');
  const LO = J(oldDir, 'learn.json'), LC = readJson(path.join(DIR, 'learn.json'), {});
  const uniq = (a, b) => { const seen = new Set(), out = []; for (const ln of [...a, ...b]) { let id; try { id = JSON.parse(ln).id; } catch (e) { continue; } if (seen.has(id)) continue; seen.add(id); out.push(ln); } return out; };
  const files = {};                                                         // work everything out first, write at the end
  for (const f of fs.readdirSync(path.join(oldDir, 'records'))) files['records/' + f] = uniq(readLines(path.join(oldDir, 'records', f)), readLines(path.join(REC_DIR, f)));
  for (const f of fs.readdirSync(oldDir).filter(f => /^trades-\w+\.jsonl$/.test(f))) files[f] = uniq(readLines(path.join(oldDir, f)), readLines(path.join(DIR, f)));
  const A = {};
  for (const id of new Set([...Object.keys(O.accounts), ...Object.keys(C.accounts)])) {
    const o = O.accounts[id], c = C.accounts[id]; if (!o || !c) { A[id] = o || c; continue; }
    const oEq = o.curve.length ? o.curve[o.curve.length - 1][1] : o.cash, shift = oEq - c.start, a = A[id] = { ...o, name: c.name, desc: c.desc };
    a.cash = o.cash + (c.cash - c.start); a.positions = [...o.positions, ...c.positions];
    const all = (files[`trades-${id}.jsonl`] || []).map(x => JSON.parse(x)).sort((x, y) => y.closeT - x.closeT); a.closed = all.slice(0, 300);
    for (const k of ['n', 'w', 'sumR', 'pnl', 'fees']) a[k] = o[k] + c[k];
    a.curve = [...o.curve, ...c.curve.map(([t, v]) => [t, +(v + shift).toFixed(2)])];
    let pk = 0, dd = 0; for (const [, v] of a.curve) { pk = Math.max(pk, v); dd = Math.max(dd, (pk - v) / pk); } a.peak = Math.max(o.peak, pk); a.maxDD = Math.max(o.maxDD, dd);
    a.skips = { ...o.skips }; for (const k in c.skips) a.skips[k] = (a.skips[k] || 0) + c.skips[k];
    Object.assign(a, { lossStreak: c.lossStreak, cooldownUntil: 0, pausedUntil: 0, day: null, week: null, daily: {}, dailyBuilt: false, dailyV: 0 }); delete a.modeStats;
  }
  const st = { ...O, ...C, accounts: A, trackers: [...O.trackers, ...C.trackers], pending: [], aiv: { ...O.aiv, ...C.aiv }, modeLog: [...(O.modeLog || []), ...(C.modeLog || [])], evN: Math.max(O.evN || 0, C.evN || 0), recovered: LOST_SAVE, learnRequested: { by: 'recovery', t: Date.now() } };
  const lrn = { ...LC, ...LO, changes: [...(LC.changes || []), ...(LO.changes || [])].sort((x, y) => y.t - x.t).slice(0, 300), reviews: [...(LC.reviews || []), ...(LO.reviews || [])], lastRun: LO.lastRun };
  for (const [f, lines] of Object.entries(files)) { const full = path.join(DIR, f); fs.mkdirSync(path.dirname(full), { recursive: true }); fs.writeFileSync(full, lines.join('\n') + '\n'); }
  fs.mkdirSync(path.join(DIR, 'replays'), { recursive: true });
  for (const f of fs.readdirSync(path.join(oldDir, 'replays'))) if (!fs.existsSync(path.join(DIR, 'replays', f))) fs.copyFileSync(path.join(oldDir, 'replays', f), path.join(DIR, 'replays', f));
  writeJsonAtomic(path.join(DIR, 'learn.json'), lrn); writeJsonAtomic(path.join(DIR, 'state.json'), st);
  return { trades: Object.entries(files).filter(([f]) => f.startsWith('trades-')).reduce((x, [, l]) => x + l.length, 0), records: Object.entries(files).filter(([f]) => f.startsWith('records/rec-')).reduce((x, [, l]) => x + l.length, 0) };
}
if (ONCE && !MOCK && LOST_SAVE !== 'off' && fs.existsSync(path.join(DIR, 'state.json')) && (readJson(path.join(DIR, 'state.json'), {}) || {}).recovered !== LOST_SAVE) {
  const tmp = fs.mkdtempSync(path.join(require('os').tmpdir(), 'lost-'));
  try {
    const cur = readJson(path.join(DIR, 'state.json'), {}), born = cur.accounts && cur.accounts.brain && cur.accounts.brain.born;
    if (!born || born < Date.UTC(2026, 11, 18, 21, 0)) throw new Error('this data was never wiped — nothing to recover');
    sh('init', '-q', tmp); sh('-C', tmp, 'fetch', '-q', '--depth', '1', REPO_URL, LOST_SAVE); sh('-C', tmp, 'checkout', '-q', 'FETCH_HEAD');
    const r = joinHistory(tmp); log(`RECOVERED lost history: now ${r.trades} bot trades and ${r.records} research trades`);
  } catch (e) { log('History recovery:', String(e.message || e).slice(0, 200)); }
  try { fs.rmSync(tmp, { recursive: true, force: true }); } catch (e) { }
}
const SAMPLE = { '1m': 0.1, '5m': 0.3 };   // scalps are very numerous: learn from a sample, count them all in stats
const STATE_FILE = path.join(DIR, 'state.json'), LEARN_FILE = path.join(DIR, 'learn.json'), REPLAY_DIR = path.join(DIR, 'replays');
fs.mkdirSync(REPLAY_DIR, { recursive: true });
let learn = Object.assign({ weights: { champ: { ...PRIOR }, chal: null }, rules: [], changes: [], exitChoice: {}, lastRun: 0, chalBirth: null, reviews: [] }, readJson(LEARN_FILE, {}));
if (!learn.learnedOnce) learn.lastRun = 0;   // repair: older versions stamped lastRun even when there was too little data, which blocked the first real run
const saveLearn = () => writeJsonAtomic(LEARN_FILE, learn);
let ST = readJson(STATE_FILE, null) || { accounts: {}, pending: [], trackers: [], signals: [] };
const SIGS = ST.signals;                 // recent signals (newest last), for the app feed
const saveState = () => { ST.signals = SIGS.slice(-400); writeJsonAtomic(STATE_FILE, ST); };

function newAccount(id, name, desc) {
  return { id, name, desc, start: cfg.startBalance, cash: cfg.startBalance, positions: [], closed: [], n: 0, w: 0, sumR: 0, pnl: 0, fees: 0,
    peak: cfg.startBalance, maxDD: 0, curve: [[now(), cfg.startBalance]], lossStreak: 0, cooldownUntil: 0, day: null, dayEq: cfg.startBalance, born: now(), skips: {} };
}
function ensureAccounts() {
  const A = ST.accounts;
  if (!A.brain) A.brain = newAccount('brain', 'Brain', 'Confidence-sized, learns weekly, guards on');
  if (!A.aggressive) A.aggressive = newAccount('aggressive', 'Aggressive', 'Your style: up to 20% risk, max leverage, every signal');
  if (!A.flat) A.flat = newAccount('flat', 'Every signal 1%', 'Baseline: 1% risk on every signal');
  if (!A.scalper) A.scalper = newAccount('scalper', 'Scalper', 'Scalps only: 1m and 5m signals, 1% risk, out within 30 minutes');
  if (!A.research) A.research = newAccount('research', 'Research', 'Research strategies only: 1% risk, ≤3× leverage, 5-of-7 confluence, daily −3% / weekly −6% stops, drawdown brakes');
  const D = cfg.noPauses ? { brain: 'Sizes by confidence, learns every week. Never pauses after losses', research: 'Research rules only: 1% risk per trade, up to 3× leverage, 5 of 7 checks must pass. Never pauses after losses' } : {};
  for (const k in D) if (A[k]) A[k].desc = D[k];
  if (A.flat) { A.flat.name = 'Flat'; A.flat.desc = 'The yardstick: risks 1% on every signal it has margin for'; }
  for (const a of Object.values(A)) { const s = {}; for (const [k, v] of Object.entries(a.skips || {})) { const r = k.startsWith('RESEARCH CALL: ') ? 'RESEARCH CALL: ' : '', kk = r + skipKey(k.slice(r.length)); s[kk] = (s[kk] || 0) + v; } a.skips = s; }
  if (learn.weights.chal && !A.challenger) A.challenger = newAccount('challenger', 'Challenger', 'Brain with newly learned weights — promoted if it beats Brain');
  if (!learn.weights.chal && A.challenger) delete A.challenger;
}

// ---------- combo / regime stats (methods 2, 3, 4) ----------
const COMBO = new Map(), REG = new Map();
const comboKey = (s) => `${s.setup}|${s.tf}|${s.kind}`;
const AISTAT = {};   // verdict → { n, sum, w } over finished research trades
// Trades on the same day mostly win or lose together (one market move), and BTC on Pump.fun and BTC on Binance are one trade, not two.
// So evidence is judged per day, and twins count once. Without this, a lucky week looks like proof.
const SEEN = new Set(), twinKey = (r) => `${String(r.coin).replace(/^BN:|^xyz:/, '').replace(/USD[TC]$/, '').replace(/^(1000|k)(?=[A-Z])/, '')}|${r.tf}|${r.setup}|${r.dir}|${r.t}`;
const addDay = (o, day, n, sum) => { const d = (o.days = o.days || {})[day] || (o.days[day] = [0, 0]); d[0] += n; d[1] += sum; };
const PROOF = { n: 100, days: 20 };
function dayProof(o) { // average with a range worked out from whole days; first and second half must both make money
  const D = Object.entries(o.days || {}).sort((a, b) => a[0] < b[0] ? -1 : 1).map(x => x[1]), n = D.reduce((s, d) => s + d[0], 0), k = D.length; if (!n) return { n: 0, days: 0, mean: 0, lo: null, hi: null, halves: false };
  const m = D.reduce((s, d) => s + d[1], 0) / n, se = k > 1 ? Math.sqrt(k / (k - 1) * D.reduce((s, d) => s + (d[1] - m * d[0]) ** 2, 0)) / n : Infinity, h = k >> 1, sm = (a) => a.reduce((s, d) => s + d[1], 0);
  return { n, days: k, mean: m, lo: k > 1 ? m - 2.1 * se : null, hi: k > 1 ? m + 2.1 * se : null, halves: k > 1 && sm(D.slice(0, h)) > 0 && sm(D.slice(h)) > 0 };
}
function proofOf(o, rnd) { // what is still missing before real money makes sense
  const p = dayProof(o), miss = [];
  if (p.n < PROOF.n) miss.push(`${p.n} of ${PROOF.n} trades`); if (p.days < PROOF.days) miss.push(`${p.days} of ${PROOF.days} days`);
  if (!(p.mean > 0)) miss.push('loses money after fees'); else if (!(p.lo > 0)) miss.push('could still be luck'); if (p.mean > 0 && !p.halves) miss.push('did not win in both halves of the test');
  if (rnd && rnd.n >= 30 && p.mean <= rnd.mean) miss.push('no better than random entries');
  return { ...p, ok: !miss.length, miss };
}
function addRecordStats(r) {
  const tk = twinKey(r); if (SEEN.has(tk)) return; SEEN.add(tk);
  if (r.ai && r.ai.v) for (const key of [r.ai.v, r.ai.v + (r.ai.c >= 70 ? '_hi' : '_lo')]) { const a = AISTAT[key] || (AISTAT[key] = { n: 0, sum: 0, w: 0 }); a.n++; a.sum += r.res.std; if (r.res.std > 0) a.w++; }
  else { const a = AISTAT.none || (AISTAT.none = { n: 0, sum: 0, w: 0 }); a.n++; a.sum += r.res.std; if (r.res.std > 0) a.w++; }
  const k = `${r.setup}|${r.tf}|${r.kind}`;
  let c = COMBO.get(k); if (!c) COMBO.set(k, c = { key: k, setup: r.setup, tf: r.tf, kind: r.kind, n: 0, sum: 0, sum2: 0, w: 0, recent: [], v: {} });
  const x = r.res.std; c.n++; c.sum += x; c.sum2 += x * x; if (x > 0) c.w++; c.recent.push(x); if (c.recent.length > 50) c.recent.shift(); addDay(c, istDay(r.t), 1, x);
  for (const rule of RULES) { if (r.res[rule] == null) continue; const v = c.v[rule] || (c.v[rule] = { n: 0, sum: 0, w: 0, recent: [] }); v.n++; v.sum += r.res[rule]; if (r.res[rule] > 0) v.w++; v.recent.push(r.res[rule]); if (v.recent.length > 100) v.recent.shift(); }
  const rk = `${k}|${r.reg.trend}|${r.reg.vol}|${r.reg.session}`;
  const g = REG.get(rk) || { n: 0, sum: 0 }; g.n++; g.sum += x; REG.set(rk, g);
}
function comboStatus(c) {
  if (!c || c.n < 30) return { status: 'WAIT', mult: 0.5, mean: c ? c.sum / Math.max(1, c.n) : 0, n: c ? c.n : 0, win: c && c.n ? +(c.w / c.n).toFixed(3) : null };
  const m = c.sum / c.n, sd = Math.sqrt(Math.max(1e-9, c.sum2 / c.n - m * m)), lo = Math.min(m - 1.64 * sd / Math.sqrt(c.n), dayProof(c).lo ?? -1), rec = mean(c.recent);
  const win = +(c.w / c.n).toFixed(3);
  if (m > 0 && rec > 0) return { status: 'ON', mult: lo > 0 ? 1.25 : 1, mean: m, n: c.n, recent: rec, lo, win };
  if (m > 0 || rec > 0) return { status: 'THIN', mult: 0.5, mean: m, n: c.n, recent: rec, lo, win };
  return { status: 'OFF', mult: 0, mean: m, n: c.n, recent: rec, lo, win };
}
// Quick losers finish before slow winners. Counting only finished trades makes the newest days look worse than they are, so unfinished ones count at the current price.
let _od = { t: 0, m: new Map() };
function openDays() {
  if (Date.now() - _od.t < 60000) return _od.m; const out = new Map(), seen = new Set();
  for (const res of ST.trackers) { const s = res.meta, tr = res.trackers[0], k = twinKey(s); if (SEEN.has(k) || seen.has(k)) continue; let v = null;
    if (tr.done) v = trR(tr); else { const px0 = lastPx(tr.coin); if (px0) v = trR({ ...tr, fills: [...tr.fills, { frac: tr.left, px: px0, maker: false }] }); }
    if (v == null || !isFinite(v)) continue; seen.add(k); const key = `${s.setup}|${s.tf}|${s.kind}`; if (!out.has(key)) out.set(key, {}); addDay(out.get(key), istDay(s.t), 1, v); }
  _od = { t: Date.now(), m: out }; return out;
}
const withOpen = (c) => { const o = openDays().get(c.key); if (!o) return c; const x = { days: {} }; for (const q of [c, o]) for (const [d, v] of Object.entries(q.days || {})) addDay(x, d, v[0], v[1]); return x; };
const comboProof = (c) => { if (!c) return { n: 0, days: 0, ok: false, miss: ['no finished trades yet'] }; const b = c.setup === BASELINE_SETUP ? null : COMBO.get(`${BASELINE_SETUP}|${c.tf}|${c.kind}`); return proofOf(withOpen(c), b && dayProof(withOpen(b))); };
function comboEdgeFeat(c) { // shrunk mean R, so a few lucky trades don't count much
  if (!c) return 0; const m = c.sum / (c.n + 20); return clamp(m / 0.4, -1, 1);
}
function exitFor(s) { // method 3: learned exit per combo, else a style default
  const learned = learn.exitChoice[comboKey(s)];
  if (learned) return learned.rule;
  return s.style === 'Scalp' ? 'r1' : s.style === 'Swing' ? 'trail' : 'std';
}
function regimeBad(s) { // method 4
  const g = REG.get(`${comboKey(s)}|${s.reg.trend}|${s.reg.vol}|${s.reg.session}`);
  return g && g.n >= 20 && g.sum / g.n < -0.1 ? g : null;
}
function avoidRuleFor(s) { // method 5
  for (const r of learn.rules) if (r.enabled && Object.entries(r.when).every(([k, v]) => attrOf(s, k) === v)) return r;
  return null;
}
function attrOf(s, k) {
  switch (k) {
    case 'setup': return s.setup; case 'style': return s.style; case 'kind': return s.kind; case 'dir': return s.dir === 1 ? 'long' : 'short';
    case 'trend': return s.reg.trend; case 'vol': return s.reg.vol; case 'session': return s.reg.session; case 'weekend': return s.reg.weekend ? 'weekend' : 'weekday';
    case 'htf': return s.htf === (s.dir === 1 ? 'BULL' : 'BEAR') ? 'with HTF' : s.htf === (s.dir === 1 ? 'BEAR' : 'BULL') ? 'against HTF' : 'HTF mixed';
    case 'grade': return s.grade;
  }
}

// ---------- features + confidence score (method 1 learns the weights) ----------
function trendOf(m, iv, t) {
  const a = m && m.bars[iv]; if (!a || a.length < 60) return 'UNKNOWN';
  let idx = a.length - 1; while (idx >= 0 && a[idx].timestamp + IV_MS[iv] > t) idx--;
  if (idx < 55) return 'UNKNOWN';
  const S = Engine.series(a.slice(Math.max(0, idx - 250), idx + 1)); return Engine.trendAt(a.slice(Math.max(0, idx - 250), idx + 1), S, Math.min(idx, 250));
}
function features(s, m) {
  const want = s.dir === 1 ? 'BULL' : 'BEAR', against = s.dir === 1 ? 'BEAR' : 'BULL';
  const btc = s.kind === 'crypto' && s.coin !== 'BTC' ? trendOf(M.get('BTC'), '1h', s.t) : 'UNKNOWN';
  const ch = (txt) => { const c = s.checks.find(x => x.t.startsWith(txt)); return c ? c.ok === true : false; };
  const f = {
    gradeA: s.grade === 'A' ? 1 : 0, gradeB: s.grade === 'B' ? 1 : 0,
    htfAgree: s.htf === want ? 1 : 0, htfAgainst: s.htf === against ? 1 : 0, htf2Agree: s.htf2 === want ? 1 : 0, htf2Against: s.htf2 === against ? 1 : 0,
    ltfAgree: s.ltf === want ? 1 : 0, comboEdge: comboEdgeFeat(COMBO.get(comboKey(s))), trend: s.reg.trend === 'trend' ? 1 : 0, hivol: s.reg.vol === 'hivol' ? 1 : 0,
    asia: s.reg.session === 'Asia' ? 1 : 0, london: s.reg.session === 'London' ? 1 : 0, us: s.reg.session === 'US' ? 1 : 0, weekend: s.reg.weekend ? 1 : 0,
    fundCrowd: m.funding != null && (s.dir === 1 ? m.funding >= 0.00005 : m.funding <= -0.00005) ? 1 : 0, counter: s.counter ? 1 : 0,
    stopAtr: clamp((s.riskAtr || 1) - 1.2, -1, 2), roomOk: ch('Room') ? 1 : 0, volOk: ch('Signal candle volume') ? 1 : 0,
    btcAgree: btc === want ? 1 : 0, btcAgainst: btc === against ? 1 : 0, streak: clamp((ST.accounts.brain ? ST.accounts.brain.lossStreak : 0) / 3, 0, 1),
    scalp: s.style === 'Scalp' ? 1 : 0, swing: s.style === 'Swing' ? 1 : 0, mktClosed: marketClosed(s.kind, s.coin, s.t) ? 1 : 0,
  };
  return FEATS.map(k => f[k]);
}
const sigm = (z) => 1 / (1 + Math.exp(-z));
function scoreWith(W, x) { let z = W.b || 0; FEATS.forEach((k, i) => { z += (W[k] || 0) * (x[i] || 0); }); return Math.round(100 * sigm(z)); }
function topReasons(W, x, n = 4) {
  return FEATS.map((k, i) => ({ k, v: (W[k] || 0) * (x[i] || 0) })).filter(o => Math.abs(o.v) >= 0.05).sort((a, b) => Math.abs(b.v) - Math.abs(a.v)).slice(0, n)
    .map(o => (o.v > 0 ? '+' : '−') + ' ' + FEAT_LABEL[o.k]);
}

// ---------- exit trackers (one engine for research variants and real paper positions) ----------
const fees = (coin) => { const m = coin && M.get(coin); return m && m.venue === 'binance' ? { taker: cfg.binFeeTaker / 100, maker: cfg.binFeeMaker / 100 } : { taker: cfg.feeTakerPct / 100, maker: cfg.feeMakerPct / 100 }; };
function newTracker(sig, rule, entry, fillT) {
  const R = Math.abs(entry - sig.stop);
  return { sig: sig.id, coin: sig.coin, tf: sig.tf, dir: sig.dir, rule, entry, initStop: sig.stop, stop: sig.stop, R, fillT, checkedTo: fillT, tfSeen: 0, maxFav: 0, minFav: 0,
    fills: [], left: 1, fundR: 0, done: false };
}
function trFill(tr, frac, px, maker, why, t) { tr.fills.push({ frac, px, maker, why }); tr.left = +(tr.left - frac).toFixed(6); if (tr.left <= 1e-6) { tr.done = true; tr.exitT = t; tr.reason = why; } }
function trR(tr) { // net R per unit risk incl. fees + funding
  const f = fees(tr.coin); let r = 0, fee = f.taker * tr.entry;
  for (const x of tr.fills) { r += x.frac * tr.dir * (x.px - tr.entry); fee += x.frac * x.px * (x.maker ? f.maker : f.taker); }
  return (r - fee) / tr.R + tr.fundR;
}
function tr1m(tr, b) { // price-level exits on a closed 1m candle
  const d = tr.dir, R = tr.R, e = tr.entry;
  tr.maxFav = Math.max(tr.maxFav, ((d === 1 ? b.high : b.low) - e) * d / R); tr.minFav = Math.min(tr.minFav, ((d === 1 ? b.low : b.high) - e) * d / R);
  const hit = (lvl, fav) => fav ? (d === 1 ? b.high >= lvl : b.low <= lvl) : (d === 1 ? b.low <= lvl : b.high >= lvl);
  const stopPx = d === 1 ? Math.min(tr.stop, b.open) : Math.max(tr.stop, b.open);
  const t = b.timestamp + MIN, slip = 0;
  if (hit(tr.stop, false)) { trFill(tr, tr.left, stopPx, false, tr.stop === tr.initStop ? 'Stop' : 'Stop (moved)', t); return; }
  const lv = (k) => e + d * k * R;
  switch (tr.rule) {
    case 'std':
      if (!tr.tp1 && hit(lv(1.5), true)) { tr.tp1 = 1; trFill(tr, 0.5, lv(1.5), true, 'TP1', t); tr.stop = e; }
      if (tr.tp1 && !tr.done && hit(lv(3), true)) trFill(tr, tr.left, lv(3), true, 'TP2', t); break;
    case 'r1': if (hit(lv(1), true)) trFill(tr, 1, lv(1), true, 'Target (1× risk)', t); break;
    case 'r2': if (hit(lv(2), true)) trFill(tr, 1, lv(2), true, 'Target (2× risk)', t); break;
    case 'trail': if (tr.maxFav >= 1 && tr.stop !== e && d * (tr.stop - e) < 0) tr.stop = e; if (hit(lv(6), true)) trFill(tr, tr.left, lv(6), true, 'Target (6× risk)', t); break;
    case 'leave': if (hit(lv(5), true)) trFill(tr, tr.left, lv(5), true, 'Target (5× risk)', t); break;
    case 'time': if (hit(lv(3), true)) trFill(tr, tr.left, lv(3), true, 'Target (3× risk)', t); break;
  }
}
function trTf(tr, bars, S, ci, ctx) { // indicator exits on a closed candle of the signal timeframe
  if (tr.done) return; const b = bars[ci]; if (b.timestamp + IV_MS[tr.tf] <= tr.fillT) return;
  tr.tfSeen++; const d = tr.dir, t = b.timestamp + IV_MS[tr.tf];
  if (tr.rule === 'trail' && tr.tfSeen >= 2 && S.ema20[ci] != null && (d === 1 ? b.close < S.ema20[ci] : b.close > S.ema20[ci])) trFill(tr, tr.left, b.close, false, 'Closed through 20 EMA', t);
  if (tr.rule === 'leave') { const v = Engine.manage(bars, S, ci, { dir: d, entry: tr.entry, stop: tr.stop, initStop: tr.initStop, tp1: tr.entry + d * 1.5 * tr.R, tp2: tr.entry + d * 3 * tr.R, tp1Done: false }, null, ctx); if (v.action === 'LEAVE') trFill(tr, tr.left, b.close, false, 'Tool said LEAVE', t); }
  if (tr.rule === 'time' && tr.tfSeen >= 12) trFill(tr, tr.left, b.close, false, 'Time stop', t);
}

// ---------- accounts: sizing, positions, money ----------
function equityOf(a) { let u = 0; for (const p of a.positions) { const m = M.get(p.coin), last = m && m.cur1m ? m.cur1m.close : p.entry; u += p.left * p.coins * p.dir * (last - p.entry) + p.realised; } return a.cash + u; }
function marginUsed(a) { return a.positions.reduce((s, p) => s + p.margin * p.left, 0); }
const riskLeft = (p) => p.dir * (p.entry - p.tr.stop) > p.entry * 1e-9 ? p.riskUsd * p.left : 0;   // money still at risk (0 once the stop sits at the entry price or better)
function levCapForLiq(sd, maxLev) { return Math.max(1, Math.floor(1 / (2 * sd + 1 / (2 * maxLev)))); } // liquidation ≥ 2× stop distance away
const TIERS = [{ min: 90, name: 'Max', risk: 4, lev: [25, 40] }, { min: 75, name: 'High', risk: 2, lev: [10, 20] }, { min: 60, name: 'Medium', risk: 1, lev: [5, 10] }, { min: 0, name: 'Low', risk: 0.5, lev: [3, 5] }];
const tierOf = (score) => TIERS.find(t => score >= t.min);
const rmode = (id) => id === 'research' ? 'only' : ((ST.researchMode || {})[id] || ((ST.researchOn || {})[id] ? 'only' : 'own'));   // own | only | both
function sizeFor(a, s, m, entry) {
  const f = fees(s.coin), sd = Math.abs(entry - s.stop) / entry, eq = equityOf(a); let free = a.cash - marginUsed(a);
  const maxLev = m.maxLev || 10, liqCap = levCapForLiq(sd, maxLev);
  const twin = (c) => { const x = M.get(c); return (x && x.src) || c; };
  if (a.positions.some(p => twin(p.coin) === twin(s.coin))) return { skip: 'already in this market' };
  const bo = blackoutNow(); if (bo) return { skip: 'event blackout: ' + (bo.why || 'no new trades') };
  if (marketClosed(s.kind, s.coin, now())) return { skip: 'real market closed (stocks/commodities)' };
  const fam = famOf(s.setup);
  if (fam === 'baseline') return { skip: 'baseline (research only)', silent: true };
  if ((s.style === 'Scalp') !== (a.id === 'scalper')) return { skip: a.id === 'scalper' ? 'not a scalp' : 'scalps are left to the Scalper bot', silent: true };   // fees eat ~70% of the risk on a scalp: only one bot tests them
  if (a.id === 'scalper') {
    const C = cfg.scalper, feeShare = 2 * f.taker / Math.max(1e-9, sd);
    if (feeShare > C.maxFeeShare) return { skip: `fees would eat ${Math.round(feeShare * 100)}% of the risk (stop too tight for the fees)` };
    if (a.positions.length >= C.maxOpen) return { skip: 'max open positions' };
    const riskUsd = eq * C.riskPct / 100, notional = riskUsd / (sd + 2 * f.taker); let lev = 1;
    while ((notional / lev > eq * 0.05 || notional / lev > Math.max(0, free) * 0.9) && lev < Math.min(maxLev, liqCap)) lev++;
    if (notional / lev > Math.max(0, free) * 0.9) return { skip: 'not enough free margin' };
    if (notional < (s.venue === 'binance' ? 5 : 10)) return { skip: 'size below exchange minimum' };
    return { riskUsd: notional * (sd + 2 * f.taker), lev, notional, margin: notional / lev, tier: { name: 'Scalp 1%', explore: false, mult: 1 }, liq: Engine.liqPrice(entry, s.dir, lev, maxLev) };
  }
  const rm = rmode(a.id);   // research-call switch: own = only own signals · only = only research calls · both = run side by side
  if ((rm === 'only' && fam !== 'research') || (rm === 'own' && fam === 'research' && a.id !== 'research')) return { skip: 'other strategy family', silent: true };
  if (a.id === 'research') return sizeResearch(a, s, m, entry, f, sd, eq, free, maxLev);
  // Research-only mode: size the call exactly like the Research account does (1% risk, low leverage, 5-of-7 confluence), counting only research positions
  // and ignoring this account's own drawdown/loss brakes (on a copy, so nothing leaks into its own-signals mode).
  if (a.id !== 'research' && fam === 'research') return sizeResearch({ ...a, pausedUntil: 0, peak: eq, dayEq: eq, weekEq: eq, positions: a.positions.filter(p => famOf(p.setup) === 'research') }, s, m, entry, f, sd, eq, free, maxLev);
  // Both mode: own trades may not eat the slice reserved for research calls (25% of equity, minus what research already uses)
  if (rm === 'both') free = Math.max(0, free - Math.max(0, 0.25 * eq - marginUsed({ positions: a.positions.filter(p => famOf(p.setup) === 'research') })));
  let riskUsd, lev, tier = null;
  if (a.id === 'flat') { riskUsd = eq * 0.01; lev = 1; }
  else if (a.id === 'aggressive') { riskUsd = eq * (2 + (s.score / 100) * (cfg.aggressive.maxRiskPct - 2)) / 100; lev = maxLev; }
  else {
    const B = cfg.brain, score = a.id === 'challenger' ? s.scoreC : s.score;
    if (score < B.minScore) return { skip: `score ${score} below ${B.minScore}` };
    const feeShare = 2 * f.taker / Math.max(1e-9, sd);
    if (feeShare > B.maxFeeShare) return { skip: `fees would eat ${Math.round(feeShare * 100)}% of the risk (stop too tight for the fees)` };
    const cs = comboStatus(COMBO.get(comboKey(s)));
    let mult = cs.mult, explore = false;
    if (cs.status === 'OFF') { if (Math.random() < 0.1) { mult = 0.25; explore = true; } else return { skip: `setup OFF in Edge lab (${pr(cs.mean)} avg)` }; }
    if (B.scalpOnlyIfProven && s.style === 'Scalp' && cs.status !== 'ON') return { skip: 'scalp setup not proven after fees yet' };
    const rule = avoidRuleFor(s); if (rule) return { skip: `avoid rule: ${rule.text}` };
    const rb = regimeBad(s); if (rb) return { skip: `loses in this market mood (${pr(rb.sum / rb.n)}, ${rb.n} trades)` };
    if (cfg.noPauses) a.pausedUntil = 0;
    if (!cfg.noPauses && now() < a.cooldownUntil) return { skip: 'cooldown after losses' };
    if (!cfg.noPauses && now() < (a.pausedUntil || 0)) return { skip: 'drawdown breaker pause' };
    if (!cfg.noPauses && eq <= a.peak * (1 - B.ddBreakPct / 100)) { a.pausedUntil = now() + DAY; a.peak = eq; note('Risk', `Drawdown breaker: ${a.name || a.id} fell ${B.ddBreakPct}% from its peak — no new trades for 24h.`); return { skip: 'drawdown breaker pause' }; }
    if (a.positions.filter(p => p.kind === 'crypto' && s.kind === 'crypto' && p.dir === s.dir).length >= B.maxSameSide) return { skip: 'too many same-direction crypto bets (they move together)' };
    if (!cfg.noPauses && eq <= a.dayEq * (1 - B.dailyLossPct / 100)) return { skip: `daily loss limit −${B.dailyLossPct}%` };
    if (a.positions.length >= B.maxOpen) return { skip: 'max open positions' };
    tier = tierOf(score); riskUsd = eq * tier.risk / 100 * mult;
    const sameSide = a.positions.filter(p => p.kind === s.kind && p.dir === s.dir).reduce((x, p) => x + riskLeft(p), 0);
    if (sameSide + riskUsd > eq * B.sameSideRiskPct / 100) return { skip: 'too much risk already on this side' };
    lev = Math.min(tier.lev[0], maxLev, liqCap); tier = { ...tier, explore, mult };
  }
  let notional = riskUsd / (sd + f.taker + f.taker);
  const budget = Math.max(0, free) * (a.id === 'aggressive' ? 0.95 : 0.9);
  const maxLevAllowed = a.id === 'aggressive' ? maxLev : Math.min(maxLev, liqCap, tier ? tier.lev[1] : maxLev);
  if (a.id === 'flat') while (notional / lev > eq * 0.05 && lev < maxLevAllowed) lev++;   // the risk stays 1%; only the locked margin gets smaller, so more signals can be tested
  while (notional / lev > budget && lev < maxLevAllowed) lev++;
  if (a.id !== 'aggressive' && tier) lev = Math.max(lev, Math.min(tier.lev[0], maxLevAllowed));
  if (notional / lev > budget) { if (a.id === 'aggressive' && budget > 1) notional = budget * lev; else return { skip: 'not enough free margin' }; }
  if (notional < 10) return { skip: 'size below $10 minimum' };
  riskUsd = notional * (sd + 2 * f.taker);
  return { riskUsd, lev, notional, margin: notional / lev, tier, liq: Engine.liqPrice(entry, s.dir, lev, maxLev) };
}
// Research account: the research's risk rules for a $500 account (Vol 4/5)
function sizeResearch(a, s, m, entry, f, sd, eq, free, maxLev) {
  const R = cfg.research;
  if (s.score < 0) return { skip: 'bad score' };
  const feeShare = 2 * f.taker / Math.max(1e-9, sd);
  if (feeShare > R.maxFeeShare) return { skip: `fees would eat ${Math.round(feeShare * 100)}% of the risk (research max ${R.maxFeeShare * 100}%)` };
  const ok = (s.checks || []).filter(c => c.startsWith('✓')).length, total = (s.checks || []).length;
  if (ok < Math.min(5, total - 1)) return { skip: `confluence ${ok}/${total} (research needs 5 of 7)` };
  if (s.checks.some(c => c.startsWith('✗') && /AGAINST/.test(c))) return { skip: 'higher timeframe against (research: no trade on conflict)' };
  const c = COMBO.get(comboKey(s));
  if (c && c.n >= 100) { const q = dayProof(withOpen(c)); if (q.hi != null && q.hi < 0) return { skip: 'setup proven to lose after 100+ trades' }; }
  if (cfg.noPauses) a.pausedUntil = 0;
  if (!cfg.noPauses && now() < (a.pausedUntil || 0)) return { skip: 'drawdown pause' };
  const dd = (a.peak - eq) / a.peak;
  if (!cfg.noPauses && dd >= R.ddPausePct / 100) { a.pausedUntil = now() + 3 * DAY; a.peak = eq; note('Risk', `Research account fell ${R.ddPausePct}% from its peak — paused 3 days (research rule).`); return { skip: 'drawdown pause' }; }
  if (!cfg.noPauses && eq <= a.dayEq * (1 - R.dailyLossPct / 100)) return { skip: `daily loss limit −${R.dailyLossPct}%` };
  if (!cfg.noPauses && eq <= (a.weekEq || a.start) * (1 - R.weeklyLossPct / 100)) return { skip: `weekly loss limit −${R.weeklyLossPct}%` };
  if (a.positions.filter(p => riskLeft(p) > 0).length >= R.maxOpen || a.positions.length >= 2 * R.maxOpen) return { skip: 'max open positions' };
  let riskUsd = eq * R.riskPct / 100 * (dd >= R.ddHalvePct / 100 ? 0.5 : 1);
  const open = a.positions.reduce((x, p) => x + riskLeft(p), 0);
  if (open + riskUsd > eq * R.maxOpenRiskPct / 100) return { skip: `total open risk above ${R.maxOpenRiskPct}%` };
  const notional = riskUsd / (sd + 2 * f.taker);
  // liquidation must sit at least 2× the stop distance away → leverage ≤ ~1/(2·stop%) and never above the research cap
  const lev = Math.max(1, Math.min(R.maxLev, maxLev, Math.floor(1 / (2.2 * sd))));
  if (notional / lev > Math.max(0, free) * 0.9) return { skip: 'not enough free margin' };
  if (notional < (s.venue === 'binance' ? 5 : 10)) return { skip: 'size below exchange minimum' };
  return { riskUsd: notional * (sd + 2 * f.taker), lev, notional, margin: notional / lev, tier: { name: 'Research 1%', explore: false, mult: 1 }, liq: Engine.liqPrice(entry, s.dir, lev, maxLev) };
}
const skipKey = (t) => t.split(' (')[0].split(':')[0].replace(/score -?\d+ below \d+/, 'score too low').replace(/fees would eat \d+% of the risk/, 'stop too tight for the fees').replace(/confluence \d+\/\d+/, 'not enough checks passed');
function openPosition(a, s, m, entry, fillT) {
  const z = sizeFor(a, s, m, entry);
  if (z.skip && z.silent) return { skip: z.skip };
  if (z.skip) { const k = skipKey(z.skip); const kk = (a.id !== 'research' && famOf(s.setup) === 'research') ? 'RESEARCH CALL: ' + k : k; a.skips[kk] = (a.skips[kk] || 0) + 1; return { skip: z.skip }; }
  const rule = a.id === 'flat' || a.id === 'aggressive' ? 'std' : exitFor(s);
  const tr = newTracker(s, rule, entry, fillT);
  const p = { id: uid(), acct: a.id, sig: s.id, coin: s.coin, venue: m.venue || 'pump', kind: s.kind, tf: s.tf, style: s.style, setup: s.setup, grade: s.grade, dir: s.dir, score: a.id === 'challenger' ? s.scoreC : s.score,
    tier: z.tier ? z.tier.name + (z.tier.explore ? ' (explore)' : '') : null, entry, stop: s.stop, riskUsd: z.riskUsd, notional: z.notional, coins: z.notional / entry, lev: z.lev, margin: z.margin, liq: z.liq,
    openT: Math.min(fillT, now()), tr, left: 1, realised: 0, fundingUsd: 0, reason: s.reason, exitRule: rule };
  // opening conditions are frozen here and never rewritten, so any trade can be re-checked later
  p.plan = { equity: +equityOf(a).toFixed(2), riskUsd: +(p.coins * Math.abs(entry - s.stop)).toFixed(4), riskPct: +(p.coins * Math.abs(entry - s.stop) / equityOf(a) * 100).toFixed(3), stop: s.stop, tp1: s.tp1, tp2: s.tp2, lev: z.lev, margin: z.margin, sigPx: s.sigPx, lateMin: s.lateMin, slipUsd: +(p.coins * Math.abs(entry - (entry / (1 + s.dir * (cfg.slippagePct[s.kind] || 0.03) / 100)))).toFixed(4) };
  a.positions.push(p);
  return { pos: p.id, risk: +z.riskUsd.toFixed(2), lev: z.lev, rule };
}
function settle(a, p, t) { // book whatever the tracker filled since last time
  const f = fees(p.coin), tr = p.tr;
  while ((p.booked || 0) < tr.fills.length) {
    const x = tr.fills[p.booked || 0]; p.booked = (p.booked || 0) + 1;
    const coins = x.frac * p.coins, pnl = coins * p.dir * (x.px - p.entry) - coins * x.px * (x.maker ? f.maker : f.taker);
    p.realised += pnl; p.left = tr.left; p.exitFees = (p.exitFees || 0) + coins * x.px * (x.maker ? f.maker : f.taker);
  }
  if (tr.done || p.liquidated) closePosition(a, p, t);
}
function closePosition(a, p, t) {
  const f = fees(p.coin), entryFee = p.notional * f.taker;
  let pnl = p.liquidated ? -p.margin * p.left + p.realised - entryFee : p.realised - entryFee + p.fundingUsd;
  a.positions = a.positions.filter(x => x !== p);
  a.cash += pnl; a.n++; if (pnl > 0) { a.w++; a.lossStreak = 0; } else { a.lossStreak++; if (a.id === 'brain' || a.id === 'challenger') if (a.lossStreak >= cfg.brain.cooldownLosses) a.cooldownUntil = t + cfg.brain.cooldownMin * MIN; }
  const r = pnl / p.riskUsd; a.sumR += r; a.pnl += pnl; a.fees += entryFee + (p.exitFees || 0);
  const c = { id: p.id, acct: a.id, sig: p.sig, coin: p.coin, venue: p.venue || 'pump', kind: p.kind, tf: p.tf, style: p.style, setup: p.setup, grade: p.grade, dir: p.dir, score: p.score, tier: p.tier, entry: p.entry, stop: p.stop,
    exit: p.tr.fills.length ? p.tr.fills[p.tr.fills.length - 1].px : null, reason: p.liquidated ? 'LIQUIDATED' : p.tr.reason, exitRule: p.exitRule, lev: p.lev, riskUsd: p.riskUsd, notional: p.notional,
    pnl, r, fees: entryFee + (p.exitFees || 0), funding: p.fundingUsd, openT: p.openT, closeT: t, mfe: p.tr.maxFav, mae: p.tr.minFav, why: p.reason, balance: a.cash, margin: p.margin, coins: p.coins, liq: p.liq, plan: p.plan || null,
    gross: pnl + entryFee + (p.exitFees || 0) - (p.liquidated ? 0 : p.fundingUsd || 0), acctRetPct: p.plan && p.plan.equity ? +(pnl / p.plan.equity * 100).toFixed(3) : null };
  a.closed.unshift(c); if (a.closed.length > 300) a.closed.pop();
  addDaily(a, c);
  fs.appendFileSync(path.join(DIR, `trades-${a.id}.jsonl`), JSON.stringify(c) + '\n');
  saveReplay(c);
  events.push({ type: 'close', acct: a.id, c });
}
function saveReplay(c) {
  try {
    const m = M.get(c.coin); if (!m) return; const bars = m.bars[c.tf] || [], ms = IV_MS[c.tf];
    const from = c.openT - 40 * ms, to = c.closeT + 5 * ms;
    const sl = bars.filter(b => b.timestamp >= from && b.timestamp <= to).slice(-160);
    fs.writeFileSync(path.join(REPLAY_DIR, c.id + '.json'), JSON.stringify({ trade: c, bars: sl.map(b => [b.timestamp, b.open, b.high, b.low, b.close, b.volume]) }));
  } catch (e) { }
}
function istWeek(t) { const d = new Date(t + 330 * MIN), dow = (d.getUTCDay() + 6) % 7; return new Date(Date.UTC(d.getUTCFullYear(), d.getUTCMonth(), d.getUTCDate() - dow)).toISOString().slice(0, 10); }
function markAccounts() {
  const t = now(), day = istDay(t);
  for (const a of Object.values(ST.accounts)) {
    const eq = equityOf(a);
    if (a.day !== day) { a.day = day; a.dayEq = eq; }
    const wk = istWeek(t); if (a.week !== wk) { a.week = wk; a.weekEq = eq; }
    a.peak = Math.max(a.peak, eq); a.maxDD = Math.max(a.maxDD, (a.peak - eq) / a.peak);
    const last = a.curve[a.curve.length - 1];
    if (last && t < last[0]) a.curve = [[t, +eq.toFixed(2)]];
    else if (!last || t - last[0] >= 30 * MIN) { a.curve.push([t, +eq.toFixed(2)]); if (a.curve.length > 3000) a.curve.splice(0, a.curve.length - 3000); }
  }
}

// ---------- the pipeline ----------
const LIVE = new Map(); // coin -> { trackers: [...], positions via accounts }
function htfAtFor(m, iv, tf) {
  const a = m.bars[iv] || [], S = a.length >= 60 ? Engine.series(a) : null, hm = IV_MS[iv], ms = IV_MS[tf];
  return (ts) => { if (!S) return 'UNKNOWN'; const cutoff = ts + ms; let lo = 0, hi = a.length - 1, idx = -1;
    while (lo <= hi) { const mid = (lo + hi) >> 1; if (a[mid].timestamp + hm <= cutoff) { idx = mid; lo = mid + 1; } else hi = mid - 1; }
    return idx < 0 ? 'UNKNOWN' : Engine.trendAt(a, S, idx); };
}
const counters = { signals: 0, filled: 0, voided: 0, since: now() };
function makeSignal(m, tf, raw, bars, S, ci, ctx) {
  const ms = IV_MS[tf], g = raw.checks ? raw : gradeLite(bars, S, ci, raw, ctx);
  const s = { id: uid(), coin: m.coin, venue: m.venue || 'pump', kind: m.kind, tf, style: STYLE[tf], setup: g.name, grade: g.grade, dir: g.dir, counter: !!g.counter, ref: bars[ci].close, stop: g.stop,
    tp1: bars[ci].close + g.dir * 1.5 * Math.abs(bars[ci].close - g.stop), tp2: bars[ci].close + g.dir * 3 * Math.abs(bars[ci].close - g.stop),
    checks: g.checks.map(c => (c.ok === true ? '✓ ' : c.ok === false ? '✗ ' : '• ') + c.t), htf: g.htf, htf2: htfAtFor(m, HTF2[tf], tf)(bars[ci].timestamp), ltf: g.ltf,
    riskAtr: Math.abs(bars[ci].close - g.stop) / S.atr[ci], reg: regimeAt(bars, S, ci, bars[ci].timestamp + ms), t: bars[ci].timestamp + ms, status: 'pending', maxLev: m.maxLev };
  s.checksRaw = g.checks; s.fam = famOf(s.setup);
  s.x = features({ ...s, checks: g.checks }, m);
  s.score = scoreWith(learn.weights.champ, s.x);
  s.scoreC = learn.weights.chal ? scoreWith(learn.weights.chal, s.x) : null;
  const cs = comboStatus(COMBO.get(comboKey(s)));
  const pf = comboProof(COMBO.get(comboKey(s))); s.combo = { status: cs.status, n: cs.n, mean: +(cs.mean || 0).toFixed(3), win: cs.win, days: pf.days, ok: pf.ok, miss: pf.miss };
  s.exitRule = exitFor(s); s.tier = tierOf(s.score).name;
  s.why = topReasons(learn.weights.champ, s.x);
  s.reason = `Score ${s.score}: ${s.grade}-grade ${s.setup} on ${TF_LABEL[tf]} (${s.style}). ${s.why.join(', ')}. Setup record: ${cs.n} trades, ${pr(cs.mean || 0)} avg (${cs.status}). Exit: ${RULE_LABEL[s.exitRule]}.`;
  delete s.checksRaw;
  counters.signals++;
  return s;
}
function tryFill(s, m) {
  const arr = m.bars['1m'] || []; let b = null;
  for (let k = arr.length - 1; k >= 0 && arr[k].timestamp >= s.t; k--) b = arr[k];
  if (!b) { if (now() - s.t > 5 * MIN) { s.status = 'void'; s.voidWhy = 'no trades after signal'; counters.voided++; } return false; }
  // The server looks every few minutes, so the first price after the signal is already gone when it (or you) can act. Fill at the newest price instead.
  const seen = arr[arr.length - 1], slip = (cfg.slippagePct[s.kind] || 0.03) / 100, entry = seen.close * (1 + s.dir * slip), fillT = seen.timestamp + MIN;
  s.sigPx = b.open; s.lateMin = Math.max(0, Math.round((Math.min(now(), fillT) - s.t) / MIN));
  if (s.dir * (entry - s.stop) <= 0 || Math.abs(entry - s.stop) / entry < 0.0003) { s.status = 'void'; s.voidWhy = 'price already past stop'; counters.voided++; return false; }
  s.status = 'filled'; s.entry = entry; s.fillT = fillT; s.R = Math.abs(entry - s.stop); counters.filled++;
  s.tp1 = entry + s.dir * 1.5 * s.R; s.tp2 = entry + s.dir * 3 * s.R;
  const res = { sig: s.id, trackers: RULES.map(rule => newTracker(s, rule, entry, fillT)), meta: s };
  ST.trackers.push(res);
  s.taken = {};
  for (const a of Object.values(ST.accounts)) s.taken[a.id] = openPosition(a, s, m, entry, fillT);
  events.push({ type: 'signal', s });
  return true;
}
function onTrackersDone(res) {
  const s = res.meta, out = {};
  for (const tr of res.trackers) out[tr.rule] = +trR(tr).toFixed(3);
  const std = res.trackers[0];
  const r = { id: s.id, t: s.t, coin: s.coin, venue: s.venue || 'pump', kind: s.kind, tf: s.tf, style: s.style, setup: s.setup, grade: s.grade, dir: s.dir, htf: s.htf, reg: s.reg, x: s.x, score: s.score,
    res: out, mfe: +std.maxFav.toFixed(2), mae: +std.minFav.toFixed(2), closeT: Math.max(...res.trackers.map(x => x.exitT || 0)) };
  if (s.sigPx) { r.late = s.lateMin; r.lateR = +((s.entry - s.sigPx) * s.dir / s.R).toFixed(3); }
  r.feeR = +(2 * fees(s.coin).taker * s.entry / s.R).toFixed(3);
  const av = (ST.aiv && ST.aiv[s.id]) || (SIGS.find(x => x.id === s.id) || {}).ai; if (av && av.v) r.ai = { v: av.v, c: av.c }; if (ST.aiv) delete ST.aiv[s.id];
  const fs0 = feeStats[s.style] || (feeStats[s.style] = { n: 0, sum: 0 }); fs0.n++; fs0.sum += r.feeR;
  const line = JSON.stringify(r) + '\n', day = new Date(r.t).toISOString().slice(0, 10);
  fs.appendFileSync(path.join(REC_DIR, `rec-${day}.jsonl`), line);                       // every record (edge stats)
  if (s.fam !== 'baseline' && Math.random() < (SAMPLE[s.tf] ?? 1)) fs.appendFileSync(path.join(REC_DIR, `learn-${day}.jsonl`), line); // sampled set for weekly learning
  addRecordStats(r); researchCount++;
  const sig = SIGS.find(x => x.id === s.id); if (sig) sig.result = out;
}
let researchCount = 0;
// A trade can miss candles (its coin was dropped from the list, the server was down, or it came back with recovered history).
// Replay exactly what it missed — minute by minute for stops and targets, candle by candle for the indicator exits — before anything else runs.
const BACK_WAIT = new Set();
async function catchUpTrades(deadline) {
  BACK_WAIT.clear(); const by = new Map(), add = (coin, tr, x) => { if (tr.done) return; if (!by.has(coin)) by.set(coin, []); by.get(coin).push({ tr, ...x }); };
  for (const res of ST.trackers) for (const tr of res.trackers) add(res.meta.coin, tr, { tf: res.meta.tf });
  for (const a of Object.values(ST.accounts)) for (const p of a.positions) add(p.coin, p.tr, { tf: p.tf, p });
  let coins = 0, n = 0;
  for (const [coin, list] of by) {
    const m = M.get(coin); if (!m || !m.ready) { BACK_WAIT.add(coin); continue; }
    const own = m.bars['1m'] || [], first = own.length ? own[0].timestamp : now(), late = list.filter(x => x.tr.checkedTo < first); if (!late.length) continue;
    if (Date.now() > deadline) { BACK_WAIT.add(coin); continue; }
    try {
      const from = Math.min(...late.map(x => x.tr.checkedTo)), nowT = now(), m1 = (await fetchBars(coin, '1m', Math.min(4990, Math.ceil((nowT - from) / MIN) + 3))).filter(b => b.timestamp + MIN <= nowT);
      const T = {};
      for (const tf of new Set(late.map(x => x.tf))) {
        let bars = barsOf(m, tf); const need = from - 70 * IV_MS[tf];
        if (!bars.length || bars[0].timestamp > need) bars = await fetchBars(coin, tf, Math.min(4990, Math.ceil((nowT - need) / IV_MS[tf]) + 2));
        T[tf] = { bars, S: bars.length >= 60 ? Engine.series(bars) : null, ctx: { htfAt: htfAtFor(m, HTF[tf], tf), htfLabel: TF_LABEL[HTF[tf]], funding: m.funding } };
      }
      for (const x of late) {
        const { tr, tf, p } = x, { bars, S, ctx } = T[tf], ms = IV_MS[tf]; let k = bars.findIndex(b => b.timestamp + ms > tr.checkedTo); if (k < 0) k = bars.length;
        for (const b of m1) {
          const end = b.timestamp + MIN; if (b.timestamp < tr.checkedTo) continue;
          if (p) { const L = p.dir === 1, liqHit = L ? b.low <= p.liq && p.liq > tr.stop : b.high >= p.liq && p.liq < tr.stop; if (liqHit) { tr.checkedTo = end; p.liquidated = true; trFill(tr, tr.left, p.liq, false, 'LIQUIDATED', end); break; } }
          tr.checkedTo = end; tr1m(tr, b); if (tr.done) break;
          while (S && k < bars.length && bars[k].timestamp + ms <= end) { if (bars[k].timestamp + ms === end && k >= 55) trTf(tr, bars, S, k, ctx); k++; if (tr.done) break; }
          if (tr.done) break;
        }
        n++;
      }
      coins++;
    } catch (e) { BACK_WAIT.add(coin); log('Catch-up failed for', coin, e.message); }
  }
  if (n) log(`Caught up ${n} trades on ${coins} markets that had missed prices`);
  if (BACK_WAIT.size) log(`Waiting for prices: ${[...BACK_WAIT].slice(0, 12).join(', ')}`);
  for (const a of Object.values(ST.accounts)) for (const p of [...a.positions].filter(p => p.tr.done)) settle(a, p, p.tr.exitT || now());
  for (const res of ST.trackers.filter(r => r.trackers.every(t => t.done))) { ST.trackers = ST.trackers.filter(x => x !== res); onTrackersDone(res); }
  // a market that no longer exists anywhere: close at the entry price after 3 days instead of leaving it open for ever
  if (venueStatus.pump === 'ok') { const gone = (c, t) => !M.has(c) && now() - t > 3 * DAY;
    for (const a of Object.values(ST.accounts)) for (const p of a.positions.filter(p => gone(p.coin, p.openT))) { trFill(p.tr, p.tr.left, p.entry, false, 'Market delisted', now()); settle(a, p, now()); }
    ST.trackers = ST.trackers.filter(r => !gone(r.meta.coin, r.meta.fillT)); }
  for (const a of Object.values(ST.accounts)) a.closed.sort((x, y) => y.closeT - x.closeT);
}
const holdMax = (tf) => 30 * IV_MS[tf] + 2 * DAY;   // 5m: about 2 days · 1h: 3 days · 4h: 7 days · 1d: 32 days. After that the idea behind the trade is old.
function processCoin(m) {
  const arr = m.bars['1m'] || [], nowT = now(), wait = BACK_WAIT.has(m.coin);
  // 1) price exits on closed 1m candles: research trackers + every account's positions
  const resList = wait ? [] : ST.trackers.filter(r => r.meta.coin === m.coin);
  for (const res of resList) {
    for (const tr of res.trackers) { if (tr.done) continue; for (const b of arr) { if (b.timestamp < tr.checkedTo || b.timestamp + MIN > nowT) continue; tr.checkedTo = b.timestamp + MIN; tr1m(tr, b); if (tr.done) break; } }
    if (res.trackers.every(t => t.done)) { ST.trackers = ST.trackers.filter(x => x !== res); onTrackersDone(res); }
    else if (nowT - res.meta.fillT > holdMax(res.meta.tf)) { for (const tr of res.trackers) if (!tr.done) trFill(tr, tr.left, m.cur1m ? m.cur1m.close : tr.entry, false, 'Expired', nowT); ST.trackers = ST.trackers.filter(x => x !== res); onTrackersDone(res); }
  }
  if (!wait) for (const a of Object.values(ST.accounts)) for (const p of a.positions.filter(p => p.coin === m.coin)) {
    const tr = p.tr;
    for (const b of arr) {
      if (b.timestamp < tr.checkedTo || b.timestamp + MIN > nowT) continue;
      const liqHit = p.dir === 1 ? b.low <= p.liq && p.liq > tr.stop : b.high >= p.liq && p.liq < tr.stop;
      if (liqHit) { tr.checkedTo = b.timestamp + MIN; p.liquidated = true; trFill(tr, tr.left, p.liq, false, 'LIQUIDATED', b.timestamp + MIN); break; }
      tr.checkedTo = b.timestamp + MIN; tr1m(tr, b); if (tr.done) break;
      if (a.id === 'scalper' && b.timestamp + MIN - p.openT >= cfg.scalper.holdMin * MIN) { trFill(tr, tr.left, b.close, false, '30 min limit', b.timestamp + MIN); break; }
    }
    if (!tr.done && nowT - p.openT > holdMax(p.tf) && m.cur1m && !marketClosed(p.kind, p.coin, nowT)) trFill(tr, tr.left, m.cur1m.close, false, 'Time limit', nowT);
    settle(a, p, tr.exitT || nowT);
  }
  // 2) timeframe closes: indicator exits + new signals
  for (const tf of cfg.timeframes) {
    const ms = IV_MS[tf], bars = barsOf(m, tf), n = bars.length;
    if (n < 60) continue;
    const ci = bars[n - 1].timestamp + ms <= nowT ? n - 1 : n - 2, ts = bars[ci].timestamp;
    if (nowT - (ts + ms) > ms + 2 * MIN) continue;
    if (m.evalT[tf] && m.evalT[tf] >= ts) continue;
    const first = !m.evalT[tf]; m.evalT[tf] = ts; if (first) continue;
    const S = Engine.series(bars);
    const ctx = { htfAt: htfAtFor(m, HTF[tf], tf), htfLabel: TF_LABEL[HTF[tf]], funding: m.funding };
    for (const res of resList) if (res.meta.tf === tf) for (const tr of res.trackers) trTf(tr, bars, S, ci, ctx);
    if (!wait) for (const a of Object.values(ST.accounts)) for (const p of a.positions.filter(p => p.coin === m.coin && p.tf === tf)) { trTf(p.tr, bars, S, ci, ctx); settle(a, p, ts + ms); }
    const cands = []; if (m.held) continue;
    const core = Engine.detectSetup(bars, S, ci, ctx); if (core) cands.push(core);
    for (const raw of extraSetups(m, tf, bars, S, ci)) cands.push(raw);
    for (const c of cands) {
      const s = makeSignal(m, tf, c, bars, S, ci, ctx);
      SIGS.push(s); if (SIGS.length > 600) SIGS.splice(0, SIGS.length - 600);
      tryFill(s, m);
    }
  }
  // 3) late fills
  for (const s of SIGS) if (s.status === 'pending' && s.coin === m.coin) tryFill(s, m);
}
let lastFundingHour = Math.floor(now() / HOUR);
function applyFunding() {
  const h = Math.floor(now() / HOUR); if (h === lastFundingHour) return; lastFundingHour = h;
  for (const res of ST.trackers) { const m = M.get(res.meta.coin); if (!m || m.funding == null) continue; for (const tr of res.trackers) if (!tr.done) tr.fundR += -tr.dir * m.funding * tr.entry * tr.left / tr.R; }
  for (const a of Object.values(ST.accounts)) for (const p of a.positions) { const m = M.get(p.coin); if (m && m.funding != null) p.fundingUsd += -p.dir * p.notional * p.left * m.funding; }
}
function scanAll() {
  for (const m of M.values()) { if (!m.ready) continue; try { processCoin(m); } catch (e) { log('scan error', m.coin, e.stack); } }
  applyFunding(); markAccounts();
}


// =================== LEARNING (weekly) ===================
function recFiles(prefix, days) {
  const from = new Date(now() - days * DAY).toISOString().slice(0, 10);
  return fs.readdirSync(REC_DIR).filter(f => f.startsWith(prefix + '-') && f.slice(prefix.length + 1, prefix.length + 11) >= from).sort();
}
async function eachRecord(prefix, days, fn) {
  const from = now() - days * DAY;
  for (const f of recFiles(prefix, days)) {
    const rl = readline.createInterface({ input: fs.createReadStream(path.join(REC_DIR, f)), crlfDelay: Infinity });
    for await (const line of rl) { if (!line) continue; try { const r = JSON.parse(line); if (r.t >= from) fn(r); } catch (e) { } }
  }
}
async function readRecords(days) { const out = []; await eachRecord('learn', days, r => out.push(r)); return out.sort((a, b) => a.t - b.t); }
async function rebuildStats() {
  COMBO.clear(); REG.clear(); SEEN.clear(); for (const k in AISTAT) delete AISTAT[k]; let n = 0;
  await eachRecord('rec', 60, r => { n++; addRecordStats(r); if (r.feeR != null) { const f = feeStats[r.style] || (feeStats[r.style] = { n: 0, sum: 0 }); f.n++; f.sum += r.feeR; } });
  researchCount = n; log(`Edge stats rebuilt from ${n} research records`);
  // housekeeping: drop record files older than 90 days and replays older than 60
  const cut = new Date(now() - 90 * DAY).toISOString().slice(0, 10);
  for (const f of fs.readdirSync(REC_DIR)) if (f.replace(/^\w+-/, '').slice(0, 10) < cut) fs.unlinkSync(path.join(REC_DIR, f));
  for (const f of fs.readdirSync(REPLAY_DIR)) { try { if (fs.statSync(path.join(REPLAY_DIR, f)).mtimeMs < Date.now() - 60 * DAY) fs.unlinkSync(path.join(REPLAY_DIR, f)); } catch (e) { } }
}
function note(method, text) { learn.changes.unshift({ t: now(), method, text }); if (learn.changes.length > 300) learn.changes.pop(); log(`[learn] ${method}: ${text}`); }

// --- method 1: logistic regression of "did it win" on the checklist features ---
function fitLogistic(recs, init, epochs = 250, lr = 0.15, l2 = 0.02) {
  const W = { ...init }; const k = FEATS.length; const n = recs.length; for (const f of FEATS) if (W[f] == null) W[f] = PRIOR[f] || 0; if (!n) return W;
  for (let e = 0; e < epochs; e++) {
    const g = new Array(k).fill(0); let gb = 0;
    for (const r of recs) { let z = W.b; for (let i = 0; i < k; i++) z += W[FEATS[i]] * (r.x[i] || 0); const err = sigm(z) - (r.res.std > 0 ? 1 : 0); gb += err; for (let i = 0; i < k; i++) g[i] += err * (r.x[i] || 0); }
    W.b -= lr * gb / n; for (let i = 0; i < k; i++) { const f = FEATS[i]; W[f] -= lr * (g[i] / n + l2 * (W[f] - (PRIOR[f] || 0) * 0.5)); }
  }
  for (const f of FEATS) W[f] = +W[f].toFixed(4); W.b = +W.b.toFixed(4);
  return W;
}
function logloss(W, recs) { let s = 0; for (const r of recs) { const p = clamp(scoreWith(W, r.x) / 100, 0.01, 0.99); s += r.res.std > 0 ? -Math.log(p) : -Math.log(1 - p); } return s / Math.max(1, recs.length); }
function topAvgR(W, recs) { const sc = recs.map(r => ({ s: scoreWith(W, r.x), r: r.res.std })).sort((a, b) => b.s - a.s); return mean(sc.slice(0, Math.max(1, Math.floor(sc.length * 0.3))).map(o => o.r)); }

// --- method 5: mistake memory — conditions where trades keep losing ---
const ATTRS = ['setup', 'style', 'kind', 'dir', 'trend', 'vol', 'session', 'weekend', 'htf', 'grade'];
function groupStats(recs, attrs) {
  const g = new Map();
  for (const r of recs) { const s = { ...r, reg: r.reg }; const key = attrs.map(a => attrOf(s, a)).join('§'); const x = g.get(key) || { n: 0, sum: 0 }; x.n++; x.sum += r.res.std; g.set(key, x); }
  return g;
}
function mineAvoidRules(train, test) {
  const overall = mean(train.map(r => r.res.std)), cands = [];
  const sets = [];
  for (let i = 0; i < ATTRS.length; i++) for (let j = i + 1; j < ATTRS.length; j++) { sets.push([ATTRS[i], ATTRS[j]]); for (let k = j + 1; k < ATTRS.length; k++) sets.push([ATTRS[i], ATTRS[j], ATTRS[k]]); }
  for (const attrs of sets) {
    const gTr = groupStats(train, attrs), gTe = groupStats(test, attrs);
    for (const [key, x] of gTr) {
      const m = x.sum / x.n; if (x.n < 20 || m > -0.25 || m > overall - 0.2) continue;
      const te = gTe.get(key); if (!te || te.n < 5 || te.sum / te.n >= 0) continue;   // must ALSO lose on trades it didn't learn from
      const vals = key.split('§'), when = {}; attrs.forEach((a, i) => when[a] = vals[i]);
      cands.push({ when, n: x.n, mean: m, testN: te.n, testMean: te.sum / te.n, strength: (overall - m) * Math.sqrt(x.n) });
    }
  }
  cands.sort((a, b) => b.strength - a.strength);
  const out = [];
  for (const c of cands) {
    if (out.some(o => Object.entries(o.when).every(([k, v]) => c.when[k] === v))) continue; // already covered by a broader rule
    out.push(c); if (out.length >= 12) break;
  }
  return out.map(c => ({ id: uid(), when: c.when, enabled: true, created: now(), n: c.n, mean: +c.mean.toFixed(2), testN: c.testN, testMean: +c.testMean.toFixed(2), text: ruleText(c.when) }));
}
function ruleText(w) {
  const parts = [];
  if (w.dir) parts.push(w.dir === 'long' ? 'longs' : 'shorts');
  if (w.setup) parts.push(w.setup); if (w.grade) parts.push(`grade ${w.grade}`); if (w.style) parts.push(`${w.style.toLowerCase()} trades`);
  if (w.kind) parts.push(w.kind === 'crypto' ? 'on crypto' : 'on stocks/commodities');
  if (w.htf) parts.push(w.htf); if (w.trend) parts.push(w.trend === 'trend' ? 'in trending markets' : 'in choppy markets');
  if (w.vol) parts.push(w.vol === 'hivol' ? 'in high volatility' : 'in low volatility'); if (w.session) parts.push(`during ${w.session} session`);
  if (w.weekend) parts.push(`on ${w.weekend}s`);
  return 'Skip ' + parts.join(', ');
}

async function learnNow(reason = 'weekly') {
  const recs = await readRecords(90);
  if (recs.length < 300) { if (!learn.lastWait || now() - learn.lastWait > 6 * HOUR) { learn.lastWait = now(); note('Learning', `Only ${recs.length} finished research trades so far — need 300 before changing anything.`); saveLearn(); } return false; }
  learn.lastRun = now(); learn.learnedOnce = true;
  const cut = Math.floor(recs.length * 0.7), train = recs.slice(0, cut), test = recs.slice(cut);
  // ---- method 1: re-weight the checklist (walk-forward tested) + champion/challenger ----
  const A = ST.accounts;
  if (learn.weights.chal && A.challenger) {
    const c = A.challenger, b = A.brain, born = learn.chalBirth || {};
    const cRet = (equityOf(c) - c.start) / c.start, bRet = born.brainEq ? (equityOf(b) - born.brainEq) / born.brainEq : 0;
    if (c.n >= 100) {
      if (cRet > bRet) { learn.weights.champ = learn.weights.chal; note('1 · Checklist weights', `Challenger beat Brain over ${c.n} trades (${(cRet * 100).toFixed(1)}% vs ${(bRet * 100).toFixed(1)}%). Its weights now run the Brain.`); }
      else note('1 · Checklist weights', `Challenger lost to Brain over ${c.n} trades (${(cRet * 100).toFixed(1)}% vs ${(bRet * 100).toFixed(1)}%). Discarded.`);
      learn.weights.chal = null; learn.chalBirth = null;
    }
  }
  if (!learn.weights.chal) {
    const champ = learn.weights.champ, cand = fitLogistic(train, champ);
    const llC = logloss(champ, test), llN = logloss(cand, test), trC = topAvgR(champ, test), trN = topAvgR(cand, test);
    if (llN < llC * 0.99 && trN >= trC) {
      const full = fitLogistic(recs, cand, 120);
      learn.weights.chal = full; learn.chalBirth = { t: now(), brainEq: equityOf(A.brain) };
      const diffs = FEATS.map(f => ({ f, d: full[f] - (champ[f] || 0) })).sort((a, b) => Math.abs(b.d) - Math.abs(a.d)).slice(0, 4)
        .map(o => `${FEAT_LABEL[o.f]} ${o.d > 0 ? 'matters more' : 'matters less'}`);
      note('1 · Checklist weights', `New weights predicted unseen trades better (top-30% picks ${pr(trN)} vs ${pr(trC)}). Testing them in the Challenger account: ${diffs.join('; ')}.`);
    } else note('1 · Checklist weights', `Re-fit didn't beat current weights on the newest ${test.length} trades — keeping them.`);
  }
  ensureAccounts();
  // ---- method 2: setup allocation (live from COMBO) — report changes ----
  const snap = learn.comboSnap || {}, nextSnap = {};
  for (const c of COMBO.values()) { const s = comboStatus(c).status; nextSnap[c.key] = s; if (snap[c.key] && snap[c.key] !== s) note('2 · Setup allocation', `${c.setup} ${TF_LABEL[c.tf]} ${c.kind}: ${snap[c.key]} → ${s} (${pr(c.sum / c.n)} avg over ${c.n}).`); }
  learn.comboSnap = nextSnap;
  // ---- method 3: best exit per setup (chosen on older trades, confirmed on newer) ----
  for (const c of COMBO.values()) {
    const std = c.v.std; if (!std || std.recent.length < 50) continue;
    const L = std.recent.length, split = Math.floor(L * 0.6);
    let best = 'std', bestOld = mean(std.recent.slice(0, split));
    for (const rule of RULES) { const v = c.v[rule]; if (!v || v.recent.length !== L) continue; const o = mean(v.recent.slice(0, split)); if (o > bestOld + 0.1) { best = rule; bestOld = o; } }
    const prev = learn.exitChoice[c.key] && learn.exitChoice[c.key].rule;
    if (best !== 'std' && mean(c.v[best].recent.slice(split)) > mean(std.recent.slice(split))) {
      learn.exitChoice[c.key] = { rule: best, avg: +mean(c.v[best].recent).toFixed(3), stdAvg: +mean(std.recent).toFixed(3), n: L };
      if (prev !== best) note('3 · Exits', `${c.setup} ${TF_LABEL[c.tf]} ${c.kind}: switch exit to "${RULE_LABEL[best]}" (${pr(mean(c.v[best].recent))} vs ${pr(mean(std.recent))}).`);
    } else if (prev) { delete learn.exitChoice[c.key]; note('3 · Exits', `${c.setup} ${TF_LABEL[c.tf]} ${c.kind}: learned exit stopped confirming — back to default.`); }
  }
  // ---- method 4: market mood (applied live) — summarise what is being avoided ----
  const bad = [...REG.entries()].filter(([, g]) => g.n >= 20 && g.sum / g.n < -0.1).length;
  note('4 · Market mood', `${bad} setup × mood combinations are currently skipped by Brain (lose in that trend/volatility/session).`);
  // ---- method 5: mistake memory ----
  const mined = mineAvoidRules(train, test);
  const userOff = learn.rules.filter(r => !r.enabled);
  const fresh = mined.filter(r => !userOff.some(u => u.text === r.text));
  const old = learn.rules.filter(r => r.enabled);
  for (const r of fresh) if (!old.some(o => o.text === r.text)) note('5 · Mistake memory', `New rule: ${r.text} (${r.n} trades, ${pr(r.mean)}; confirmed on ${r.testN} newer, ${pr(r.testMean)}).`);
  for (const o of old) if (!fresh.some(r => r.text === o.text)) note('5 · Mistake memory', `Retired rule (no longer confirmed): ${o.text}.`);
  learn.rules = [...fresh, ...userOff];
  saveLearn(); saveState();
  if (cfg.openrouterKey) await aiReview().catch(e => log('AI review failed', e.message));   // wait for it: in one-shot mode the process exits right after
}

// --- weekly AI coach via OpenRouter ---
async function aiReview() {
  const A = ST.accounts, acc = Object.values(A).map(a => ({ name: a.name, balance: +equityOf(a).toFixed(2), start: a.start, trades: a.n, winRate: a.n ? +(a.w / a.n).toFixed(2) : null, avgR: a.n ? +(a.sumR / a.n).toFixed(2) : null, maxDD: +(a.maxDD * 100).toFixed(1) }));
  const combos = [...COMBO.values()].filter(c => c.n >= 20).map(c => ({ setup: c.setup, tf: c.tf, kind: c.kind, n: c.n, avgR: +(c.sum / c.n).toFixed(2), status: comboStatus(c).status })).sort((a, b) => b.avgR - a.avgR);
  const wk = (A.brain.closed || []).filter(c => c.closeT > now() - 7 * DAY);
  const sample = [...wk].sort((a, b) => b.r - a.r); const pick = [...sample.slice(0, 8), ...sample.slice(-8)].map(c => ({ riskedUsd: +c.riskUsd.toFixed(2), pnlUsd: +c.pnl.toFixed(2), leverage: c.lev, entry: c.entry, stop: c.stop, exitPrice: c.exit, pctOfRisk: Math.round(c.r * 100), coin: c.coin, tf: c.tf, setup: c.setup, grade: c.grade, dir: c.dir === 1 ? 'long' : 'short', score: c.score, exit: c.reason, why: c.why }));
  const prompt = `You are a blunt, experienced trading coach reviewing one week of a paper-trading bot on Hyperliquid perps (traded via Pump.fun, ~0.095% fee per side). Starting balances were $${cfg.startBalance}.
Write a short weekly note for the owner, a non-technical trader on his phone: 1) what worked, 2) what lost money and why, 3) three specific rules to follow in real trading next week, 4) one thing the bot should test. Use plain words, $ and % only. Never write "R", "1R", "R-multiple" or "expectancy"; say "% of the money risked" instead. For trades, say how much was risked in $, where the stop was and whether the size fitted the account. Do not change any setting yourself; only recommend. Max 250 words. Do not promise profits. Data (JSON):
${JSON.stringify({ accounts: acc, bestCombos: combos.slice(0, 10), worstCombos: combos.slice(-10), learningChanges: learn.changes.slice(0, 12), avoidRules: learn.rules.filter(r => r.enabled).map(r => r.text), brainTradesThisWeek: wk.length, bestAndWorst: pick })}`;
  const r = await fetch(AIP().url + '/chat/completions', { method: 'POST', headers: { authorization: `Bearer ${cfg.openrouterKey}`, 'content-type': 'application/json', 'x-title': 'Perps Shadow' },
    body: JSON.stringify({ model: AIP().model, messages: [{ role: 'user', content: prompt }], max_tokens: 700 }) });
  const j = await r.json();
  const text = j.choices && j.choices[0] && j.choices[0].message ? j.choices[0].message.content : null;
  if (!text) throw new Error(JSON.stringify(j).slice(0, 200));
  learn.reviews.unshift({ t: now(), model: j.model || cfg.openrouterModel, text }); if (learn.reviews.length > 30) learn.reviews.pop();
  saveLearn(); events.push({ type: 'review', text });
  log('AI weekly review saved');
}


// =================== EVENTS, API, TELEGRAM (backup) ===================
const EVENTS = [];
const events = { push(e) { e.t = now(); e.n = (EVENTS.length ? EVENTS[EVENTS.length - 1].n : (ST.evN || 0)) + 1; ST.evN = e.n; EVENTS.push(e); if (EVENTS.length > 800) EVENTS.splice(0, EVENTS.length - 800); } };
const lastPx = (coin) => { const m = M.get(coin); return m && m.cur1m ? m.cur1m.close : null; };
function perf(list) {
  let w = 0, gw = 0, gl = 0, sr = 0;
  for (const c of list) { if (c.pnl > 0) { w++; gw += c.pnl; } else gl += -c.pnl; sr += c.r || 0; }
  return { n: list.length, win: list.length ? +(w / list.length).toFixed(3) : null, avgR: list.length ? +(sr / list.length).toFixed(3) : null, pf: gl > 0 ? +(gw / gl).toFixed(2) : (gw > 0 ? 99 : null), pnl: +list.reduce((x, c) => x + c.pnl, 0).toFixed(2) };
}
// Daily P&L per account (IST days) — kept as a running tally so it covers every trade, not just the last 300.
const modeOf = (a, c) => (a.id !== 'research' && famOf(c.setup) === 'research') ? 'research' : 'own';
const MODE = {};   // per-mode tally, rebuilt from the full trade files at start (not saved in state, so it can't go stale)
function buildModes(a) { const t = MODE[a.id] = {}; try { const f = path.join(DIR, `trades-${a.id}.jsonl`); if (fs.existsSync(f)) for (const ln of fs.readFileSync(f, 'utf8').split('\n')) { if (!ln.trim()) continue; try { const c = JSON.parse(ln), k = modeOf(a, c), m = t[k] || (t[k] = { n: 0, w: 0, pnl: 0, r: 0, fees: 0 }); m.n++; if (c.pnl > 0) m.w++; m.pnl += c.pnl; m.r += c.r || 0; m.fees += c.fees || 0; } catch (e) { } } } catch (e) { } }
function addMode(a, c) { if (!MODE[a.id]) buildModes(a); const k = modeOf(a, c), m = MODE[a.id][k] || (MODE[a.id][k] = { n: 0, w: 0, pnl: 0, r: 0, fees: 0 }); m.n++; if (c.pnl > 0) m.w++; m.pnl += c.pnl; m.r += c.r || 0; m.fees += c.fees || 0; }   // called before the trade is appended to its file, so no double count
function modeStatsOf(a) { if (!MODE[a.id]) buildModes(a); const o = {}; for (const k of ['own', 'research']) { const m = MODE[a.id][k] || { n: 0, w: 0, pnl: 0, r: 0, fees: 0 }; o[k] = { n: m.n, win: m.n ? +(m.w / m.n).toFixed(3) : null, avgR: m.n ? +(m.r / m.n).toFixed(3) : null, pnl: +m.pnl.toFixed(2), fees: +m.fees.toFixed(2) }; } return o; }
function addDaily(a, c, replay) { if (!replay) addMode(a, c); const d = istDay(c.closeT), x = (a.daily = a.daily || {})[d] || (a.daily[d] = { n: 0, w: 0, pnl: 0, r: 0 }); x.gw = +((x.gw || 0) + Math.max(0, c.pnl)).toFixed(4); x.gl = +((x.gl || 0) + Math.max(0, -c.pnl)).toFixed(4); x.n++; if (c.pnl > 0) x.w++; x.pnl = +(x.pnl + c.pnl).toFixed(4); x.r = +(x.r + (c.r || 0)).toFixed(4); }
function ensureDaily(a) {
  if (a.dailyBuilt && a.dailyV === 2) return; a.daily = {}; a.dailyV = 2;
  try { const f = path.join(DIR, `trades-${a.id}.jsonl`); if (fs.existsSync(f)) for (const ln of fs.readFileSync(f, 'utf8').split('\n')) { if (!ln.trim()) continue; try { addDaily(a, JSON.parse(ln), true); } catch (e) {} } } catch (e) {}
  a.dailyBuilt = true;
}
function periodPnl(a) {
  ensureDaily(a);
  const t = new Date(now() + 330 * MIN), day = t.toISOString().slice(0, 10), dow = (t.getUTCDay() + 6) % 7;
  const wk = new Date(Date.UTC(t.getUTCFullYear(), t.getUTCMonth(), t.getUTCDate() - dow)).toISOString().slice(0, 10), mo = day.slice(0, 7);
  const sum = (f) => { const o = { n: 0, w: 0, pnl: 0, r: 0, gw: 0, gl: 0 }; for (const [d, x] of Object.entries(a.daily)) if (f(d)) { o.n += x.n; o.w += x.w; o.pnl += x.pnl; o.r += x.r; o.gw += x.gw || 0; o.gl += x.gl || 0; } o.pnl = +o.pnl.toFixed(2); o.r = +o.r.toFixed(2); return o; };
  const days = Object.keys(a.daily).sort().slice(-60);
  return { today: sum(d => d === day), week: sum(d => d >= wk), month: sum(d => d.startsWith(mo)), all: sum(() => true), daily: days.map(d => ({ d, ...a.daily[d], pnl: +a.daily[d].pnl.toFixed(2) })) };
}
function acctSummary(a, curvePts = 120) {
  const eq = equityOf(a), today = a.closed.filter(c => istDay(c.closeT) === istDay(now()));
  const step = Math.max(1, Math.ceil(a.curve.length / curvePts));
  return { researchMode: rmode(a.id), researchOn: rmode(a.id) === 'only', modes: a.id === 'research' ? null : modeStatsOf(a), modeLog: (ST.modeLog || []).filter(x => x.acct === a.id).slice(-5), id: a.id, name: a.name, desc: a.desc, start: a.start, equity: +eq.toFixed(2), cash: +a.cash.toFixed(2), retPct: +((eq - a.start) / a.start * 100).toFixed(2),
    trades: a.n, winRate: a.n ? a.w / a.n : null, avgR: a.n ? a.sumR / a.n : null, pnl: +a.pnl.toFixed(2), fees: +a.fees.toFixed(2), maxDD: +(a.maxDD * 100).toFixed(1),
    open: a.positions.length, todayPnl: +today.reduce((s, c) => s + c.pnl, 0).toFixed(2), todayN: today.length, cooldownUntil: cfg.noPauses ? 0 : a.cooldownUntil, lossStreak: a.lossStreak,
    skips: a.skips, expectancyR: a.n ? +(a.sumR / a.n).toFixed(3) : null, profitFactor: perf(a.closed).pf, pausedUntil: cfg.noPauses ? 0 : (a.pausedUntil || 0),
    byVenue: { pump: perf(a.closed.filter(c => (c.venue || 'pump') === 'pump')), binance: perf(a.closed.filter(c => c.venue === 'binance')) },
    gate: { need: '200+ trades, a positive average result, at least $1.20 won per $1 lost, and a worst drop under 20%', pass: a.n >= 200 && a.sumR / a.n > 0 && (perf(a.closed).pf || 0) >= 1.2 && a.maxDD < 0.2 },
    periods: periodPnl(a),
    curve: a.curve.filter((_, i) => i % step === 0 || i === a.curve.length - 1) };
}
function sigOut(s) {
  const last = lastPx(s.coin);
  return { ...s, x: undefined, last, movedR: s.entry && last != null ? (last - s.entry) * s.dir / s.R : null, proven: s.combo.status === 'ON' && s.score >= 60,
    brain: s.taken && s.taken.brain, research: s.taken && s.taken.research, live: s.status === 'filled' && ST.trackers.some(r => r.meta.id === s.id) };
}
function labJson() {
  const combos = [...COMBO.values()].map(c => {
    const cs = comboStatus(c), ex = learn.exitChoice[c.key];
    const variants = {}; for (const r of RULES) if (c.v[r] && c.v[r].n) variants[r] = { n: c.v[r].n, avg: +(c.v[r].sum / c.v[r].n).toFixed(3), win: +(c.v[r].w / c.v[r].n).toFixed(3) };
    return { key: c.key, setup: c.setup, tf: c.tf, style: STYLE[c.tf], kind: c.kind, n: c.n, win: c.w / c.n, avg: c.sum / c.n, recent: mean(c.recent), status: cs.status, mult: cs.mult, exit: ex ? ex.rule : exitFor({ setup: c.setup, tf: c.tf, kind: c.kind, style: STYLE[c.tf] }), learnedExit: !!ex, variants, proof: (({ days, lo, hi, ok, miss }) => ({ days, lo: lo == null ? null : +lo.toFixed(3), hi: hi == null ? null : +hi.toFixed(3), ok, miss }))(comboProof(c)) };
  }).sort((a, b) => b.avg - a.avg);
  const bySetup = {}, byStyle = {}, byKind = {};
  for (const c of combos) for (const [map, k] of [[bySetup, c.setup], [byStyle, c.style], [byKind, c.kind]]) { const x = map[k] || (map[k] = { n: 0, sum: 0, w: 0 }); x.n += c.n; x.sum += c.avg * c.n; x.w += c.win * c.n; }
  const fold = (m) => Object.entries(m).map(([k, x]) => ({ key: k, n: x.n, avg: x.sum / x.n, win: x.w / x.n })).sort((a, b) => b.avg - a.avg);
  const moods = [...REG.entries()].filter(([, g]) => g.n >= 20 && g.sum / g.n < -0.1).map(([k, g]) => { const [setup, tf, kind, trend, vol, session] = k.split('|'); return { setup, tf, kind, trend, vol, session, n: g.n, avg: g.sum / g.n }; }).sort((a, b) => a.avg - b.avg).slice(0, 40);
  return { research: researchCount, openResearch: ST.trackers.length, families: familyStats(), combos, bySetup: fold(bySetup), byStyle: fold(byStyle), byKind: fold(byKind), rules: RULE_LABEL, blockedMoods: moods, feeR: feeStats };
}
const feeStats = {};
// Proof: after-fee result per strategy family with a 95% confidence range, compared to random entries.
function familyStats() {
  const F = {};
  for (const c of COMBO.values()) {
    const fam = famOf(c.setup);
    for (const key of [fam, fam + '|' + STYLE[c.tf], fam + '|' + c.kind]) { const x = F[key] || (F[key] = { n: 0, sum: 0, sum2: 0, w: 0 }); x.n += c.n; x.sum += c.sum; x.sum2 += c.sum2; x.w += c.w; for (const [d, v] of Object.entries(withOpen(c).days || {})) addDay(x, d, v[0], v[1]); }
  }
  const out = {};
  for (const [k, x] of Object.entries(F)) {
    const q = dayProof(x), mu = q.mean;
    out[k] = { n: x.n, avg: +mu.toFixed(3), win: x.n ? +(x.w / x.n).toFixed(3) : null, days: q.days, halves: q.halves, lo: q.lo == null ? null : +q.lo.toFixed(3), hi: q.hi == null ? null : +q.hi.toFixed(3) };
  }
  const base = out.baseline;
  for (const [k, o] of Object.entries(out)) {
    const b = k.includes('|') ? out['baseline|' + k.split('|')[1]] : base;
    o.vsRandom = b && b.n >= 30 ? +(o.avg - b.avg).toFixed(3) : null;
    o.verdict = o.n < PROOF.n ? 'not enough trades yet' : o.hi != null && o.hi < 0 ? (o.days < PROOF.days ? `LOSING so far (${o.days} of ${PROOF.days} days)` : 'LOSING (proven)') : o.days < PROOF.days ? `too early: ${o.days} of ${PROOF.days} days` : o.lo > 0 ? (o.vsRandom != null && o.vsRandom <= 0 ? 'positive, but no better than random' : o.halves ? 'PROFITABLE (proven)' : 'positive, but only part of the time') : 'unclear, keep testing';
  }
  return out;
}
function learningJson() {
  const wl = (W) => W ? FEATS.map(f => ({ key: f, label: FEAT_LABEL[f], w: W[f] || 0 })).sort((a, b) => Math.abs(b.w) - Math.abs(a.w)) : null;
  return { lastRun: learn.lastRun, changes: learn.changes.slice(0, 80), rules: learn.rules, champ: wl(learn.weights.champ), chal: wl(learn.weights.chal), chalBirth: learn.chalBirth,
    impact: (() => { const W = {}; for (const id of ['brain', 'flat', 'research', 'aggressive', 'scalper']) { let L = []; try { L = fs.readFileSync(path.join(DIR, `trades-${id}.jsonl`), 'utf8').split('\n').filter(Boolean).map(x => { try { return JSON.parse(x); } catch (e) { return null; } }); } catch (e) { } for (const c of L) { if (!c || !c.closeT || !Number.isFinite(c.r)) continue; const o = ((W[istWeek(c.closeT)] = W[istWeek(c.closeT)] || {})[id] = W[istWeek(c.closeT)][id] || { n: 0, r: 0 }); o.n++; o.r += c.r; } }   // did learning change anything? Brain uses it, Flat never does
      return { weeks: Object.entries(W).sort((x, y) => x[0] < y[0] ? -1 : 1).map(([week, v]) => ({ week, ...Object.fromEntries(Object.entries(v).map(([id, o]) => [id, { n: o.n, avgR: +(o.r / o.n).toFixed(3) }])) })), runs: [...new Set(learn.changes.map(c => istDay(c.t)))].sort() }; })(),
    exitChoice: learn.exitChoice, reviews: learn.reviews.slice(0, 10), aiEnabled: !!cfg.openrouterKey, minRecords: 300, research: researchCount,
    aiSignals: { enabled: !!(cfg.openrouterKey && cfg.aiSignals), model: AIP().model, today: ST.aiDay || null, dailyMax: aiCap(), freeTier: aiFree,
      stats: Object.fromEntries(Object.entries(AISTAT).map(([k, a]) => [k, { n: a.n, win: a.n ? +(a.w / a.n).toFixed(3) : null, avgR: a.n ? +(a.sum / a.n).toFixed(3) : null }])) } };
}
function summaryJson(pts) { return Object.assign({ version: VERSION, time: now(), feed: wsUp ? 'live' : (MOCK ? 'mock' : 'down'), markets: M.size, ready: [...M.values()].filter(m => m.ready).length, tradfi: [...M.values()].filter(m => m.kind === 'tradfi').length,
        counters, research: researchCount, openResearch: ST.trackers.length, lastLearn: learn.lastRun, accounts: Object.values(ST.accounts).map(a => acctSummary(a, pts)) }, { venues: venueStatus }); }
function startHttp() {
  const srv = http.createServer(async (req, res) => {
    const u = new URL(req.url, 'http://x');
    const send = (code, body, type = 'application/json') => { res.writeHead(code, { 'content-type': type, 'access-control-allow-origin': '*', 'access-control-allow-headers': 'content-type,x-key', 'access-control-allow-methods': 'GET,POST,OPTIONS', 'cache-control': 'no-store' }); res.end(typeof body === 'string' ? body : JSON.stringify(body)); };
    if (req.method === 'OPTIONS') return send(204, '');
    if (u.pathname === '/health') return send(200, 'ok', 'text/plain');
    if ((u.searchParams.get('key') || req.headers['x-key']) !== cfg.key) return send(401, { error: 'bad key' });
    let body = {}; if (req.method === 'POST') { body = await new Promise(r => { let d = ''; req.on('data', c => { d += c; if (d.length > 1e5) req.destroy(); }); req.on('end', () => { try { r(JSON.parse(d || '{}')); } catch (e) { r({}); } }); }); }
    const p = u.pathname;
    try {
      if (p === '/' ) return send(200, `<meta name=viewport content="width=device-width"><body style="background:#0b0e13;color:#e9edf3;font:15px system-ui;padding:20px">Perps Shadow brain v${VERSION} is running. Open the app and paste this server address + key in Settings.</body>`, 'text/html; charset=utf-8');
      if (p === '/api/summary') return send(200, summaryJson(+(u.searchParams.get('pts') || 120)));
      if (p === '/api/signals') {
        let list = SIGS.filter(s => s.fam !== 'baseline').reverse(); const f = u.searchParams.get('filter'), k = u.searchParams.get('kind');
        if (f === 'proven') list = list.filter(s => s.combo.status === 'ON' && s.score >= 60);
        if (k) list = list.filter(s => s.kind === k);
        return send(200, list.slice(0, +(u.searchParams.get('limit') || 80)).map(sigOut));
      }
      if (p === '/api/positions') { const a = ST.accounts[u.searchParams.get('acct') || 'brain']; if (!a) return send(404, { error: 'no account' });
        return send(200, a.positions.map(x => { const last = lastPx(x.coin); return { ...x, tr: { stop: x.tr.stop, fills: x.tr.fills, maxFav: x.tr.maxFav }, last, upnl: last != null ? x.left * x.coins * x.dir * (last - x.entry) + x.realised : null }; })); }
      if (p === '/api/trades') { const a = ST.accounts[u.searchParams.get('acct') || 'brain']; if (!a) return send(404, { error: 'no account' }); return send(200, a.closed.slice(0, +(u.searchParams.get('limit') || 100))); }
      if (p === '/api/lab') return send(200, labJson());
      if (p === '/api/learning') return send(200, learningJson());
      if (p.startsWith('/api/replay/')) { const id = p.split('/').pop().replace(/[^a-f0-9]/g, ''); const f = path.join(REPLAY_DIR, id + '.json'); if (!fs.existsSync(f)) return send(404, { error: 'not found' }); return send(200, fs.readFileSync(f, 'utf8')); }
      if (p === '/api/markets') return send(200, [...M.values()].map(m => ({ coin: m.coin, kind: m.kind, maxLev: m.maxLev, last: m.cur1m ? m.cur1m.close : m.mark, funding: m.funding, ready: m.ready, venue: m.venue || 'pump' })));
      if (p === '/api/events') { const since = +(u.searchParams.get('since') || 0); return send(200, EVENTS.filter(e => e.n > since).slice(-100).map(e => e.type === 'signal' ? { n: e.n, t: e.t, type: e.type, s: sigOut(e.s) } : e)); }
      if (p === '/api/bubble') { const b = ST.accounts.brain, s = acctSummary(b, 2); return send(200, { feed: wsUp ? 'live' : 'down', equity: s.equity, retPct: s.retPct, open: s.open, todayPnl: s.todayPnl, todayN: s.todayN, last: b.closed[0] || null }); }
      if (p.startsWith('/api/rules/') && req.method === 'POST') { const r = learn.rules.find(x => x.id === p.split('/').pop()); if (!r) return send(404, { error: 'no rule' }); r.enabled = !!body.enabled; note('5 · Mistake memory', `You ${r.enabled ? 'turned on' : 'overruled'}: ${r.text}`); saveLearn(); return send(200, r); }
      if (p === '/api/learn' && req.method === 'POST') { learnNow('manual').catch(e => log('learn error', e.message)); return send(202, { started: true }); }
      if (p === '/api/review' && req.method === 'POST') { if (!cfg.openrouterKey) return send(400, { error: 'No OpenRouter key on the server' }); aiReview().then(() => {}, e => log('review error', e.message)); return send(202, { started: true }); }
      if (p === '/api/reset' && req.method === 'POST' && body.confirm === 'RESET') { const id = body.acct; if (ST.accounts[id]) { ST.accounts[id] = newAccount(id, ST.accounts[id].name, ST.accounts[id].desc); saveState(); } return send(200, { ok: true }); }
      return send(404, { error: 'not found' });
    } catch (e) { log('api error', p, e.stack); return send(500, { error: e.message }); }
  });
  srv.listen(cfg.port, '0.0.0.0', () => log(`API on :${cfg.port} · key ${cfg.key}`));
  return srv;
}

// ---------- event blackout (edit blackouts.json: [{"from":"2026-12-16T18:00:00Z","to":"2026-12-16T21:00:00Z","why":"FOMC"}]) ----------
let _bo = { t: 0, list: [] };
function blackoutNow() {
  if (now() - _bo.t > 60000) { let l = []; for (const f of [path.join(DIR, 'blackouts.json'), path.join(__dirname, '..', 'blackouts.json'), path.join(__dirname, 'blackouts.json')]) { l = readJson(f, null); if (Array.isArray(l)) break; l = []; } _bo = { t: now(), list: l }; }
  const t = now(); return _bo.list.find(b => t >= Date.parse(b.from) && t <= Date.parse(b.to)) || null;
}
function weeklyReview() {
  const b = ST.accounts.brain; if (!b) return null;
  const since = now() - 7 * DAY, list = b.closed.filter(c => c.closeT >= since), g = {};
  for (const c of list) { const k = `${c.setup} · ${TF_LABEL[c.tf] || c.tf} · ${c.venue === 'binance' ? 'Binance' : 'Pump.fun'}`; const x = g[k] || (g[k] = { key: k, n: 0, sumR: 0, pnl: 0 }); x.n++; x.sumR += c.r; x.pnl += c.pnl; }
  const rows = Object.values(g).filter(x => x.n >= 3).map(x => ({ ...x, avgR: +(x.sumR / x.n).toFixed(2), pnl: +x.pnl.toFixed(2) })).sort((p, q) => q.avgR - p.avgR);
  const all = perf(list), best = rows[0] || null, worst = rows.length > 1 ? rows[rows.length - 1] : null;
  const venues = { pump: perf(list.filter(c => (c.venue || 'pump') === 'pump')), binance: perf(list.filter(c => c.venue === 'binance')) };
  const text = !list.length ? 'No closed trades in the last 7 days.' :
    `Last 7 days: ${all.n} trades, ${(all.win * 100).toFixed(0)}% won, ${all.pnl >= 0 ? '+' : '−'}$${Math.abs(all.pnl).toFixed(2)} (avg ${pr(all.avgR)}). ` +
    (best ? `Best: ${best.key} (${pr(best.avgR)} over ${best.n}). ` : '') + (worst && worst.avgR < 0 ? `Worst: ${worst.key} (${pr(worst.avgR)} over ${worst.n}). ` : '') +
    (worst && worst.avgR < 0 ? `One rule to try: pause "${worst.key}" for a week.` : 'One rule to try: keep risk per trade unchanged and let the sample grow.');
  return { t: now(), all, venues, best, worst, text };
}
const csvCell = (v) => { const x = v == null ? '' : String(v); return /[",\n]/.test(x) ? '"' + x.replace(/"/g, '""') + '"' : x; };
function tradesCsv(a) {
  const cols = ['closeT', 'venue', 'coin', 'tf', 'setup', 'grade', 'dir', 'score', 'entry', 'exit', 'stop', 'lev', 'riskUsd', 'pnl', 'r', 'fees', 'funding', 'reason', 'why'];
  return cols.join(',') + '\n' + a.closed.map(c => cols.map(k => csvCell(k === 'closeT' ? new Date(c.closeT).toISOString() : c[k])).join(',')).join('\n');
}
function writeStatic() {   // JSON files the app reads straight from GitHub when there is no server
  const dir = path.join(DIR, 'api'); fs.mkdirSync(dir, { recursive: true });
  const w = (n, v) => fs.writeFileSync(path.join(dir, n), typeof v === 'string' ? v : JSON.stringify(v));
  w('summary.json', { ...summaryJson(120), venues: venueStatus, review: weeklyReview() });
  const sigs = SIGS.filter(s => s.fam !== 'baseline').reverse();
  for (const [fk, fn] of [['all', () => true], ['proven', s => s.combo.status === 'ON' && s.score >= 60]]) for (const kind of ['', 'crypto', 'tradfi'])
    w(`signals_${fk}${kind ? '_' + kind : ''}.json`, sigs.filter(fn).filter(s => !kind || s.kind === kind).slice(0, fk === 'all' && !kind ? 250 : 80).map(sigOut));
  for (const a of Object.values(ST.accounts)) {
    w(`positions_${a.id}.json`, a.positions.map(x => { const last = lastPx(x.coin); return { ...x, tr: { stop: x.tr.stop, fills: x.tr.fills, maxFav: x.tr.maxFav }, last, upnl: last != null ? x.left * x.coins * x.dir * (last - x.entry) + x.realised : null }; }));
    w(`trades_${a.id}.json`, a.closed.slice(0, 100));
  }
  w('trades_brain.csv', tradesCsv(ST.accounts.brain || { closed: [] }));
  w('copy.json', copyJson());
  w('lab.json', { ...labJson(), venues: venueStatus });
  w('learning.json', learningJson());
  w('review.json', weeklyReview());
  w('markets.json', [...M.values()].map(m => ({ coin: m.coin, kind: m.kind, maxLev: m.maxLev, last: m.cur1m ? m.cur1m.close : m.mark, funding: m.funding, ready: m.ready, venue: m.venue || 'pump' })));
  const b = ST.accounts.brain, bs = acctSummary(b, 2);
  w('bubble.json', { feed: 'static', equity: bs.equity, retPct: bs.retPct, open: bs.open, todayPnl: bs.todayPnl, todayN: bs.todayN, last: b.closed[0] || null });
  const mapped = EVENTS.map(e => e.type === 'signal' ? { n: e.n, t: e.t, type: e.type, s: sigOut(e.s) } : e); EVENTS.length = 0;
  ST.evLog = [...(ST.evLog || []), ...mapped].slice(-100); w('events.json', ST.evLog);
  try { const files = fs.readdirSync(REPLAY_DIR).map(f => ({ f, t: fs.statSync(path.join(REPLAY_DIR, f)).mtimeMs })).sort((x, y) => y.t - x.t);
    files.slice(0, 60).forEach(x => fs.copyFileSync(path.join(REPLAY_DIR, x.f), path.join(dir, 'replay_' + x.f)));
    files.slice(150).forEach(x => fs.unlinkSync(path.join(REPLAY_DIR, x.f)));
    for (const f of fs.readdirSync(dir)) if (f.startsWith('replay_') && !files.slice(0, 60).some(x => 'replay_' + x.f === f)) fs.unlinkSync(path.join(dir, f)); } catch (e) {}
}

// ---- Telegram (optional backup until the Android app is built) ----
let tgOffset = 0;
async function tg(method, body) { if (!cfg.telegramToken || MOCK) return null; try { const r = await fetch(`https://api.telegram.org/bot${cfg.telegramToken}/${method}`, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify(body) }); return await r.json(); } catch (e) { return null; } }
async function tgSend(text) { if (!cfg.telegramChatId) return; for (let i = 0; i < text.length; i += 3900) await tg('sendMessage', { chat_id: cfg.telegramChatId, text: text.slice(i, i + 3900), disable_web_page_preview: true }); }
let tgSeen = 0;
async function tgDigest() {
  if (!cfg.telegramToken || !cfg.telegramChatId) return;
  const evs = EVENTS.filter(e => e.n > tgSeen); if (evs.length) tgSeen = evs[evs.length - 1].n;
  const opens = evs.filter(e => e.type === 'signal' && e.s.taken && e.s.taken.brain && e.s.taken.brain.pos).map(e => e.s);
  const closes = evs.filter(e => e.type === 'close' && e.acct === 'brain').map(e => e.c);
  const reviews = evs.filter(e => e.type === 'review');
  for (const r of reviews) await tgSend('🧠 Weekly coach note\n\n' + r.text);
  if (!opens.length && !closes.length) return;
  const b = acctSummary(ST.accounts.brain, 2);
  let msg = `Brain: $${b.equity} (${b.retPct >= 0 ? '+' : ''}${b.retPct}%) · today ${fmt(b.todayPnl)}$\n`;
  if (opens.length) msg += '\nOpened\n' + opens.slice(0, 10).map(s => `${s.dir === 1 ? '🟢' : '🔴'} ${s.coin} ${TF_LABEL[s.tf]} ${s.setup} · score ${s.score} · risk $${s.taken.brain.risk} at ${s.taken.brain.lev}x`).join('\n');
  if (closes.length) msg += '\n\nClosed\n' + closes.slice(0, 10).map(c => `${c.pnl > 0 ? '✅' : '❌'} ${c.coin} ${TF_LABEL[c.tf]} ${c.setup} → ${c.reason} ${fmt(c.pnl)}$`).join('\n');
  await tgSend(msg);
}
async function pollTelegram() {
  if (!cfg.telegramToken || MOCK) { await sleep(60000); return; }
  const r = await tg('getUpdates', { offset: tgOffset, timeout: 25 }); if (!r || !r.ok) { await sleep(5000); return; }
  for (const u of r.result) { tgOffset = u.update_id + 1; const msg = u.message; if (!msg || !msg.text) continue; if (!cfg.telegramChatId) { cfg.telegramChatId = String(msg.chat.id); saveCfg(); await tgSend('Linked. Brain trades will be summarised here every 15 min.'); } }
}

// ---- candle cache ----
const CACHE_DIR = process.env.PERPS_CACHE || DIR; try { fs.mkdirSync(CACHE_DIR, { recursive: true }); } catch (e) {}
const CACHE = path.join(CACHE_DIR, 'candles.json.gz');
function saveCache() { const out = {}; for (const m of M.values()) if (m.ready || m.syncT) out[m.coin] = { bars: m.bars, part: m.part, evalT: m.evalT, syncT: m.ready ? now() : m.syncT };
  try { fs.writeFileSync(CACHE + '.tmp', zlib.gzipSync(JSON.stringify({ t: now(), coins: out }))); fs.renameSync(CACHE + '.tmp', CACHE); } catch (e) { log('cache save failed', e.message); } }
function loadCache() { try { const c = JSON.parse(zlib.gunzipSync(fs.readFileSync(CACHE))); if (now() - c.t > (ONCE ? 72 : 6) * HOUR) return null; return c; } catch (e) { return null; } }


// =================== MAIN ===================
async function main() {
  log(`Perps Shadow brain v${VERSION} — ${MOCK ? 'MOCK' : 'live'} · TFs ${cfg.timeframes.join(',')} · start $${cfg.startBalance} · fees ${cfg.feeTakerPct}%/${cfg.feeMakerPct}%`);
  ensureAccounts();
  await rebuildStats();
  startHttp();
  if (MOCK) return require(path.join(process.cwd(), 'mock.js'))({ M, cfg, INTERVALS, IV_MS, on1m, scanAll, setClock: (f) => { clock = f; }, ST, learnNow, labJson, learningJson, acctSummary, EVENTS, COMBO, log, Engine, saveState, equityOf });
  let n = await discoverAll(); log('Markets found:', n);
  while (!n) { log('No market reachable yet — retrying in 60s'); await sleep(60000); n = await discoverAll(); }
  const cache = loadCache(); if (cache) { for (const [coin, c] of Object.entries(cache.coins)) { const m = M.get(coin); if (m) { Object.assign(m, c); m.ready = true; } } log('Candle cache loaded'); }
  connectWs();
  (async () => {
    if (cache) for (const m of M.values()) if (m.ready) { try { m.ready = false; await loadCoin(m, now() - cache.t + 2 * MIN); } catch (e) { } m.ready = true; }
    for (;;) {
      const todo = [...M.values()].filter(m => !m.ready);
      for (const m of todo) { try { await loadCoin(m, 0); } catch (e) { log('load failed', m.coin, e.message); } }
      if (todo.length) { log(`History loaded: ${[...M.values()].filter(x => x.ready).length}/${M.size} markets`); saveCache(); }
      await sleep(60000);
    }
  })();
  const tick = () => setTimeout(() => { try { scanAll(); } catch (e) { log('tick error', e.stack); } tick(); }, MIN - (now() % MIN) + 4000);
  tick();
  setInterval(saveState, 2 * MIN);
  if (fbBase()) setInterval(() => checkManualTrades().catch(e => log('manual trades error', e.message)), MIN);
  let aiBusy = false; setInterval(() => { if (aiBusy) return; aiBusy = true; aiReviewSignals(50000).catch(e => log('AI review error', e.message)).finally(() => { aiBusy = false; }); }, MIN);
  setInterval(() => pollBinance1m().catch(() => {}), MIN);
  setInterval(saveCache, 10 * MIN);
  setInterval(() => { const before = new Set(M.keys()); discoverAll().then(() => { for (const coin of M.keys()) if (!before.has(coin) && wsUp && M.get(coin).venue !== 'binance') ws.send(JSON.stringify({ method: 'subscribe', subscription: { type: 'candle', coin, interval: '1m' } })); }).catch(() => {}); }, 15 * MIN);
  setInterval(() => tgDigest().catch(() => {}), 15 * MIN);
  // weekly learning: Sunday 03:00 IST; plus a first run as soon as 300 research trades exist
  setInterval(() => {
    const ist = new Date(now() + 330 * MIN), weekly = ist.getUTCDay() === 0 && ist.getUTCHours() === 3 && now() - learn.lastRun > 2 * DAY;
    const first = !learn.lastRun && researchCount >= 300;
    if (weekly || first) learnNow(weekly ? 'weekly' : 'first').catch(e => log('learn error', e.stack));
  }, 5 * MIN);
  (async () => { for (;;) { try { await pollTelegram(); } catch (e) { await sleep(5000); } } })();
  const bye = () => { log('Shutting down'); saveState(); saveCache(); process.exit(0); };
  process.on('SIGTERM', bye); process.on('SIGINT', bye);
}

// =================== ONE-SHOT MODE (GitHub Actions): wake up, catch up on missed candles, trade, save, exit ===================
// =================== AI SECOND OPINION ON EVERY SIGNAL (OpenRouter) ===================
// Advice only: the verdict is shown in the app and saved with the finished research trade, so the Lab can show
// whether "AI says take" actually beats "AI says skip". It never blocks, sizes or changes a paper trade.
function aiFacts(s) {
  const m = M.get(s.coin), ms = IV_MS[s.tf], all = m ? barsOf(m, s.tf).filter(b => b.timestamp + ms <= s.t) : [];
  const bars = all.slice(-220), S = bars.length > 60 ? Engine.series(bars) : null, i = bars.length - 1, p = (v) => v == null || !isFinite(v) ? null : +px(v);
  const entry = s.entry || s.ref, R = Math.abs(entry - s.stop);
  return {
    market: String(s.coin).replace('xyz:', '') + (s.kind === 'tradfi' ? ' (stock/commodity perp)' : ' (crypto perp)'), venue: s.venue === 'binance' ? 'Binance Futures' : 'Pump.fun (Hyperliquid)',
    timeframe: TF_LABEL[s.tf], style: s.style, side: s.dir === 1 ? 'LONG' : 'SHORT', setup: s.setup, grade: s.grade, counterTrend: !!s.counter,
    entry: p(entry), stop: p(s.stop), tp1: p(s.tp1), tp2: p(s.tp2), stopDistancePct: +(R / entry * 100).toFixed(3), stopInATR: s.riskAtr ? +s.riskAtr.toFixed(2) : null,
    feesAsShareOfRisk: +((2 * fees(s.coin).taker * entry) / R).toFixed(3),
    trend: { chart: s.ltf, higherTF: s.htf, secondHigherTF: s.htf2, btc1h: s.kind === 'crypto' && s.coin !== 'BTC' ? trendOf(M.get('BTC'), '1h', s.t) : null },
    indicators: S ? { ema20: p(S.ema20[i]), ema50: p(S.ema50[i]), ema200: p(S.ema200[i]), rsi14: S.rsi[i] != null ? +S.rsi[i].toFixed(1) : null, atr14: p(S.atr[i]) } : null,
    regime: s.reg, fundingHourly: m && m.funding != null ? m.funding : null, realMarketClosed: marketClosed(s.kind, s.coin, s.t),
    checklist: s.checks, botScore: s.score, botReasons: s.why, setupTrackRecord: s.combo,
    last24Candles_OHLC: bars.slice(-24).map(b => [p(b.open), p(b.high), p(b.low), p(b.close)]),
  };
}
async function aiOpinion(s) {
  const facts = aiFacts(s);
  const messages = [
    { role: 'system', content: 'You are an experienced perps trader giving a calibrated second opinion on ONE setup from a rule-based bot. Judge only from the facts given; do not invent news. Estimate pWin = probability price reaches TP1 (1.5 times the stop distance) before the stop. The trade is worth taking when pWin*1.5 - (1-pWin) - feesAsShareOfRisk > 0.05. Use setupTrackRecord (n, mean result after fees as a multiple of the money risked) as the base rate and adjust for trend alignment, higher-timeframe trend, BTC direction, funding crowding, stop size vs ATR, and how stretched price is. Verdicts: "take" = positive expectancy now; "wait" = good idea but poor entry/timing (e.g. chasing, stop inside noise); "skip" = negative expectancy. Do not default to skip — say take when the numbers support it. Reply with JSON only: {"verdict":"take"|"skip"|"wait","pWin":0-1,"confidence":0-100,"reason":"max 30 words, plain English, never use the trading term R","risks":["max 3 short risks"]}.' },
    { role: 'user', content: JSON.stringify(facts) },
  ];
  const body = { model: AIP().model, messages, max_tokens: 1500, temperature: 0.2, reasoning: { enabled: false }, response_format: { type: 'json_object' } };
  const call = async (b) => {
    const ctl = new AbortController(), to = setTimeout(() => ctl.abort(), 45000);
    try {
      const r = await fetch(AIP().url + '/chat/completions', { method: 'POST', signal: ctl.signal, headers: { authorization: `Bearer ${cfg.openrouterKey}`, 'content-type': 'application/json', 'x-title': 'Perps Shadow' }, body: JSON.stringify(b) });
      const j = await r.json().catch(() => ({})); return { ok: r.ok, status: r.status, j };
    } finally { clearTimeout(to); }
  };
  let res = await call(body);
  if (!res.ok && res.status === 400) { const b2 = { ...body }; delete b2.reasoning; delete b2.response_format; res = await call(b2); }   // model without those options
  if (!res.ok) { const e = new Error(`AI ${res.status}: ${(res.j.error && res.j.error.message) || ''}`.slice(0, 160)); e.status = res.status; throw e; }
  const txt = (res.j.choices && res.j.choices[0] && res.j.choices[0].message && res.j.choices[0].message.content) || '';
  const m = txt.match(/\{[\s\S]*\}/); if (!m) throw new Error('no JSON in reply');
  const o = JSON.parse(m[0]), v = String(o.verdict || '').toLowerCase();
  if (!['take', 'skip', 'wait'].includes(v)) throw new Error('bad verdict ' + v);
  return { v, c: clamp(Math.round(+o.confidence || 0), 0, 100), p: o.pWin != null && isFinite(+o.pWin) ? clamp(+o.pWin, 0, 1) : null, why: String(o.reason || '').slice(0, 240), risks: (Array.isArray(o.risks) ? o.risks : []).slice(0, 3).map(x => String(x).slice(0, 60)),
    model: res.j.model || cfg.aiSignalModel, t: now(), cost: res.j.usage && res.j.usage.cost != null ? +res.j.usage.cost : null };
}
// Free allowances: OpenRouter 50/day (1,000/day once the account has bought $10 of credit), others have their own. We stay just under.
let aiFree = null;
// which signals deserve the limited reviews: ones a bot is really trading, then proven setups, then the highest scores
const aiRank = (s) => (s.taken && ['brain', 'research', 'flat', 'aggressive'].some(k => s.taken[k] && s.taken[k].pos) ? 200 : 0) + (s.combo && s.combo.status === 'ON' ? 100 : 0) + (s.score || 0);
const aiCap = () => cfg.aiDailyMax > 0 ? cfg.aiDailyMax : (cfg.openrouterKey || '').startsWith('gsk_') ? 900 : (cfg.openrouterKey || '').startsWith('AIza') ? 200 : aiFree === false ? 900 : 45;
async function aiReviewSignals(budgetMs = 150000) {
  if (!cfg.openrouterKey || !cfg.aiSignals || MOCK) return;
  if (/openrouter\.ai/.test(AIP().url)) { try { const r = await fetch(AIP().url + '/key', { headers: { authorization: `Bearer ${cfg.openrouterKey}` }, signal: AbortSignal.timeout(8000) }), j = await r.json(); if (j && j.data && typeof j.data.is_free_tier === 'boolean') aiFree = j.data.is_free_tier; } catch (e) { } }
  const day = istDay(now()); if (!ST.aiDay || ST.aiDay.day !== day) ST.aiDay = { day, n: 0, fail: 0, cost: 0 };
  const fp = require('crypto').createHash('sha1').update(cfg.openrouterKey).digest('hex').slice(0, 10);
  if (ST.aiKeyFp !== fp) { if (ST.aiKeyFp) log('AI: new key detected — pause, counters and retries reset'); ST.aiKeyFp = fp; ST.aiDay = { day, n: 0, fail: 0, cost: 0 }; for (const x of SIGS) if (x.aiTries) x.aiTries = 0; }
  ST.aiv = ST.aiv || {};
  for (const [id, a] of Object.entries(ST.aiv)) if (now() - (a.t || 0) > 14 * DAY) delete ST.aiv[id];
  ST.aiDay.cap = aiCap(); ST.aiDay.model = AIP().model;
  // spread the allowance over the day, so afternoon and night signals get a review too (it used to be gone by 7 AM)
  const passed = ((now() + 330 * MIN) % DAY) / DAY, left = Math.max(0, Math.min(aiCap(), Math.ceil(aiCap() * passed) + 2) - ST.aiDay.n);
  if (!left) return;
  if (ST.aiDay.blockedUntil && now() < ST.aiDay.blockedUntil) return;     // key/credit problem: retry every 30 min, not every run
  const todo = SIGS.filter(s => s.fam !== 'baseline' && !s.ai && (s.aiTries || 0) < 2 && now() - s.t < 45 * MIN)
    .sort((a, b) => aiRank(b) - aiRank(a) || b.t - a.t).slice(0, Math.min(left, cfg.aiMaxPerRun));
  if (!todo.length) return;
  const T0 = Date.now(); let i = 0, ok = 0, fail = 0, stop = false;
  const worker = async () => {
    while (!stop && i < todo.length && Date.now() - T0 < budgetMs) {
      const s = todo[i++];
      try { s.ai = await aiOpinion(s); ST.aiv[s.id] = { v: s.ai.v, c: s.ai.c, t: s.t }; ST.aiDay.n++; ST.aiDay.cost += s.ai.cost || 0; ok++; }
      catch (e) { s.aiTries = (s.aiTries || 0) + 1; ST.aiDay.fail++; fail++; ST.aiDay.lastErr = String(e.message || e).slice(0, 160); if (e.status === 401 || e.status === 402 || e.status === 429) { stop = true; log('AI:', e.message, '— check the OpenRouter key / credits'); } }
    }
  };
  await Promise.all(Array.from({ length: cfg.aiConcurrency }, worker));
  if (stop) ST.aiDay.blockedUntil = now() + 30 * MIN; else if (ok) { ST.aiDay.blockedUntil = 0; ST.aiDay.lastErr = ''; }
  log(`AI: ${ok} signals reviewed, ${fail} failed · today ${ST.aiDay.n}/${aiCap()}${ST.aiDay.cost ? ` · $${ST.aiDay.cost.toFixed(3)} today` : ''}`);
}

// =================== COMMANDS FROM THE APP + DAILY SUMMARY (via the Firebase room) ===================
// In GitHub mode the app can't call the brain directly, so Lab buttons write a command into the room; the brain applies it here.
async function processCommands() {
  if (!fbBase() || MOCK) return;
  let cmds; try { cmds = (await fbFetch('/cmd')).j || {}; } catch (e) { log('Commands: ' + e.message); return; }
  for (const [k, c] of Object.entries(cmds).sort((a, b) => (a[1].t || 0) - (b[1].t || 0))) {
    let text = null;
    try {
      if (c.type === 'learnNow') { ST.learnRequested = { by: c.by || 'app', t: now() }; text = 'Learning will run at the end of this cycle'; }
      else if (c.type === 'toggleRule') { const r = learn.rules.find(x => x.id === c.id); if (r) { r.enabled = !!c.on; r.userSet = true; saveLearn(); text = `${c.on ? 'Turned ON' : 'Turned OFF'} avoid rule: ${r.text}`; } else text = 'Rule not found (it may have been replaced by a newer learning run)'; }
      else if (c.type === 'researchCopy') { const md = ['own', 'only', 'both'].includes(c.mode) ? c.mode : (c.on ? 'only' : 'own'); ST.researchMode = { ...ST.researchMode, [c.acct]: md }; ST.researchOn = { ...ST.researchOn, [c.acct]: md === 'only' }; ST.modeLog = [...(ST.modeLog || []), { t: now(), acct: c.acct, mode: md }].slice(-100); text = `${c.acct}: ${md === 'only' ? 'research calls ONLY' : md === 'both' ? 'BOTH — own signals and research calls side by side' : 'own signals only'}`; }
      else if (c.type === 'reviewNow') { ST.reviewRequested = { by: c.by || 'app', t: now() }; text = 'Coach note will be written at the end of this cycle'; }
      else text = 'Unknown command ' + c.type;
    } catch (e) { text = 'Command failed: ' + e.message; }
    await fbFetch('/cmd/' + encodeURIComponent(k), { method: 'DELETE' }).catch(() => {});
    await fbFetch('/activity', { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ t: { '.sv': 'timestamp' }, by: 'Brain', text: `${text} (asked by ${c.by || 'app'})`, key: 'cmd:' + k }) }).catch(() => {});
    log('Command', c.type, '→', text);
  }
}
// =================== TRADING BATTLE (referee) ===================
// Everyone has a separate $500 paper wallet. Score = % change of wallet value (open trades included, after all fees) since the period began.
const canonName = (n) => { const a = String(n || '').trim(), b = a.replace(/[\s_\-(]+(pc|laptop|desktop|computer|phone|mobile|tablet|tab|web|android|iphone|ios|windows|mac|fold|\d{1,2})\)?$/i, '').trim() || a; return b.charAt(0).toUpperCase() + b.slice(1); };   // "Nitish PC" = "Nitish"
const pKey = (name) => canonName(name).toLowerCase().replace(/[.#$\[\]\/\s]+/g, '_');
const placedOf = (x) => { const m = (v) => v > 1e14 ? Math.floor(v / 1000) : v; return (x.created ? m(x.created) : 0) || (x.plan && x.plan.at) || x.openTime || m(+x.id || 0); };
const tradeOwner = (t) => t.by || (t._by && !['Brain', 'Someone'].includes(t._by) ? t._by : null);
// The two-person battle. The app works the scores out from the trades themselves; the server only announces a finished week or month in Activity.
// Same rules as the app: $100 every Monday + top-ups (max $100 a month), everything carried forward, score = profit after fees ÷ money available in the period, 3 closed trades for a week, 10 for a month.
const SEASON0 = Date.parse('2026-12-20T01:40:00+05:30');
// ----- battle rules shared by the app and the server: keep both copies the same -----
const FRIENDS0 = Date.parse('2026-12-24T23:00:00+05:30');      // players who were in the room before this, and did not come through an invite, are the founders
const RULES2 = Date.parse('2026-12-21T00:00:00+05:30');        // from week 2 on, the score also counts the biggest fall, habits and steady days
const BT_DAYS = { week: 2, month: 5 };                          // a week needs trades closed on 2 different days, a month on 5
const wkStart = (t) => { const n = new Date(t + 19800000), d = (n.getUTCDay() + 6) % 7; return Date.UTC(n.getUTCFullYear(), n.getUTCMonth(), n.getUTCDate() - d) - 19800000; };
function grantTimes(s, b) { const L = []; if (!(s < b)) return L; L.push(s); for (let t = wkStart(s) + 6048e5; t < b && L.length < 2000; t += 6048e5) L.push(t); return L; }   // the $100s: one when you start, then every Monday 12 AM
const grantsFrom = (s, a, b, cash) => grantTimes(s, b).filter(t => t >= a).length * cash;
function bScore(L, put, floating, min, minDays, newRules, dayOf) {   // L: closed trades of the period, oldest first · put: the money for the period
  const n = L.length, pnl = L.reduce((s, t) => s + t.pnl, 0) + (floating || 0), ret = pnl / put * 100;
  let e = put, pk = put, dd = 0; for (const v of [...L.map(t => t.pnl), floating || 0]) { e += v; pk = Math.max(pk, e); if (pk > 0) dd = Math.max(dd, (pk - e) / pk); } dd = Math.min(100, dd * 100);
  const D = new Map(); for (const t of L) { const d = dayOf(t.closeTime || t.exitTime || 0); D.set(d, (D.get(d) || 0) + t.pnl); }
  const green = [...D.values()].filter(v => v > 0).length, gw = L.filter(t => t.pnl > 0).reduce((s, t) => s + t.pnl, 0), gl = -L.filter(t => t.pnl < 0).reduce((s, t) => s + t.pnl, 0), pf = gl > 0 ? gw / gl : gw > 0 ? 99 : null;
  if (!newRules) return { n, pnl, ret, dd, days: D.size, green, pf, score: ret, ok: n >= min, parts: null };
  const risk = (t) => (t.plan && t.plan.riskUsd) || t.riskUsd || 0;
  const big = L.filter(t => risk(t) > 0.05 * put).length, liq = L.filter(t => t.reasonOut === 'LIQUIDATED' || (t.closes || []).some(c => c.why === 'LIQUIDATED')).length;
  const wide = L.filter(t => (t.mods || []).some(m => m.what === 'stop' && m.from != null && m.to != null && (m.to - m.from) * t.dir < 0 && !/TP1|trail|Brain/i.test(m.by || ''))).length;
  const parts = { ret, fall: -dd / 2, days: Math.min(5, green), pf: pf != null && pf >= 1.5 && n >= 5 ? 2 : 0, big: -2 * big, wide: -2 * wide, liq: -5 * liq, nBig: big, nWide: wide, nLiq: liq };
  return { n, pnl, ret, dd, days: D.size, green, pf, score: ret + parts.fall + parts.days + parts.pf + parts.big + parts.wide + parts.liq, ok: n >= min && D.size >= minDays, parts };
}
// ----- end of shared battle rules -----
async function arenaUpdate() {
  if (!fbBase() || MOCK) return;
  const t = now(), cur = { week: istWeek(t), month: istDay(t).slice(0, 7) }, old = ST.battle; ST.battle = cur;
  if (!old || (old.week === cur.week && old.month === cur.month)) return;
  let T, U, P; try { [T, U, P] = [(await fbFetch('/trades')).j || {}, (await fbFetch('/topups')).j || {}, (await fbFetch('/players')).j || {}]; } catch (e) { ST.battle = old; throw e; }
  const who = new Map(), W0 = (ms) => Date.parse(istWeek(ms) + 'T00:00:00+05:30'), CT = (x) => x.closeTime || x.exitTime || 0;
  const topped = (k, a, b) => { const m = {}; let s = 0; for (const u of Object.values(U).filter(u => u && u.type === 'add' && u.key === k).sort((p, q) => p.t - q.t)) { const v = Math.max(0, Math.min(100 - (m[u.month] || 0), +u.amt || 0)); m[u.month] = (m[u.month] || 0) + v; if (u.t >= a && u.t < b) s += v; } return s; };
  const founder = (k) => { const p = P[k]; return p ? !p.inv && (p.since || 0) < FRIENDS0 && !p.no : now() < FRIENDS0 || Object.values(T).some(x => x && !x.legacy && tradeOwner(x) && pKey(tradeOwner(x)) === k && placedOf(x) < FRIENDS0); };
  const startOf = (k) => founder(k) ? SEASON0 : P[k] && P[k].ok === true ? (P[k].okAt || P[k].since) : Infinity, fromOf = (k) => founder(k) ? SEASON0 : P[k] && P[k].ok === true && P[k].battle ? P[k].battle : null;
  for (const [k, p] of Object.entries(P)) if (p && p.name) who.set(pKey(p.name), { name: canonName(p.name), L: [] });
  for (const x of Object.values(T)) { if (!x || x.deleted || x.legacy || x.status !== 'CLOSED' || !Number.isFinite(x.pnl) || placedOf(x) < SEASON0) continue; capLev(x, true); const o = tradeOwner(x); if (!o) continue; const k = pKey(o); if (!who.has(k)) who.set(k, { name: canonName(o), L: [] }); who.get(k).L.push(x); }
  for (const [type, min] of [['week', 3], ['month', 10]]) {
    if (!old[type] || old[type] === cur[type]) continue;
    const inP = (ms) => type === 'week' ? istWeek(ms) === old.week : istDay(ms).slice(0, 7) === old.month;
    const t0 = Date.parse((type === 'week' ? old.week : old.month + '-01') + 'T00:00:00+05:30'), t1 = type === 'week' ? t0 + 7 * DAY : Date.parse(istDay(t0 + 32 * DAY).slice(0, 7) + '-01T00:00:00+05:30');
    const rows = [...who].filter(([k]) => fromOf(k) != null && fromOf(k) < t1).map(([k, w]) => { const L = w.L.filter(x => CT(x) >= Math.max(t0, fromOf(k)) && CT(x) < t1).sort((a, b) => CT(a) - CT(b)), put = Math.max(1, grantsFrom(startOf(k), 0, t1, 100) + topped(k, 0, t1) + w.L.filter(x => CT(x) < t0).reduce((s, x) => s + x.pnl, 0));
      return { name: w.name, ...bScore(L, put, 0, min, BT_DAYS[type], t1 > RULES2, istDay) }; }).filter(r => r.n).sort((a, b) => b.ok - a.ok || b.score - a.score);
    if (!rows.length) continue; const f = (r) => `${r.name} ${r.parts ? (r.score >= 0 ? '+' : '−') + Math.abs(r.score).toFixed(1) + ' pts, ' : ''}${r.ret >= 0 ? '+' : '−'}${Math.abs(r.ret).toFixed(2)}% (${r.n} trades)`, win = rows.find(r => r.ok);
    await fbFetch('/activity', { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ t: { '.sv': 'timestamp' }, by: 'Brain', text: `${win ? `🏆 ${win.name} won the ${type}` : `The ${type} ended, nobody qualified (${min} closed trades on ${BT_DAYS[type]} days)`}: ${rows.map(f).join(' · ')}` }) });
    log(`Battle ${type} ${old[type]} settled: ${rows.map(f).join(' · ')}`);
  }
}
async function dailySummary() {
  const istNow = new Date(now() + 330 * MIN), day = istNow.toISOString().slice(0, 10);
  if (istNow.getUTCHours() < cfg.dailySummaryHourIST || ST.summaryDay === day) return;
  ST.summaryDay = day;
  const b = acctSummary(ST.accounts.brain, 2), lines = [`📊 Daily summary ${day}`, `Brain paper: $${b.equity} (${b.retPct >= 0 ? '+' : ''}${b.retPct}% total) · today ${fmt(b.todayPnl)}$ · ${b.trades} trades so far`];
  const lab = labJson(), on = lab.combos.filter(c => c.status === 'ON').sort((a, c) => c.avg - a.avg), worst = lab.combos.filter(c => c.n >= 30).sort((a, c) => a.avg - c.avg);
  lines.push(on.length ? `Winning so far, not proven yet (after fees): ${on.slice(0, 3).map(c => `${c.setup} ${TF_LABEL[c.tf]} ${c.kind} ${pr(c.avg)} (${c.n})`).join(' · ')}` : 'No setup makes money after fees yet.');
  if (worst.length) lines.push(`Worst: ${worst.slice(0, 2).map(c => `${c.setup} ${TF_LABEL[c.tf]} ${c.kind} ${pr(c.avg)}`).join(' · ')}`);
  if (fbBase()) {
    try {
      const tr = Object.values((await fbFetch('/trades')).j || {}).filter(t => t && !t.deleted && t.status === 'CLOSED' && t.closeDay === day);
      const pnl = tr.reduce((x, t) => x + (t.pnl || 0), 0), ov = tr.filter(t => t.broke && t.broke.length);
      lines.push(tr.length ? `Your manual trades today: ${tr.length} · ${pnl >= 0 ? '+' : '−'}$${Math.abs(pnl).toFixed(2)}${ov.length ? ` · ${ov.length} guard overrides (${ov.reduce((x, t) => x + (t.pnl || 0), 0) >= 0 ? '+' : '−'}$${Math.abs(ov.reduce((x, t) => x + (t.pnl || 0), 0)).toFixed(2)})` : ''}` : 'No manual trades closed today.');
    } catch (e) {}
  }
  const ai = ST.aiDay; if (ai && ai.day === istNow.toISOString().slice(0, 10)) lines.push(`AI reviews today: ${ai.n} ok, ${ai.fail} failed${ai.lastErr ? ' (' + ai.lastErr.slice(0, 60) + ')' : ''}`);
  const text = lines.join('\n');
  if (fbBase()) await fbFetch('/activity', { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ t: { '.sv': 'timestamp' }, by: 'Brain', text, key: 'daily:' + day }) }).catch(() => {});
  await tgSend(text).catch(() => {});
  log('Daily summary sent');
}

// =================== SHARED MANUAL TRADES (the app's Firebase room) ===================
// The phones close stops/targets live while the app is open. This closes them when both phones are closed:
// each run reads the room's open trades, replays the 1m candles since the last check, and writes any fill/close back —
// only if nobody changed that trade in the meantime (Firebase ETag), so a phone's action is never overwritten.
const FB = { url: String(process.env.FIREBASE_URL || cfg.firebaseUrl || '').trim().replace(/\/$/, ''), room: String(process.env.FIREBASE_ROOM || cfg.firebaseRoom || '').trim() };
const fbBase = () => (FB.url && FB.room ? `${FB.url}/perps/${encodeURIComponent(FB.room)}` : null);
async function fbFetch(p, opts = {}) {
  const r = await fetch(fbBase() + p + '.json', opts), txt = await r.text();
  let j = null; try { j = JSON.parse(txt); } catch (e) {}
  if (!r.ok) { const e = new Error(`Firebase ${r.status}: ${(j && j.error) || txt.slice(0, 120)}`); e.status = r.status; throw e; }
  return { j, etag: r.headers.get('etag') };
}
function manualClosePart(t, frac, price, why, maker, at) { // same maths as the app's closePart()
  frac = Math.min(frac, t.left); if (frac <= 0) return;
  const fee = frac * t.coins * price * (maker ? (t.feeMk ?? t.feeOut) : t.feeOut);
  t.realised = (t.realised || 0) + frac * t.coins * t.dir * (price - t.entry) - fee;
  t.left = +(t.left - frac).toFixed(6); (t.closes = t.closes || []).push({ frac, px: price, t: at, why, by: 'Brain' });
  if (t.left <= 1e-6) {
    const pnl = t.realised - t.notional * t.feeIn + (t.funding || 0);
    Object.assign(t, { status: 'CLOSED', exit: price, exitTime: at, closeTime: at, closeDay: istDay(at), pnl, r: pnl / t.riskUsd, reasonOut: why });
  }
}
const manualLiq = (t, e) => { if (!String(t.coin).startsWith('BN:')) return Engine.liqPrice(e, t.dir, t.lev, t.maxLev); const m = t.mmr || BN_MMR[BN_LEV[String(t.coin).slice(3)]] || 0.05; return e * (1 - t.dir / t.lev) / (1 - t.dir * m); };   // the app stores the market's own maintenance rate on the trade
// funding on your own trades: the app books it every hour while it is open; this books the hours when both phones are closed
function manualFunding(t) {
  if (t.status !== 'OPEN') return false; const h = Math.floor(now() / HOUR), m = M.get(t.coin) || M.get(String(t.coin).replace(/^BN:(.+)USDT$/, '$1')), every = t.fundH || (String(t.coin).startsWith('BN:') ? 8 : 1);
  const last = t.fundHour != null ? t.fundHour : Math.floor((t.openTime || now()) / HOUR); if (!m || m.funding == null || h <= last) return false;
  let n = 0; for (let k = Math.max(last + 1, h - 72); k <= h; k++) if (k % every === 0) n++; if (!n) return false;
  t.funding = (t.funding || 0) - t.dir * t.notional * t.left * m.funding * every * n; t.fundHour = h; return true;
}
function replayManual(t, bars) { // closed 1m candles, oldest first; when stop and target touch in one candle, assume the stop (worst case)
  const notes = [];
  for (const b of bars) {
    const at = b.timestamp + MIN;
    if (t.status === 'PENDING') {
      if (!(t.dir === 1 ? b.low <= t.limit : b.high >= t.limit)) continue;
      const fillPx = t.limit, R = Math.abs(fillPx - t.initStop), d2 = t.dir === 1 ? 3 * R : Math.min(3 * R, fillPx * 0.9), d1 = Math.min(1.5 * R, d2 / 2);   // same targets as the app
      Object.assign(t, { status: 'OPEN', entry: fillPx, openTime: at, notional: t.coins * fillPx, margin: t.coins * fillPx / t.lev, tp1: fillPx + t.dir * d1, tp2: fillPx + t.dir * d2,
        tp1Done: false, liq: manualLiq(t, fillPx), riskUsd: t.coins * (R + fillPx * t.feeIn + t.initStop * t.feeOut) });
      if (t.tpMode === 'single' && t.tp) { t.tp1 = t.tp; t.tp2 = t.tp; }
      if (t.tpMode === 'trail') { t.tp1 = null; t.tp2 = null; }
      if (t.plan) Object.assign(t.plan, { entry: fillPx, at });
      notes.push(`limit filled at ${px(fillPx)}`);
      continue;                                    // the fill candle itself is not checked for exits (we don't know the order inside it)
    }
    if (t.status !== 'OPEN') break;
    const d = t.dir, adverse = (lvl) => (d === 1 ? b.low <= lvl : b.high >= lvl), favour = (lvl) => (d === 1 ? b.high >= lvl : b.low <= lvl);
    const worse = (lvl) => { const x = d === 1 ? Math.min(lvl, b.open) : Math.max(lvl, b.open); return !t.liq ? x : d === 1 ? Math.max(x, t.liq) : Math.min(x, t.liq); }; // gap through the level → fill at the open
    const R = Math.abs(t.entry - t.initStop) || 1e-12;
    t.mfe = Math.max(t.mfe || 0, ((d === 1 ? b.high : b.low) - t.entry) * d / R); t.mae = Math.min(t.mae || 0, ((d === 1 ? b.low : b.high) - t.entry) * d / R);
    if (t.liq && adverse(t.liq) && (d === 1 ? t.liq >= t.stop : t.liq <= t.stop)) {
      t.realised = (t.realised || 0) - t.margin * t.left; (t.closes = t.closes || []).push({ frac: t.left, px: t.liq, t: at, why: 'LIQUIDATED', by: 'Brain' }); t.left = 0; const pnl = t.realised - t.notional * t.feeIn + (t.funding || 0);
      Object.assign(t, { status: 'CLOSED', exit: t.liq, exitTime: at, closeTime: at, closeDay: istDay(at), pnl, r: pnl / t.riskUsd, reasonOut: 'LIQUIDATED' }); notes.push('liquidated'); break;
    }
    if (adverse(t.stop)) { const why = t.trailOn ? 'Trailing stop' : t.stop === t.initStop ? 'Stop' : 'Stop (moved)'; manualClosePart(t, t.left, worse(t.stop), why, false, at); notes.push(why.toLowerCase() + ' hit'); break; }
    if (t.tpMode === 'plan') {
      if (!t.tp1Done && t.tp1 && favour(t.tp1)) { manualClosePart(t, 0.5, t.tp1, 'TP1', true, at); t.tp1Done = true; t.stop = t.entry; notes.push('TP1 hit, stop to entry'); }
      if (t.tp1Done && t.status === 'OPEN' && !t.trailAfterTp1 && t.tp2 && favour(t.tp2)) { manualClosePart(t, t.left, t.tp2, 'TP2', true, at); notes.push('TP2 hit'); }
    } else if (t.tpMode === 'single' && t.tp && favour(t.tp)) { manualClosePart(t, t.left, t.tp, 'TP', true, at); notes.push('target hit'); }
    // trailing stop: follows the best price by a fixed distance; only ever tightens
    if (t.status === 'OPEN' && (t.tpMode === 'trail' || (t.trailAfterTp1 && t.tp1Done)) && t.trailDist > 0) {
      t.trailOn = true; const best = d === 1 ? b.high : b.low; t.trailBest = t.trailBest == null ? best : (d === 1 ? Math.max(t.trailBest, best) : Math.min(t.trailBest, best));
      const ns = t.trailBest - d * t.trailDist; if (d === 1 ? ns > t.stop : ns < t.stop) { t.stop = +ns.toPrecision(10); if (!notes.includes('trailing stop moved')) notes.push('trailing stop moved'); }
    }
  }
  return notes;
}
async function checkManualTrades() {
  if (!fbBase() || MOCK) return;
  let all;
  try { all = (await fbFetch('/trades')).j || {}; } catch (e) { log('Manual trades: ' + e.message); return; }
  ST.manual = ST.manual || {};
  let checked = 0, changed = 0, capped = 0;
  for (const [id, t] of Object.entries(all)) {                            // store the leverage correction once, so every phone and the battle use the same numbers
    const tt = t && JSON.parse(JSON.stringify(t)); if (!capLev(tt, t && placedOf(t) >= SEASON0)) continue; if (!tt.by && tradeOwner(t)) tt.by = tradeOwner(t);
    try { const cur = await fbFetch('/trades/' + encodeURIComponent(id), { headers: { 'X-Firebase-ETag': 'true' } }); if (JSON.stringify(cur.j) !== JSON.stringify(t)) continue; tt._u = now(); tt._by = 'Brain'; await fbFetch('/trades/' + encodeURIComponent(id), { method: 'PUT', headers: { 'if-match': cur.etag, 'content-type': 'application/json' }, body: JSON.stringify(tt) }); all[id] = tt; capped++; log(`Leverage of ${tt.coin} trade ${id}: ${tt.levFix.lev}x -> ${tt.lev}x`); } catch (e) { log('Leverage fix', id, e.message); }
  }
  if (capped) await fbFetch('/activity', { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ t: { '.sv': 'timestamp' }, by: 'Brain', text: `${capped} battle trade${capped > 1 ? 's' : ''} had more leverage than Binance allows and ${capped > 1 ? 'were' : 'was'} counted again at the real limit` }) }).catch(() => {});
  for (const [id, t] of Object.entries(all)) {
    if (!t || t.deleted || t.legacy || (t.status !== 'OPEN' && t.status !== 'PENDING')) { delete ST.manual[id]; continue; }
    const start = t.status === 'PENDING' ? (t.created ? Math.floor(t.created / (t.created > 1e14 ? 1000 : 1)) : now() - HOUR) : (t.openTime || now() - HOUR);
    const from = Math.max(ST.manual[id] || 0, start), endClosed = Math.floor(now() / MIN) * MIN;
    if (endClosed - from < MIN) continue;
    let bars;
    try { bars = (await fetchBars(t.coin, '1m', Math.min(1400, Math.ceil((now() - from) / MIN) + 2))).filter(b => b.timestamp >= from && b.timestamp + MIN <= now()); }
    catch (e) { log('Manual trades: candles failed for', t.coin, e.message); continue; }
    checked++;
    if (!bars.length) continue;
    const before = JSON.stringify(t), tt = JSON.parse(before), funded = manualFunding(tt), notes = replayManual(tt, bars);
    if (!notes.length && funded) notes.push('funding');
    if (!notes.length) { ST.manual[id] = bars[bars.length - 1].timestamp + MIN; continue; }
    if (notes.length === 1 && notes[0] === 'trailing stop moved' && tt.status === 'OPEN' && Math.abs(tt.stop - t.stop) < (tt.trailDist || 0) * 0.25) { ST.manual[id] = bars[bars.length - 1].timestamp + MIN; continue; }   // tiny trail moves: don't spam writes
    try {
      const cur = await fbFetch('/trades/' + encodeURIComponent(id), { headers: { 'X-Firebase-ETag': 'true' } });
      if (JSON.stringify(cur.j) !== before) { log('Manual trade', id, 'changed on a phone meanwhile — re-checking next run'); continue; }
      tt._u = now(); tt._by = 'Brain';
      await fbFetch('/trades/' + encodeURIComponent(id), { method: 'PUT', headers: { 'if-match': cur.etag, 'content-type': 'application/json' }, body: JSON.stringify(tt) });
      ST.manual[id] = bars[bars.length - 1].timestamp + MIN; changed++;
      if (notes.length === 1 && notes[0] === 'funding') continue;      // booked quietly, no message
      const side = tt.dir === 1 ? 'long' : 'short', res = tt.status === 'CLOSED' ? ` · ${tt.pnl >= 0 ? '+' : '−'}$${Math.abs(tt.pnl).toFixed(2)} (${pr(tt.r)})` : '';
      const text = `${String(tt.coin).replace('xyz:', '')} ${side}: ${notes.join(', ')}${res} — closed by the server while the app was shut`;
      await fbFetch('/activity', { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ t: { '.sv': 'timestamp' }, by: 'Brain', text, trade: id }) }).catch(() => {});
      log('Manual trade', id, text);
    } catch (e) { log('Manual trade', id, e.status === 412 ? 'changed on a phone meanwhile — re-checking next run' : e.message); }
  }
  if (checked || changed) log(`Manual trades: ${checked} checked, ${changed} updated`);
}

// =================== COPY TRADING ===================
// The app keeps the list of traders in the Firebase room (/copy). Each one gets a separate $100 paper wallet here that only mirrors that wallet.
// Hyperliquid publishes every wallet's fills, so entries, adds, part-closes and closes are copied in order, also the ones between two runs.
// Price of a copy = open of the first 1-minute candle that starts after the trader's own fill. Size = same share of the account as theirs.
const COPY_FILE = path.join(DIR, 'trades-copy.jsonl'), COPY_CASH = 100;
const barsCache = new Map();
async function rangeBars(coin, iv, from, to) {
  const ms = IV_MS[iv] || { '1m': MIN, '15m': 15 * MIN, '1h': HOUR, '4h': 4 * HOUR }[iv], k = `${coin}|${iv}|${Math.floor(from / ms)}|${Math.floor(to / ms)}`; if (barsCache.has(k)) return barsCache.get(k);
  const r = ((await info({ type: 'candleSnapshot', req: { coin, interval: iv, startTime: Math.floor(from), endTime: Math.floor(to) } }, 20 + Math.ceil((to - from) / ms / 60))) || []).map(toBar).sort((a, b) => a.timestamp - b.timestamp); barsCache.set(k, r); return r;
}
const copyUpnl = (w) => Object.values(w.pos).reduce((s, p) => s + p.dir * p.qty * ((p.last || p.entry) - p.entry) + p.funding, 0);
const copyEq = (w) => w.cash + copyUpnl(w);
async function copyWhy(p, closed) {
  try {
    const end = closed ? Math.min(now(), p.closeT + 5 * HOUR) : now(), [bars, hi, btc] = [await rangeBars(p.coin, '15m', p.openT - 4 * DAY, end), await rangeBars(p.coin, '4h', p.openT - 20 * DAY, p.openT), await rangeBars('BTC', '1h', p.openT - 12 * HOUR, p.openT)], m = M.get(p.coin);
    return Engine.whyTrade({ coin: p.coin, dir: p.dir, entry: closed ? p.entry : p.their.entry || p.entry, exit: closed ? p.exit : null, t0: p.openT, t1: closed ? p.closeT : null, pnl: closed ? p.pnl : null, bars, hi, btc, funding: p.fund0 != null ? p.fund0 : m ? m.funding : null });
  } catch (e) { return null; }
}
function copyCut(w, p, frac, price, t) {                                    // sell part (or all) of a copy
  (p.ev = p.ev || []).push({ t, px: price, b: p.dir === 1 ? 0 : 1 }); if (p.ev.length > 60) p.ev.splice(1, 1);
  const q = p.qty * frac, fee = q * price * fees(p.coin).taker, share = p.funding * frac; p.feeOut = (p.feeOut || 0) + fee; p.fundPaid = (p.fundPaid || 0) + share; w.cash += p.dir * q * (price - p.entry) - fee + share; p.realised += p.dir * q * (price - p.entry) - fee + share; p.funding -= share; p.outV += q * price; p.outQ += q; p.qty -= q;
  if (p.qty > p.maxQty * 1e-6 && frac < 1) return null;
  const c = { id: p.id, coin: p.coin, dir: p.dir, lev: p.lev, entry: p.entry, exit: p.outV / p.outQ, openT: p.openT, closeT: t, pnl: p.realised - p.feeIn, margin: p.margin, qty: p.maxQty, fees: p.feeIn + (p.feeOut || 0), fund: p.fundPaid || 0, k: p.k, their: p.their, theirExit: p.theirExit, ev: p.ev || null, an: p.an, fund0: p.fund0 };
  delete w.pos[p.coin]; w.closed.unshift(c); w.n++; if (c.pnl > 0) w.w++; w.pnl += c.pnl; w.fresh.push(c); return c;
}
function copyAdd(w, coin, dir, theirSz, price, theirPx, t, k, lev) {         // open, or add to, a copy
  let p = w.pos[coin], notional = theirSz * price * k; const used = Object.values(w.pos).reduce((s, x) => s + x.qty * x.entry / x.lev, 0), free = Math.max(0, copyEq(w) - used) * 0.97;
  if (!p) notional = Math.max(notional, Math.min(10, free * lev));           // the exchange minimum is a $10 position
  notional = Math.min(notional, free * lev); if (notional < (p ? 1 : 5)) { w.skipped++; return; }
  const q = notional / price, fee = notional * fees(coin).taker; w.cash -= fee;
  if (!p) { const m = M.get(coin); p = w.pos[coin] = { id: uid(), coin, dir, lev, entry: price, qty: 0, maxQty: 0, openT: t, realised: 0, feeIn: 0, funding: 0, outV: 0, outQ: 0, their: { entry: theirPx, sz: 0 }, an: null, last: price, margin: 0, k: q / theirSz, fund0: m ? m.funding : null, fT: t }; w.lagN++; w.lagS += (price - theirPx) / theirPx * dir * 100; }
  (p.ev = p.ev || []).push({ t, px: price, b: dir === 1 ? 1 : 0 }); if (p.ev.length > 60) p.ev.splice(1, 1);
  p.entry = (p.entry * p.qty + price * q) / (p.qty + q); p.their.entry = (p.their.entry * p.their.sz + theirPx * theirSz) / (p.their.sz + theirSz); p.their.sz += theirSz; p.qty += q; p.maxQty = Math.max(p.maxQty, p.qty); p.feeIn += fee; p.margin = Math.max(p.margin, p.qty * p.entry / p.lev);
}
async function copyOne(id, cfgT, w) {
  const st = { eq: null, lev: {}, liq: {} };
  try { const P = await info({ type: 'portfolio', user: cfgT.addr }, 20), g = (n) => ((P || []).find(x => x[0] === n) || [])[1] || {}, h = g('day').accountValueHistory || g('month').accountValueHistory || [], m = g('month').pnlHistory || [], mp = g('perpMonth').pnlHistory || []; st.eq = h.length ? +h[h.length - 1][1] : null; const pm = mp.length ? mp : m; w.real = { eq: st.eq || 0, m: pm.length ? +pm[pm.length - 1][1] - +pm[0][1] : null }; } catch (e) { }
  for (const dex of ['', 'xyz']) { try { const s = await info(dex ? { type: 'clearinghouseState', user: cfgT.addr, dex } : { type: 'clearinghouseState', user: cfgT.addr }, 2); for (const a of s.assetPositions || []) { const p = a.position; st.lev[p.coin] = p.leverage && +p.leverage.value; st.liq[p.coin] = +p.liquidationPx || null; } if (!(st.eq > 0)) st.eq = Math.max(st.eq || 0, +(s.marginSummary || {}).accountValue || 0); } catch (e) { } }
  let F = [], from = w.cur; for (let i = 0; i < 4; i++) { const r = (await info({ type: 'userFillsByTime', user: cfgT.addr, startTime: from, aggregateByTime: true }, 40)) || []; F = F.concat(r); if (r.length < 2000) break; from = r[r.length - 1].time; }
  const seen = new Set(w.seen || []), key = (f) => f.tid + ':' + f.oid + ':' + f.time; F = F.filter(f => f.time >= cfgT.t && !/^[@#+]|\//.test(f.coin) && !seen.has(key(f)) && seen.add(key(f))).sort((a, b) => a.time - b.time);
  const byCoin = {}; for (const f of F) { const o = byCoin[f.coin] = byCoin[f.coin] || [f.time, f.time]; o[1] = f.time; }
  const px1 = {}; for (const [c, [a, b]] of Object.entries(byCoin)) px1[c] = await rangeBars(c, '1m', Math.max(a - MIN, b - 4900 * MIN), Math.min(now(), b + 30 * MIN));
  const done = [];
  for (const f of F) {
    if (w.status === 'wiped') break;
    const t1 = Math.floor(f.time / MIN) * MIN + MIN; if (t1 + 5000 > now()) break;                  // the next minute hasn't started yet: take this one in the next run
    const b = (px1[f.coin] || []).find(x => x.timestamp >= t1), price = b ? b.open : +f.px, s0 = +f.startPosition, d = (f.side === 'B' ? 1 : -1) * +f.sz, s1 = Math.abs(s0 + d) < Math.abs(d) * 1e-6 ? 0 : s0 + d; let p = w.pos[f.coin]; done.push(f);
    const k = copyEq(w) / Math.max(st.eq || 1000, 1), m = M.get(f.coin), lev = Math.max(1, Math.min(st.lev[f.coin] || 5, (m && m.maxLev) || 50)), dir1 = Math.sign(s1);
    if (p) p.last = price;
    if (p && p.dir !== Math.sign(s0)) { p.theirExit = p.theirExit || +f.px; copyCut(w, p, 1, price, t1); p = null; }          // out of step (missed something): start clean
    if (s0 !== 0 && (s1 === 0 || Math.sign(s1) !== Math.sign(s0))) { if (p) { p.theirExit = +f.px; copyCut(w, p, 1, price, t1); } if (s1 !== 0 && cfgT.on !== false) copyAdd(w, f.coin, dir1, Math.abs(s1), price, +f.px, t1, k, lev); }
    else if (s0 === 0) { if (cfgT.on !== false) copyAdd(w, f.coin, dir1, Math.abs(s1), price, +f.px, t1, k, lev); }
    else if (Math.abs(s1) > Math.abs(s0)) { if (p && cfgT.on !== false) copyAdd(w, f.coin, dir1, Math.abs(d), price, +f.px, t1, p.k, p.lev); }
    else if (p) copyCut(w, p, Math.abs(d) / Math.abs(s0), price, t1);
    if (copyEq(w) <= 0.5) { for (const x of Object.values(w.pos)) copyCut(w, x, 1, x.last, t1); w.status = 'wiped'; }
  }
  if (done.length) w.cur = done[done.length - 1].time; else if (!F.length) w.cur = Math.max(w.cur, now() - 10 * MIN);
  w.seen = [...seen].filter(x => +x.split(':')[2] >= w.cur - HOUR).slice(-400); if (F.length > done.length) { const left = new Set(F.slice(done.length).map(key)); w.seen = w.seen.filter(x => !left.has(x)); }
  if (w.status !== 'wiped') w.status = 'ok';
  if (Object.keys(w.pos).length) try {                                      // their stop and target orders that are waiting on the exchange
    const O = []; for (const dex of ['', ...(Object.keys(w.pos).some(c => c.startsWith('xyz:')) ? ['xyz'] : [])]) O.push(...((await info(dex ? { type: 'frontendOpenOrders', user: cfgT.addr, dex } : { type: 'frontendOpenOrders', user: cfgT.addr }, 20)) || []));
    for (const p of Object.values(w.pos)) { const mine = O.filter(o => o.coin === p.coin && (o.isPositionTpsl || o.reduceOnly) && (o.side === 'A') === (p.dir === 1)), px0 = (o) => +(o.isTrigger ? o.triggerPx : o.limitPx), ref = p.last || p.entry;
      const sl = mine.filter(o => o.isTrigger && (ref - px0(o)) * p.dir > 0).map(px0).sort((a, b) => (b - a) * p.dir)[0], tp = [...new Set(mine.filter(o => (px0(o) - ref) * p.dir > 0).map(px0))].sort((a, b) => (a - b) * p.dir).slice(0, 3); p.prot = { sl: sl || null, tp, liq: st.liq[p.coin] || null }; }
  } catch (e) { }
}
async function copyRun(deadline) {
  if (!fbBase() || MOCK) return; let L; try { L = (await fbFetch('/copy')).j || {}; } catch (e) { log('Copy trading: ' + e.message); return; }
  const C = ST.copy = ST.copy || {}; barsCache.clear(); let ran = 0;
  for (const [id, x] of Object.entries(L)) {
    if (!x || x.src !== 'pump' || !/^0x[0-9a-f]{40}$/.test(x.addr || '')) continue; let w = C[id]; if (x.removed && (!w || w.gone)) continue;
    if (!w) w = C[id] = { addr: x.addr, t: x.t, cur: x.t, cash: COPY_CASH, pos: {}, closed: [], n: 0, w: 0, pnl: 0, skipped: 0, lagN: 0, lagS: 0, status: 'ok', seen: [] };
    if (Date.now() > deadline) break; w.fresh = [];
    try { if (w.status !== 'wiped') await copyOne(id, x, w); ran++; } catch (e) { w.status = 'error'; log('Copy', id, e.message); }
    for (const p of Object.values(w.pos)) {                                  // live price and hourly funding
      const m = M.get(p.coin); let px0 = m && m.cur1m ? m.cur1m.close : null; if (px0 == null) { try { const b = await rangeBars(p.coin, '1m', now() - 15 * MIN, now()); px0 = b.length ? b[b.length - 1].close : null; } catch (e) { } } if (px0) p.last = px0;
      const h = Math.floor(now() / HOUR) - Math.floor(p.fT / HOUR); if (h > 0) { p.fT = now(); if (m && m.funding != null) p.funding -= p.dir * p.qty * p.last * m.funding * Math.min(h, 72); }
      if (!p.an) p.an = await copyWhy(p, false);
    }
    if (w.status !== 'wiped' && copyEq(w) <= 0.5) { for (const p of Object.values(w.pos)) copyCut(w, p, 1, p.last, now()); w.status = 'wiped'; }
    if (x.removed) { for (const p of Object.values(w.pos)) copyCut(w, p, 1, p.last, now()); w.gone = true; }
    for (const c of w.fresh) { const a = await copyWhy(c, true); if (a) c.an = { ...a, by: 'rules' }; fs.appendFileSync(COPY_FILE, JSON.stringify({ trader: id, addr: w.addr, ...c }) + '\n'); }
    // a trade that closed recently is looked at once more when a few hours have passed, to see what price did afterwards
    for (const c of w.closed.slice(0, 12)) if (!c.again && now() - c.closeT > 4.5 * HOUR) { c.again = true; const a = await copyWhy(c, true); if (a && (!c.an || c.an.by !== 'ai')) c.an = { ...a, by: 'rules' }; }
    delete w.fresh; w.closed = w.closed.slice(0, 60);
  }
  await copyAi(); if (ran) log(`Copy trading: ${ran} trader${ran > 1 ? 's' : ''} · ${Object.values(C).filter(w => !w.gone).map(w => `$${copyEq(w).toFixed(2)} (${Object.keys(w.pos).length} open, ${w.n} closed)`).join(' · ')}`);
}
// The AI rewrites up to 2 analyses per run (10 a day) from the same facts, in plain words. Without it, the rule-based text stays.
async function copyAi() {
  if (!cfg.openrouterKey || MOCK) return; const day = istDay(now()); if (!ST.aiDay || ST.aiDay.day !== day) ST.aiDay = { day, n: 0, fail: 0, cost: 0 }; if (ST.aiDay.blockedUntil && now() < ST.aiDay.blockedUntil) return; ST.aiDay.copy = ST.aiDay.copy || 0;
  const todo = Object.values(ST.copy || {}).filter(w => !w.gone).flatMap(w => w.closed.filter(c => c.an && c.an.by === 'rules' && !c.aiTry && now() - c.closeT < 2 * DAY)).sort((a, b) => b.closeT - a.closeT).slice(0, 2);
  for (const c of todo) {
    if (ST.aiDay.copy >= 10 || ST.aiDay.n >= aiCap()) return; c.aiTry = 1;
    try {
      const ctl = AbortSignal.timeout(45000), r = await fetch(AIP().url + '/chat/completions', { method: 'POST', signal: ctl, headers: { authorization: `Bearer ${cfg.openrouterKey}`, 'content-type': 'application/json', 'x-title': 'Perps Shadow' }, body: JSON.stringify({ model: AIP().model, max_tokens: 900, temperature: 0.3, messages: [
        { role: 'system', content: 'You explain another trader\'s closed perp trade to a beginner. Use only the facts given, invent nothing, and never claim to know the real reason: write "may have" or "probably". Very simple English, short sentences, no jargon without explaining it. Reply with JSON only: {"influence":"what may have influenced the decision, max 45 words","analysis":"what analysis they probably did, max 45 words","result":"why it won or lost, max 45 words","lesson":"one thing to learn, max 30 words"}' },
        { role: 'user', content: JSON.stringify({ coin: c.coin, side: c.dir === 1 ? 'long' : 'short', leverage: c.lev, entry: c.their.entry, exit: c.theirExit || c.exit, heldHours: +((c.closeT - c.openT) / HOUR).toFixed(2), won: c.pnl > 0, bestMovePct: c.an.best, worstMovePct: c.an.worst, chartFacts: c.an }) }] }) });
      ST.aiDay.n++; ST.aiDay.copy++; if (!r.ok) { if ([401, 402, 429].includes(r.status)) return; continue; }
      const j = await r.json(), tx = (((j.choices || [])[0] || {}).message || {}).content || '', mm = tx.match(/\{[\s\S]*\}/), o = mm && JSON.parse(mm[0]); if (o && ['influence', 'analysis', 'result', 'lesson'].every(k => typeof o[k] === 'string' && o[k].length > 10)) c.an = { ...c.an, influence: o.influence.slice(0, 400), analysis: o.analysis.slice(0, 400), result: o.result.slice(0, 400), lesson: o.lesson.slice(0, 300), by: 'ai' };
    } catch (e) { ST.aiDay.fail++; }
  }
}
const copyJson = () => ({ t: now(), traders: Object.fromEntries(Object.entries(ST.copy || {}).filter(([, w]) => !w.gone).map(([id, w]) => [id, { eq: copyEq(w), n: w.n, w: w.w, pnl: w.pnl, skipped: w.skipped, status: w.status, real: w.real || null, lag: w.lagN ? w.lagS / w.lagN : null, closed: w.closed,
  open: Object.values(w.pos).map(p => ({ id: p.id, coin: p.coin, dir: p.dir, lev: p.lev, entry: p.entry, last: p.last, openT: p.openT, qty: p.qty, maxQty: p.maxQty, k: p.k, fees: p.feeIn + (p.feeOut || 0), fund: p.funding + (p.fundPaid || 0), margin: p.margin, upnl: p.realised - p.feeIn + p.funding + p.dir * p.qty * (p.last - p.entry), their: p.their, ev: p.ev || null, prot: p.prot || null, an: p.an })) }])) });

async function runOnce() {
  const T0 = Date.now(), LIMIT = (+process.env.PERPS_BUDGET_MIN || 18) * MIN;
  log(`Perps Shadow brain v${VERSION} — one-shot run · venues ${cfg.venues.join('+')} · TFs ${cfg.timeframes.join(',')}`);
  ensureAccounts(); await rebuildStats();
  const n = await discoverAll(); log('Markets found:', n);
  if (!n) { log('No market reachable — nothing to do this run'); writeStatic(); saveState(); process.exit(0); }
  const cache = loadCache();
  if (cache) for (const [coin, c] of Object.entries(cache.coins)) { const m = M.get(coin); if (m) { Object.assign(m, c); m.ready = false; m.cached = true; if (!m.syncT) m.syncT = cache.t; } }
  let fast = 0, full = 0, left = 0;
  for (const m of [...M.values()].sort((a, b) => b.vol - a.vol)) {
    if (Date.now() - T0 > LIMIT) { left++; continue; }
    try {
      const gap = m.cached ? now() - m.syncT + 5 * MIN : Infinity;
      if (gap <= 6 * HOUR) {                                   // normal case: fetch only the 1m candles we missed and fold them into every timeframe
        m.ready = true;
        const rows = await fetchBars(m.coin, '1m', Math.min(1400, Math.ceil(gap / MIN) + 3));
        for (const b of rows) on1m(m.coin, b);
        fast++;
      } else {                                                 // first run (or a long gap): load full history
        m.ready = false; await loadCoin(m, 0);
        const a1 = m.bars['1m']; if (a1 && a1.length) m.cur1m = a1[a1.length - 1];
        full++;
      }
      m.syncT = now();
    } catch (e) { log('load failed', m.coin, e.message); m.ready = !!(m.cached && m.syncT && m.bars['1m']); if (!m.ready) m.ready = false; left++; }
  }
  log(`Candles: ${fast} caught up, ${full} loaded fresh, ${left} left for the next run`);
  await catchUpTrades(T0 + LIMIT);
  scanAll();
  try { await processCommands(); } catch (e) { log('commands error', e.message); }
  try { await checkManualTrades(); } catch (e) { log('manual trades error', e.message); }
  try { await copyRun(T0 + LIMIT + 2 * MIN); } catch (e) { log('copy trading error', e.message); }
  try { await aiReviewSignals(Math.min(150000, Math.max(20000, LIMIT + 4 * MIN - (Date.now() - T0)))); } catch (e) { log('AI review error', e.message); }
  const ist = new Date(now() + 330 * MIN), weekly = ist.getUTCDay() === 0 && ist.getUTCHours() >= 3 && now() - learn.lastRun > 2 * DAY, first = !learn.lastRun && researchCount >= 300;
  const asked = ST.learnRequested; if (asked) delete ST.learnRequested;
  if (weekly || first || asked) { try { await learnNow(weekly ? 'weekly' : first ? 'first' : 'manual'); } catch (e) { log('learn error', e.message); } }
  if (ST.reviewRequested) { delete ST.reviewRequested; try { await aiReview(); } catch (e) { log('coach error', e.message); } }
  try { await arenaUpdate(); } catch (e) { log('battle error', e.message); }
  try { await dailySummary(); } catch (e) { log('daily summary error', e.message); }
  if (ist.getUTCDay() === 0 && ist.getUTCHours() >= 9 && now() - (learn.lastWeekly || 0) > 6 * DAY) {
    learn.lastWeekly = now(); saveLearn(); const r = weeklyReview(); if (r) await tgSend('📋 Weekly review\n\n' + r.text).catch(() => {});
  }
  try { for (const f of fs.readdirSync(REC_DIR)) { const d = Date.parse(f.replace(/^\D+-/, '').slice(0, 10)); if (d && now() - d > 90 * DAY) fs.unlinkSync(path.join(REC_DIR, f)); } } catch (e) {}
  writeStatic(); saveState(); saveCache();
  log(`Done in ${Math.round((Date.now() - T0) / 1000)}s · ${Object.values(ST.accounts).map(a => a.id + ' $' + equityOf(a).toFixed(0)).join(' · ')}`);
  process.exit(0);
}

(ONCE ? runOnce() : main()).catch(e => { console.error(e); process.exit(1); });
