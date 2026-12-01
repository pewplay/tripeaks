// ================================================================
//  TRIPEAKS — PewPlay
//  @bg #1b3a5a
//  @accent #ff8a3d
//  @files art.js cards.js
//  Tre picchi di carte: togli quelle di un valore sopra o sotto la
//  carta scoperta. Catene di mosse = punti crescenti.
// ================================================================
(function () {
  'use strict';
  const { clamp, sfx, store, lerp, easeInOut } = PP;
  const A = PP.art, C = window.Cards;

  const GAME_ID = 'tripeaks';
  const LEVELS = [
    { label: 'Easy', desc: 'Kings and Aces connect, next card shown', wrap: true, peek: true },
    { label: 'Classic', desc: 'Kings and Aces connect', wrap: true, peek: false },
    { label: 'Hard', desc: 'No wrap from King to Ace', wrap: false, peek: false },
  ];
  const FELT = '#1e4a6e', BACK = '#2a3f8f';
  // posizioni in unità di mezza carta: [riga, x]
  const SLOTS = [];
  [1.5, 4.5, 7.5].forEach(x => SLOTS.push([0, x]));
  [1, 2, 4, 5, 7, 8].forEach(x => SLOTS.push([1, x]));
  for (let i = 0; i < 9; i++) SLOTS.push([2, 0.5 + i]);
  for (let i = 0; i < 10; i++) SLOTS.push([3, i]);
  // chi copre chi: carte della riga sotto a ±0.5
  const COVER = SLOTS.map(([r, x]) => SLOTS.map(([r2, x2], j) => (r2 === r + 1 && Math.abs(x2 - x) === 0.5 ? j : -1)).filter(j => j >= 0));

  let level = 1;
  let tab, up, stock, waste, score, chain, bestChain, time, won, over, history, flying, gameNo;
  let geo = {}, btns = {};

  function rng(seed) { let s = seed >>> 0; return () => { s = (s + 0x6D2B79F5) >>> 0; let t = Math.imul(s ^ (s >>> 15), 1 | s); t ^= t + Math.imul(t ^ (t >>> 7), 61 | t); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }
  function start(n) {
    gameNo = n || PP.randInt(1, 99999);
    const r = rng(gameNo * 40503 + 7);
    const deck = [];
    for (let s = 0; s < 4; s++) for (let k = 1; k <= 13; k++) deck.push({ r: k, s });
    for (let i = deck.length - 1; i > 0; i--) { const j = Math.floor(r() * (i + 1)); [deck[i], deck[j]] = [deck[j], deck[i]]; }
    tab = deck.slice(0, 28);
    up = tab.map((_, i) => SLOTS[i][0] === 3);
    stock = deck.slice(28);
    waste = [stock.pop()];
    score = 0; chain = 0; bestChain = 0; time = 0; won = false; over = false;
    history = []; flying = [];
    store.set('played', store.get('played', 0) + 1);
  }

  const free = i => tab[i] && COVER[i].every(j => !tab[j]);
  const fits = (a, b) => { const d = Math.abs(a.r - b.r); return d === 1 || (LEVELS[level].wrap && d === 12); };
  const left = () => tab.filter(Boolean).length;
  const top = () => waste[waste.length - 1];
  const playable = () => tab.map((c, i) => i).filter(i => free(i) && fits(tab[i], top()));

  function snapshot() { return { tab: tab.slice(), up: up.slice(), stock: stock.slice(), waste: waste.slice(), score, chain }; }
  function undo() {
    const s = history.pop(); if (!s || won) return;
    ({ tab, up, stock, waste, score, chain } = s);
    flying = []; over = false;
    sfx.tone(420, 0.08, 'sine', 0.08, 300);
  }

  function play(i) {
    history.push(snapshot());
    const card = tab[i], p = posOf(i);
    tab[i] = null;
    waste.push(card);
    flying.push({ card, x: p.x, y: p.y, tx: geo.waste.x, ty: geo.waste.y, t: 0, toWaste: true });
    chain++; bestChain = Math.max(bestChain, chain);
    const gain = chain * 10;
    score += gain;
    PP.floatText(chain > 1 ? `+${gain}  ×${chain}` : `+${gain}`, p.x + geo.cw / 2, p.y, chain > 4 ? '#ffd166' : '#fff', 16 + Math.min(10, chain));
    sfx.tone(440 * Math.pow(1.06, Math.min(chain, 18)), 0.07, 'triangle', 0.1);
    // scopri le carte liberate
    for (let j = 0; j < 28; j++) if (tab[j] && !up[j] && free(j)) { up[j] = true; }
    // picco conquistato
    if (i < 3) { score += 250; PP.floatText('Peak +250', p.x + geo.cw / 2, p.y - 26, '#ffd166', 20); sfx.tone(990, 0.1, 'sine', 0.1); }
    if (!left()) win();
  }
  function draw1() {
    if (!stock.length) { sfx.tone(160, 0.08, 'square', 0.05); return; }
    history.push(snapshot());
    const card = stock.pop();
    waste.push(card);
    flying.push({ card, x: geo.stock.x, y: geo.stock.y, tx: geo.waste.x, ty: geo.waste.y, t: 0, toWaste: true, flip: true });
    chain = 0;
    sfx.tone(320, 0.04, 'triangle', 0.07);
  }

  function win() {
    won = true;
    score += 500 + stock.length * 50;
    finish(true);
  }
  function finish(ok) {
    const st = store.get('stats', {}), k = 'l' + level, cur = st[k] || { wins: 0, best: 0, chain: 0 };
    const rec = score > cur.best;
    if (ok) cur.wins++;
    cur.best = Math.max(cur.best, score); cur.chain = Math.max(cur.chain || 0, bestChain);
    st[k] = cur; store.set('stats', st);
    if (ok) { sfx.win(); PP.burst(PP.W / 2, PP.H * 0.3, ['#ff8a3d', '#fff', '#ffd166', '#6ad0ff'], 80, 480, 5, 1.6, 300); }
    PP.game.overDelay = ok ? 1400 : 900;
    PP.result({ title: ok ? 'All peaks cleared!' : 'Out of cards', score, record: rec && score > 0, best: cur.best,
      stats: [{ label: 'Longest chain', value: bestChain }, ok ? { label: 'Cards saved', value: stock.length } : { label: 'Cards left', value: left() }],
      buttons: [{ label: 'Same deal', onClick: () => { PP.hideMenu(); PP.state = 'playing'; PP.clearFx(); start(gameNo); } }] });
  }

  // ── GEOMETRIA ───────────────────────────────────
  function layout() {
    const W = PP.W, H = PP.H, top = 58, pad = 10;
    // in verticale le carte si sovrappongono un po' di lato (l'indice resta visibile)
    const k = W / H < 0.85 ? 0.74 : 1.04, ov = W / H < 0.85 ? 0.58 : 0.5;
    const cw = Math.min((W - pad * 2) / (9 * k + 1), (H - top - pad - 30) / (1.4 * (1 + 3 * ov) + 1.4 * 1.25), 100);
    const ch = cw * 1.4, unit = cw * k;
    const tw = 9 * unit + cw, th = ch + 3 * ch * ov;
    const total = th + ch * 1.35;
    const y0 = top + Math.max(4, (H - top - pad - total) / 2), x0 = (W - tw) / 2;
    const by = y0 + th + ch * 0.32;
    geo = { cw, ch, unit, ov, x0, y0, stock: { x: W / 2 - cw * 1.4, y: by }, waste: { x: W / 2 + cw * 0.3, y: by } };
  }
  const posOf = i => ({ x: geo.x0 + SLOTS[i][1] * geo.unit, y: geo.y0 + SLOTS[i][0] * geo.ch * geo.ov });

  // ── DISEGNO ─────────────────────────────────────
  function mountains(ctx, W, H) {
    // tre profili di montagna appena accennati nel panno
    ctx.save();
    ctx.globalAlpha = 0.08; ctx.fillStyle = '#fff';
    const base = geo.y0 + geo.ch * (1 + 3 * geo.ov) + 4;
    for (const k of [0, 1, 2]) {
      const cx = geo.x0 + (1.5 + 3 * k) * geo.unit + geo.cw / 2;
      ctx.beginPath(); ctx.moveTo(cx - geo.unit * 2.4, base); ctx.lineTo(cx, geo.y0 - geo.ch * 0.3); ctx.lineTo(cx + geo.unit * 2.4, base); ctx.closePath(); ctx.fill();
    }
    ctx.restore();
  }
  function draw(ctx, W, H) {
    layout();
    A.table(ctx, W, H, FELT);
    if (!tab) { A.grain(ctx, W, H, 0.05); return; }
    mountains(ctx, W, H);
    const { cw, ch } = geo;
    const playing = PP.state === 'playing' && !won && !over;
    const hints = playing && !flying.length ? playable() : [];
    for (let i = 0; i < 28; i++) {
      const c = tab[i]; if (!c) continue;
      const p = posOf(i);
      if (!up[i]) C.back(ctx, p.x, p.y, cw, ch, BACK);
      else C.face(ctx, p.x, p.y, cw, ch, c, null, playing && !free(i) ? 0.12 : 0);
    }
    // mazzo
    const sp = geo.stock;
    if (stock.length) {
      const n = Math.min(5, Math.ceil(stock.length / 5));
      for (let k = n - 1; k >= 0; k--) C.back(ctx, sp.x - k * 1.6, sp.y - k * 1.6, cw, ch, BACK);
      if (LEVELS[level].peek) { ctx.save(); ctx.globalAlpha = 0.9; C.face(ctx, sp.x - cw * 0.62, sp.y + ch * 0.2, cw * 0.5, ch * 0.5, stock[stock.length - 1]); ctx.restore(); }
    } else C.slot(ctx, sp.x, sp.y, cw, ch, '');
    PP.text(`${stock.length}`, sp.x + cw / 2, sp.y + ch + 12, Math.max(10, cw * 0.17), 'rgba(255,255,255,.62)', 'center', 700);
    // scarti
    const wp = geo.waste, fw = flying.filter(f => f.toWaste).length, shown = waste.length - fw;
    if (shown > 1) C.face(ctx, wp.x - 2, wp.y - 1, cw, ch, waste[shown - 2]);
    if (shown > 0) C.face(ctx, wp.x, wp.y, cw, ch, waste[shown - 1]);
    // catena
    if (chain > 1) {
      const x = wp.x + cw + 14, y = wp.y + ch / 2;
      PP.text(`×${chain}`, x, y - 6, 24 + Math.min(14, chain), chain > 4 ? '#ffd166' : '#fff', 'left', 900);
      PP.text('chain', x, y + 16, 11, 'rgba(255,255,255,.6)', 'left', 700);
    }
    for (const f of flying) {
      const t = easeInOut(clamp(f.t, 0, 1));
      const x = lerp(f.x, f.tx, t), y = lerp(f.y, f.ty, t) - Math.sin(t * Math.PI) * 30;
      ctx.save(); ctx.translate(x + cw / 2, y + ch / 2);
      if (f.flip) { const k = Math.abs(Math.cos(t * Math.PI)); ctx.scale(Math.max(0.05, k), 1); if (t < 0.5) C.back(ctx, -cw / 2, -ch / 2, cw, ch, BACK); else C.face(ctx, -cw / 2, -ch / 2, cw, ch, f.card); }
      else C.face(ctx, -cw / 2, -ch / 2, cw, ch, f.card);
      ctx.restore();
    }
    PP.drawFx();
    PP.text(`${score}`, 14, 24, 22, '#fff', 'left', 850);
    PP.text(`${LEVELS[level].label} · ${fmt(time)} · ${left()} left`, 14, 45, 11.5, 'rgba(255,255,255,.7)', 'left', 650);
    let bx = W - 110 - 72;
    if (bx < 160) bx = W / 2 - 20;
    btns.undo = A.button(ctx, bx, 9, 72, 38, 'Undo', { disabled: !history.length || won });
    // nessuna mossa: invita a pescare
    if (playing && !hints.length && stock.length && !flying.length && Math.sin(PP.time * 4) > 0) {
      ctx.save(); ctx.strokeStyle = '#ffd166'; ctx.lineWidth = 3; ctx.beginPath(); ctx.roundRect(sp.x - 3, sp.y - 3, cw + 6, ch + 6, cw * 0.1); ctx.stroke(); ctx.restore();
    }
    A.grain(ctx, W, H, 0.045);
  }
  const fmt = s => `${Math.floor(s / 60)}:${String(Math.floor(s % 60)).padStart(2, '0')}`;

  // ── INPUT ───────────────────────────────────────
  const inCard = (p, q) => p.x >= q.x && p.x <= q.x + geo.cw && p.y >= q.y && p.y <= q.y + geo.ch;
  function pointerDown(p) {
    if (won || over) return;
    if (A.hit(p, btns.undo)) return undo();
    if (inCard(p, geo.stock)) return draw1();
    for (let i = 27; i >= 0; i--) {
      if (!tab[i] || !inCard(p, posOf(i))) continue;
      if (!free(i)) return;
      if (fits(tab[i], top())) return play(i);
      const q = posOf(i);
      PP.floatText('Needs ±1', q.x + geo.cw / 2, q.y - 4, '#ffb3b3', 13);
      sfx.tone(170, 0.06, 'square', 0.05);
      return;
    }
  }
  function keyDown(code) {
    if (code === 'KeyZ' || code === 'Backspace') undo();
    else if (code === 'Space' || code === 'KeyD') draw1();
  }
  function update(dt) {
    if (!won && !over) time += dt;
    for (const f of flying) f.t += dt * 4.2;
    flying = flying.filter(f => f.t < 1);
    if (!won && !over && !flying.length && !stock.length && !playable().length) { over = true; finish(false); }
  }

  function demo(n) {
    start([0, 2024, 777, 31337][n]);
    const steps = [0, 14, 24, 6][n];
    for (let k = 0; k < steps; k++) { const pl = playable(); if (pl.length) play(pl[pl.length - 1]); else draw1(); }
    flying = []; PP.clearFx(); time = [0, 64, 150, 22][n];
  }

  function icon(c, S) {
    A.table(c, S, S, FELT, { vignette: 0.6 });
    const w = S * 0.19, h = w * 1.4;
    for (const k of [-1, 0, 1]) {
      const cx = S / 2 + k * S * 0.29 - w / 2;
      C.back(c, cx - w * 0.3, S * 0.4, w, h, BACK);
      C.back(c, cx + w * 0.3, S * 0.4, w, h, BACK);
      C.face(c, cx, S * 0.2, w, h, { r: [13, 1, 12][k + 1], s: [1, 0, 2][k + 1] });
    }
    C.face(c, S * 0.4, S * 0.62, w * 1.1, h * 1.1, { r: 7, s: 3 });
  }

  PP.run({
    id: GAME_ID,
    title: 'TriPeaks',
    intro: 'Clear three peaks of cards by playing one higher or one lower than the open card.\nLong chains score big.',
    stats: () => {
      const cur = (store.get('stats', {})['l' + level]) || { wins: 0, best: 0, chain: 0 };
      return [{ label: 'Best', value: cur.best, hi: true }, { label: 'Wins', value: cur.wins }, { label: 'Best chain', value: cur.chain || 0 }];
    },
    choices: () => [{ label: 'Difficulty', style: 'cards', value: level, options: LEVELS, onChange: i => { level = i; store.set('level', i); PP.showMain(); } }],
    pauseText: () => `Game #${gameNo} · ${score} points`,
    init() { level = store.get('level', 1); },
    start: () => start(), update, draw, pointerDown, keyDown, demo, icon,
  });
})();
