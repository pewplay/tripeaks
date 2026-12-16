// ================================================================
//  TRIPEAKS — PewPlay, alba alpina: pannello modalità alto-sinistra,
//  punteggio grande alto-centro con barra picchi, fullscreen rosso +
//  pausa/suono alto-destra (anche in menu), barra azioni crema in basso.
//  Carte toccate direttamente (anche il mazzo): niente pulsanti touch.
//  Mantenuti: tre picchi di 28 carte (riga bassa scoperta), si
//  gioca una carta scoperta di un valore sopra o sotto la carta
//  aperta, livelli Easy (Re-Asso collegati + prossima carta
//  visibile) / Classic (Re-Asso collegati) / Hard (niente
//  collegamento Re-Asso), punteggio originale (catena n x 10,
//  cima di un picco +250, vittoria 500 + 50 per carta rimasta
//  nel mazzo), mano numerata con seme (stesso numero = stessa
//  mano, seme originale), undo illimitato anche delle pescate,
//  carte da codice (cards.js invariato), picchi incisi nel
//  panno, chiavi vecchie tripeaks:level/played/stats/muted con
//  gli stessi formati (stats {l0|l1|l2: {wins, best, chain}}).
//  Nuovi: guscio pp-start/pp-panel, tema chiaro/scuro, Continue
//  con salvataggio automatico, rigioca mano per numero dalla
//  schermata iniziale, Hint che cerca la catena più lunga tra
//  le carte scoperte (senza guardare quelle coperte), tastiera
//  completa, mosse invalide spiegate, pausa vera.
//  Fix: undo ripristina anche la catena migliore (prima restava
//  quella annullata e finiva nelle statistiche); undo dopo la
//  sconfitta non conta due volte la partita nelle statistiche.
// ================================================================
(function () {
  'use strict';
  var C = window.Cards;
  var $ = function (id) { return document.getElementById(id); };
  var canvas = $('game'), ctx = canvas.getContext('2d');
  var startEl = $('start'), overlayEl = $('overlay'), hudEl = $('hud-mode'),
      scoreEl = $('scoreboard'), barEl = $('bar'), msgEl = $('msg'), srEl = $('sr-status'),
      btnPause = $('btn-pause'), btnFs = $('btn-fullscreen');
  var reduced = window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches;

  var LEVELS = [
    { label: 'Easy', desc: 'Kings and Aces connect, next card shown', wrap: true, peek: true },
    { label: 'Classic', desc: 'Kings and Aces connect', wrap: true, peek: false },
    { label: 'Hard', desc: 'No wrap from King to Ace', wrap: false, peek: false }
  ];
  var BACK = '#2a3f8f';
  // posizioni in unità di mezza carta: [riga, x] (originali)
  var SLOTS = [];
  [1.5, 4.5, 7.5].forEach(function (x) { SLOTS.push([0, x]); });
  [1, 2, 4, 5, 7, 8].forEach(function (x) { SLOTS.push([1, x]); });
  for (var si = 0; si < 9; si++) SLOTS.push([2, 0.5 + si]);
  for (var sj = 0; sj < 10; sj++) SLOTS.push([3, sj]);
  // chi copre chi: carte della riga sotto a ±0.5 (originale)
  var COVER = SLOTS.map(function (s) {
    return SLOTS.map(function (s2, j) {
      return (s2[0] === s[0] + 1 && Math.abs(s2[1] - s[1]) === 0.5) ? j : -1;
    }).filter(function (j) { return j >= 0; });
  });

  // ── salvataggi (prefisso gioco; vecchie chiavi intatte) ──
  var store = {
    get: function (k, fb) {
      try { var v = localStorage.getItem('tripeaks:' + k); return v === null ? fb : JSON.parse(v); }
      catch (e) { return fb; }
    },
    set: function (k, v) { try { localStorage.setItem('tripeaks:' + k, JSON.stringify(v)); } catch (e) { /* pieno */ } },
    del: function (k) { try { localStorage.removeItem('tripeaks:' + k); } catch (e) { /* ok */ } }
  };
  var muted = !!store.get('muted', false);

  // ── audio da codice ──
  var ac = null;
  function tone(freq, dur, type, vol, slideTo) {
    if (muted) return;
    try {
      if (!ac) ac = new (window.AudioContext || window.webkitAudioContext)();
      if (ac.state === 'suspended') ac.resume();
      var o = ac.createOscillator(), g = ac.createGain(), t = ac.currentTime;
      o.type = type || 'sine'; o.frequency.setValueAtTime(freq, t);
      if (slideTo) o.frequency.exponentialRampToValueAtTime(slideTo, t + dur);
      g.gain.setValueAtTime(vol || 0.08, t);
      g.gain.exponentialRampToValueAtTime(0.0001, t + dur);
      o.connect(g); g.connect(ac.destination); o.start(t); o.stop(t + dur);
    } catch (e) { /* niente audio */ }
  }
  function winSound() { [523, 659, 784, 1047].forEach(function (f, i) { setTimeout(function () { tone(f, 0.22, 'triangle', 0.1); }, i * 120); }); }

  // ── stato ──
  var level = 1;
  var tab, up, stock, waste, score, chain, bestChain, time, history, gameNo;
  var winCounted = false;
  var state = 'menu'; // menu | playing | paused | over
  var overKind = null; // win | lose
  var hintMark = null, flying = [], particles = [], floats = [];
  var geo = { cw: 60, ch: 84, unit: 62, ov: 0.5, x0: 8, y0: 70, stock: { x: 0, y: 0 }, waste: { x: 0, y: 0 } };
  var W = 0, H = 0;
  var msgTimer = 0, cursorIdx = 0, kbActive = false;
  var suppressSave = false, loseAt = 0;

  var SUITS = ['spades', 'hearts', 'diamonds', 'clubs'];
  var RANKS = ['', 'Ace', '2', '3', '4', '5', '6', '7', '8', '9', '10', 'Jack', 'Queen', 'King'];
  var cardName = function (c) { return RANKS[c.r] + ' of ' + SUITS[c.s]; };
  var fmt = function (s) { return Math.floor(s / 60) + ':' + String(Math.floor(s % 60)).padStart(2, '0'); };
  var clamp = function (v, a, b) { return Math.max(a, Math.min(b, v)); };

  // ── mano numerata (seme originale: stesso numero, stessa mano) ──
  function rng(seed) {
    var s = seed >>> 0;
    return function () {
      s = (s + 0x6D2B79F5) >>> 0;
      var t = Math.imul(s ^ (s >>> 15), 1 | s);
      t ^= t + Math.imul(t ^ (t >>> 7), 61 | t);
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }
  function deal(n) {
    gameNo = n;
    var r = rng(n * 40503 + 7), deck = [], s, k;
    for (s = 0; s < 4; s++) for (k = 1; k <= 13; k++) deck.push({ r: k, s: s });
    for (var i = deck.length - 1; i > 0; i--) {
      var j = Math.floor(r() * (i + 1)), t = deck[i]; deck[i] = deck[j]; deck[j] = t;
    }
    tab = deck.slice(0, 28);
    up = tab.map(function (_, i2) { return SLOTS[i2][0] === 3; });
    stock = deck.slice(28);
    waste = [stock.pop()];
  }

  // ── regole (originali) ──
  var free = function (i) { return !!tab[i] && COVER[i].every(function (j) { return !tab[j]; }); };
  var fitsRank = function (a, b) {
    var d = Math.abs(a - b);
    return d === 1 || (LEVELS[level].wrap && d === 12);
  };
  var left = function () { return tab.filter(Boolean).length; };
  var top = function () { return waste[waste.length - 1]; };
  var playable = function () {
    var out = [];
    for (var i = 0; i < 28; i++) if (tab[i] && up[i] && free(i) && fitsRank(tab[i].r, top().r)) out.push(i);
    return out;
  };
  var freeUp = function () {
    var out = [];
    for (var i = 0; i < 28; i++) if (tab[i] && up[i] && free(i)) out.push(i);
    return out;
  };
  // valori che possono andare sulla carta aperta
  function neededRanks(r) {
    var out = [];
    if (r > 1) out.push(r - 1); else if (LEVELS[level].wrap) out.push(13);
    if (r < 13) out.push(r + 1); else if (LEVELS[level].wrap) out.push(1);
    return out;
  }
  var neededText = function (r) {
    return neededRanks(r).map(function (k) { return RANKS[k] + (k > 1 && k < 11 ? '' : 's'); }).join(' or ');
  };

  // Hint: catena più lunga giocabile con le sole carte scoperte
  // (le coperte non vengono guardate: scoprirle vale come bonus,
  // ma la loro carta resta ignota finché non si gira).
  function bestChainMove() {
    var known = up.slice();
    var memo = {};
    function dfs(mask, wasteRank) {
      var key = mask + ':' + wasteRank;
      if (memo[key]) return memo[key];
      var best = { len: 0, unc: 0, move: -1, path: [] };
      for (var i = 0; i < 28; i++) {
        if (!(mask & (1 << i)) || !known[i] || !tab[i]) continue;
        var blocked = COVER[i].some(function (j) { return !!(mask & (1 << j)); });
        if (blocked || !fitsRank(tab[i].r, wasteRank)) continue;
        var nmask = mask & ~(1 << i);
        var sub = dfs(nmask, tab[i].r);
        var unc = 0;
        for (var j = 0; j < 28; j++) {
          if ((nmask & (1 << j)) && !known[j] && COVER[j].indexOf(i) >= 0 &&
              COVER[j].every(function (k) { return !(nmask & (1 << k)); })) unc++;
        }
        var cand = { len: 1 + sub.len, unc: unc + sub.unc, move: i, path: [i].concat(sub.path) };
        if (cand.len > best.len ||
            (cand.len === best.len && cand.unc > best.unc) ||
            (cand.len === best.len && cand.unc === best.unc && (best.move < 0 || cand.move < best.move))) {
          best = cand;
        }
      }
      memo[key] = best;
      return best;
    }
    var mask = 0;
    for (var i = 0; i < 28; i++) if (tab[i]) mask |= (1 << i);
    return dfs(mask, top().r);
  }

  function snapshot() {
    return {
      tab: tab.slice(), up: up.slice(), stock: stock.slice(), waste: waste.slice(),
      score: score, chain: chain, bestChain: bestChain
    };
  }
  function freshGame(newLevel, n, countPlayed) {
    level = newLevel;
    store.set('level', level);
    deal(n || (1 + Math.floor(Math.random() * 99999)));
    score = 0; chain = 0; bestChain = 0; time = 0;
    history = []; hintMark = null; flying = []; particles = []; floats = [];
    overKind = null; loseAt = 0; winCounted = false;
    if (countPlayed) store.set('played', store.get('played', 0) + 1);
    enterGame();
    save();
    announce(LEVELS[level].label + ', deal ' + gameNo + '. 28 cards in the peaks, ' +
      stock.length + ' in the deck. The open card is the ' + cardName(top()) + '.');
    checkEnd();
  }
  function enterGame() {
    state = 'playing';
    startEl.classList.add('hidden'); overlayEl.classList.add('hidden');
    hudEl.classList.remove('hidden'); scoreEl.classList.remove('hidden'); btnPause.classList.remove('hidden'); barEl.classList.remove('hidden');
    cursorIdx = 0; kbActive = false;
    layout(); updateHud();
  }

  // ── salvataggio automatico / Continue ──
  var pack = function (c) { return c ? [c.r, c.s] : null; };
  var packPile = function (p) { return p.map(pack); };
  function packSnap(s) {
    return {
      tab: packPile(s.tab), up: s.up.slice(), stock: packPile(s.stock), waste: packPile(s.waste),
      score: s.score, chain: s.chain, bestChain: s.bestChain
    };
  }
  function save() {
    if (suppressSave || !tab || state === 'menu' || overKind) return;
    store.set('save', {
      level: level, gameNo: gameNo, score: score, chain: chain, bestChain: bestChain,
      time: Math.floor(time), winCounted: winCounted,
      tab: packPile(tab), up: up.slice(), stock: packPile(stock), waste: packPile(waste),
      history: history.slice(-300).map(packSnap)
    });
  }
  function loadSave() {
    var sv = store.get('save', null);
    if (!sv || !sv.tab || sv.tab.length !== 28 || !sv.up || !sv.stock || !sv.waste || !sv.waste.length) return null;
    return sv;
  }
  function continueGame() {
    var sv = loadSave(); if (!sv) return;
    var un = function (a) { return a ? { r: a[0], s: a[1] } : null; };
    var unPile = function (p) { return p.map(un); };
    var unSnap = function (s) {
      return {
        tab: unPile(s.tab), up: s.up.slice(), stock: unPile(s.stock), waste: unPile(s.waste),
        score: s.score, chain: s.chain, bestChain: s.bestChain || 0
      };
    };
    level = clamp(sv.level || 0, 0, 2); gameNo = sv.gameNo || 1;
    score = sv.score || 0; chain = sv.chain || 0; bestChain = sv.bestChain || 0;
    time = sv.time || 0; winCounted = !!sv.winCounted;
    tab = unPile(sv.tab); up = sv.up.slice(); stock = unPile(sv.stock); waste = unPile(sv.waste);
    history = (sv.history || []).map(unSnap);
    hintMark = null; flying = []; particles = []; floats = [];
    overKind = null; loseAt = 0;
    enterGame();
    save();
    announce('Continued ' + LEVELS[level].label + ', deal ' + gameNo + ': ' + left() +
      ' cards left, ' + score + ' points. The open card is the ' + cardName(top()) + '.');
    checkEnd();
  }

  // ── mosse ──
  function afterMove(verb) {
    hintMark = null;
    updateHud(); save();
    if (left() === 0) { win(); return; }
    announce(verb + ' ' + left() + ' cards left, ' + score + ' points.');
    checkEnd();
  }
  function checkEnd() {
    if (state === 'playing' && !overKind && left() > 0 && !stock.length && !playable().length) {
      loseAt = performance.now() + (reduced ? 60 : 750);
    }
  }
  function play(i) {
    if (state !== 'playing' || overKind) return false;
    history.push(snapshot());
    var card = tab[i], p = posOf(i);
    tab[i] = null;
    waste.push(card);
    if (!reduced) flying.push({ card: card, x: p.x, y: p.y, tx: geo.waste.x, ty: geo.waste.y, t: 0, toWaste: true });
    chain++; bestChain = Math.max(bestChain, chain);
    var gain = chain * 10;
    score += gain;
    if (!reduced) floats.push({
      text: chain > 1 ? '+' + gain + '  ×' + chain : '+' + gain,
      x: p.x + geo.cw / 2, y: p.y, t: 0, col: chain > 4 ? '#ffd166' : '#ffffff'
    });
    tone(440 * Math.pow(1.06, Math.min(chain, 18)), 0.07, 'triangle', 0.1);
    var flipped = [];
    for (var j = 0; j < 28; j++) {
      if (tab[j] && !up[j] && free(j)) { up[j] = true; flipped.push(cardName(tab[j])); }
    }
    var peak = i < 3;
    if (peak) {
      score += 250;
      if (!reduced) floats.push({ text: 'Peak +250', x: p.x + geo.cw / 2, y: p.y - 26, t: 0, col: '#ffd166' });
      tone(990, 0.1, 'sine', 0.1);
    }
    afterMove('Played the ' + cardName(card) + ' for ' + gain + ' points' +
      (chain > 1 ? ', chain of ' + chain : '') + (peak ? ', summit bonus 250' : '') +
      (flipped.length ? '. Turned up the ' + flipped.join(' and the ') + '.' : '.'));
    return true;
  }
  function draw1() {
    if (state !== 'playing' || overKind) return false;
    if (!stock.length) {
      tone(160, 0.08, 'square', 0.05);
      showMsg('The deck is empty. ' + (playable().length
        ? 'Play a ' + neededText(top().r) + ' on the ' + cardName(top()) + '.'
        : 'No card fits the ' + cardName(top()) + '.'));
      return false;
    }
    history.push(snapshot());
    var card = stock.pop();
    waste.push(card);
    if (!reduced) flying.push({
      card: card, x: geo.stock.x, y: geo.stock.y, tx: geo.waste.x, ty: geo.waste.y,
      t: 0, flip: true, toWaste: true
    });
    chain = 0;
    tone(320, 0.04, 'triangle', 0.07);
    afterMove('Drew the ' + cardName(card) + '. ' + stock.length + ' left in the deck.');
    return true;
  }
  function undo() {
    if (state !== 'playing' && state !== 'over') return;
    if (overKind === 'win') { showMsg('All peaks are cleared — start a new deal.'); return; }
    var s = history.pop();
    if (!s) { showMsg('Nothing to undo yet.'); return; }
    tab = s.tab; up = s.up; stock = s.stock; waste = s.waste;
    score = s.score; chain = s.chain; bestChain = s.bestChain;
    hintMark = null; flying = []; overKind = null; loseAt = 0;
    if (state === 'over') enterGame();
    tone(420, 0.08, 'sine', 0.08, 300);
    updateHud(); save();
    announce('Move undone. ' + left() + ' cards left, ' + score + ' points, ' +
      stock.length + ' in the deck. The open card is the ' + cardName(top()) + '.');
  }
  function recordStats(ok) {
    var st = store.get('stats', {}), k = 'l' + level;
    var cur = st[k] || { wins: 0, best: 0, chain: 0 };
    var rec = score > cur.best;
    if (ok && !winCounted) { cur.wins++; winCounted = true; }
    cur.best = Math.max(cur.best, score);
    cur.chain = Math.max(cur.chain || 0, bestChain);
    st[k] = cur; store.set('stats', st);
    return { cur: cur, rec: rec };
  }
  function win() {
    overKind = 'win'; state = 'over';
    var bonus = 500 + stock.length * 50;
    score += bonus;
    var rs = recordStats(true);
    store.del('save');
    winSound(); burst();
    updateHud();
    setTimeout(function () {
      showPanel(rs.rec && rs.cur.wins > 1 ? 'New best score!' : 'All peaks cleared!',
        'TriPeaks',
        'Score: ' + score + ' points (clearing bonus +' + bonus + ').\n' +
        LEVELS[level].label + ' · Deal #' + gameNo + ' · Time ' + fmt(time) +
        ' · Longest chain ' + bestChain + ' · Cards saved ' + stock.length +
        ' · Wins ' + rs.cur.wins + ' · Best ' + rs.cur.best,
        'New deal', function () { freshGame(level, null, true); },
        'Same deal', function () { freshGame(level, gameNo, true); },
        null, null);
    }, reduced ? 60 : 1100);
    announce('All peaks cleared! Score ' + score + ' points.');
  }
  function lose() {
    if (overKind) return;
    overKind = 'lose'; state = 'over'; loseAt = 0;
    var rs = recordStats(false);
    store.del('save');
    tone(330, 0.25, 'triangle', 0.08, 220);
    updateHud();
    setTimeout(function () {
      showPanel('Out of cards', 'TriPeaks',
        'The deck is empty and no uncovered card is one rank from the ' +
        cardName(top()) + '.\n' +
        left() + ' cards left · Score ' + score + ' · ' + LEVELS[level].label +
        ' · Deal #' + gameNo + ' · Time ' + fmt(time) +
        ' · Longest chain ' + bestChain + (rs.cur.best ? ' · Best ' + rs.cur.best : ''),
        'New deal', function () { freshGame(level, null, true); },
        'Same deal', function () { freshGame(level, gameNo, true); },
        history.length ? 'Undo move' : null, function () { undo(); });
    }, reduced ? 60 : 500);
    announce('Out of cards. ' + left() + ' cards left, score ' + score + '.');
  }
  function burst() {
    if (reduced) return;
    for (var i = 0; i < 80; i++) particles.push({
      x: W / 2, y: H * 0.35, vx: (Math.random() - 0.5) * 560, vy: -Math.random() * 460 - 60,
      life: 1.3 + Math.random(), col: ['#ff8a3d', '#ffffff', '#ffd166', '#6ad0ff'][i % 4]
    });
  }
  function showHint() {
    if (state !== 'playing' || overKind) return;
    var bc = bestChainMove();
    var text;
    if (bc.move >= 0) {
      hintMark = { path: bc.path, until: performance.now() + 5000 };
      text = 'Hint: play the ' + cardName(tab[bc.move]) + ' on the ' + cardName(top()) +
        (bc.len > 1 ? ' — it starts a chain of ' + bc.len + ' face-up cards' : ' — the only card that fits') +
        (bc.unc ? ' and turns up ' + bc.unc + (bc.unc === 1 ? ' new card.' : ' new cards.') : '.');
    } else if (stock.length) {
      hintMark = { draw: true, until: performance.now() + 5000 };
      text = 'Hint: nothing fits the ' + cardName(top()) + ' (you need ' +
        neededText(top().r) + '). Draw from the deck (' + stock.length + ' left)';
      if (LEVELS[level].peek) {
        var nxt = stock[stock.length - 1];
        var fitsNext = freeUp().filter(function (i) { return fitsRank(tab[i].r, nxt.r); }).length;
        text += ' — the next card is the ' + cardName(nxt) +
          (fitsNext ? ', and ' + fitsNext + (fitsNext === 1 ? ' card' : ' cards') + ' will fit on it.' : ', and nothing will fit on it either.');
      } else text += '.';
    } else {
      text = 'Hint: no moves left.';
    }
    showMsg(text); announce(text);
    tone(880, 0.07, 'sine', 0.06);
  }

  // ── geometria (originale, con spazio per HUD e barra azioni) ──
  function layout() {
    var topPad = W <= 640 ? 152 : H <= 520 ? 86 : 116, bottomPad = H <= 520 ? 78 : 94, pad = 10;
    var portrait = W / H < 0.85;
    var k = portrait ? 0.74 : 1.04, ov = portrait ? 0.58 : 0.5;
    var cw = Math.min(
      (W - pad * 2) / (9 * k + 1),
      (H - topPad - bottomPad - 18) / (1.4 * (1 + 3 * ov + 1.32)),
      100);
    cw = Math.max(28, cw);
    var ch = cw * 1.4, unit = cw * k;
    var tw = 9 * unit + cw, th = ch + 3 * ch * ov;
    var total = th + ch * 1.32 + 18;
    var y0 = topPad + Math.max(4, (H - topPad - bottomPad - total) / 2);
    var x0 = (W - tw) / 2;
    var by = y0 + th + ch * 0.32;
    geo = {
      cw: cw, ch: ch, unit: unit, ov: ov, x0: x0, y0: y0,
      stock: { x: W / 2 - cw * 1.4, y: by }, waste: { x: W / 2 + cw * 0.3, y: by }
    };
  }
  var posOf = function (i) {
    return { x: geo.x0 + SLOTS[i][1] * geo.unit, y: geo.y0 + SLOTS[i][0] * geo.ch * geo.ov };
  };
  function resize() {
    var dpr = Math.min(2, window.devicePixelRatio || 1);
    W = window.innerWidth; H = window.innerHeight;
    canvas.width = Math.round(W * dpr); canvas.height = Math.round(H * dpr);
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    layout();
  }
  window.addEventListener('resize', resize);

  // ── disegno ──
  function outline(x, y, w, h, col, dash) {
    ctx.save();
    ctx.beginPath(); ctx.roundRect(x - 3, y - 3, w + 6, h + 6, geo.cw * 0.11);
    ctx.lineWidth = 3; ctx.strokeStyle = col;
    if (dash) ctx.setLineDash([7, 5]);
    ctx.stroke(); ctx.restore();
  }
  function label(text, x, y) {
    ctx.save();
    ctx.fillStyle = 'rgba(255,255,255,.72)';
    ctx.font = '700 ' + Math.max(10, geo.cw * 0.15) + 'px system-ui, sans-serif';
    ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
    ctx.fillText(text, x, y);
    ctx.restore();
  }
  function draw() {
    var light = document.documentElement.getAttribute('data-theme') === 'light';
    // alba alpina: cielo caldo in alto, feltro blu in basso, sole dietro la cima centrale
    var g = ctx.createLinearGradient(0, 0, 0, H);
    if (light) { g.addColorStop(0, '#f7c873'); g.addColorStop(0.34, '#e88a4a'); g.addColorStop(0.58, '#3a6d8f'); g.addColorStop(1, '#1e4a6e'); }
    else { g.addColorStop(0, '#8a5a6d'); g.addColorStop(0.3, '#5a4a6d'); g.addColorStop(0.58, '#274d6d'); g.addColorStop(1, '#122a44'); }
    ctx.fillStyle = g; ctx.fillRect(0, 0, W, H);
    ctx.save();
    var sun = ctx.createRadialGradient(W / 2, H * 0.3, 10, W / 2, H * 0.3, Math.max(W, H) * 0.55);
    sun.addColorStop(0, 'rgba(255,243,214,.85)'); sun.addColorStop(0.25, 'rgba(255,209,102,.35)'); sun.addColorStop(1, 'rgba(255,209,102,0)');
    ctx.fillStyle = sun; ctx.fillRect(0, 0, W, H);
    // creste lontane con neve, dietro le carte
    ctx.globalAlpha = 0.5; ctx.fillStyle = light ? '#2e5f7e' : '#1a3650';
    [[-0.08, 0.62, 0.3], [0.22, 0.52, 0.34], [0.58, 0.6, 0.3], [0.84, 0.5, 0.28]].forEach(function (m) {
      var bx = m[0] * W, by = H * 0.86, bw = m[2] * W, topY = H * (1 - m[1]);
      ctx.beginPath(); ctx.moveTo(bx, by); ctx.lineTo(bx + bw / 2, topY); ctx.lineTo(bx + bw, by); ctx.closePath(); ctx.fill();
      ctx.save(); ctx.globalAlpha = 0.85; ctx.fillStyle = '#fffdf8';
      ctx.beginPath(); var sx = bx + bw / 2;
      ctx.moveTo(sx, topY); ctx.lineTo(sx + bw * 0.09, topY + (by - topY) * 0.18);
      ctx.lineTo(sx + bw * 0.03, topY + (by - topY) * 0.13); ctx.lineTo(sx, topY + (by - topY) * 0.2);
      ctx.lineTo(sx - bw * 0.04, topY + (by - topY) * 0.13); ctx.lineTo(sx - bw * 0.09, topY + (by - topY) * 0.18);
      ctx.closePath(); ctx.fill(); ctx.restore();
    });
    // pineta in basso ai lati + radura di feltro sotto le carte
    ctx.globalAlpha = 1; ctx.fillStyle = light ? 'rgba(20,58,64,.55)' : 'rgba(8,28,40,.7)';
    for (var px = -10; px < W + 20; px += 34) {
      var ph = 26 + ((px * 37) % 23 + 23) % 23;
      ctx.beginPath(); ctx.moveTo(px, H); ctx.lineTo(px + 11, H - ph); ctx.lineTo(px + 22, H); ctx.closePath(); ctx.fill();
    }
    ctx.restore();
    if (!tab) return;
    layout();
    var cw = geo.cw, ch = geo.ch;
    // tre profili di montagna incisi nel panno (originali)
    ctx.save();
    ctx.globalAlpha = 0.16; ctx.fillStyle = '#ffe9a8';
    var base = geo.y0 + ch * (1 + 3 * geo.ov) + 4;
    [0, 1, 2].forEach(function (k) {
      var cx = geo.x0 + (1.5 + 3 * k) * geo.unit + cw / 2;
      ctx.beginPath();
      ctx.moveTo(cx - geo.unit * 2.4, base);
      ctx.lineTo(cx, geo.y0 - ch * 0.3);
      ctx.lineTo(cx + geo.unit * 2.4, base);
      ctx.closePath(); ctx.fill();
    });
    ctx.restore();

    var playing = state === 'playing' && !overKind;
    var now = performance.now();
    var hintPath = hintMark && hintMark.path && now < hintMark.until ? hintMark.path : null;
    var i, p;
    for (i = 0; i < 28; i++) {
      if (!tab[i]) continue;
      p = posOf(i);
      if (!up[i]) C.back(ctx, p.x, p.y, cw, ch, BACK);
      else C.face(ctx, p.x, p.y, cw, ch, tab[i],
        hintPath && hintPath[0] === i ? 'hint' : null,
        playing && !free(i) ? 0.12 : 0);
    }
    // numeri d'ordine della catena suggerita
    if (hintPath && hintPath.length > 1) {
      hintPath.forEach(function (idx, n) {
        if (!tab[idx]) return;
        var q = posOf(idx), r = Math.max(10, cw * 0.17);
        ctx.save();
        ctx.beginPath(); ctx.arc(q.x + cw - r * 0.4, q.y + r * 0.4, r, 0, Math.PI * 2);
        ctx.fillStyle = '#2fd47a'; ctx.fill();
        ctx.lineWidth = 2; ctx.strokeStyle = '#0d3b22'; ctx.stroke();
        ctx.fillStyle = '#06281a';
        ctx.font = '900 ' + r * 1.15 + 'px system-ui, sans-serif';
        ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
        ctx.fillText(String(n + 1), q.x + cw - r * 0.4, q.y + r * 0.45);
        ctx.restore();
      });
    }
    // mazzo
    var sp = geo.stock;
    if (stock.length) {
      var n = Math.min(5, Math.ceil(stock.length / 5));
      for (var k2 = n - 1; k2 >= 0; k2--) C.back(ctx, sp.x - k2 * 1.6, sp.y - k2 * 1.6, cw, ch, BACK);
      if (LEVELS[level].peek) {
        ctx.save(); ctx.globalAlpha = 0.92;
        C.face(ctx, sp.x - cw * 0.62, sp.y + ch * 0.2, cw * 0.5, ch * 0.5, stock[stock.length - 1]);
        ctx.restore();
        label('next', sp.x - cw * 0.37, sp.y + ch * 0.2 + ch * 0.5 + 11);
      }
      label(stock.length + ' in deck', sp.x + cw / 2, sp.y + ch + 13);
    } else {
      C.slot(ctx, sp.x, sp.y, cw, ch, '');
      label('Deck empty', sp.x + cw / 2, sp.y + ch + 13);
    }
    if (hintMark && hintMark.draw && now < hintMark.until) outline(sp.x, sp.y, cw, ch, '#2fd47a');
    else if (playing && !flying.length && stock.length && !playable().length &&
             Math.sin(now / 250) > 0) {
      // nessuna mossa: invita a pescare (originale)
      outline(sp.x, sp.y, cw, ch, '#ffd166');
    }
    // carta aperta
    var wp = geo.waste;
    var flyingWaste = flying.filter(function (f) { return f.toWaste; }).length;
    var shown = waste.length - flyingWaste;
    if (shown > 1) C.face(ctx, wp.x - 2, wp.y - 1, cw, ch, waste[shown - 2]);
    if (shown > 0) C.face(ctx, wp.x, wp.y, cw, ch, waste[shown - 1]);
    label('play ±1', wp.x + cw / 2, wp.y + ch + 13);
    // catena in corso
    if (chain > 1) {
      var cx2 = wp.x + cw + 16, cy2 = wp.y + ch / 2;
      ctx.save();
      ctx.fillStyle = chain > 4 ? '#ffd166' : '#ffffff';
      ctx.font = '900 ' + (24 + Math.min(14, chain)) + 'px system-ui, sans-serif';
      ctx.textAlign = 'left'; ctx.textBaseline = 'middle';
      ctx.fillText('×' + chain, cx2, cy2 - 8);
      ctx.fillStyle = 'rgba(255,255,255,.65)';
      ctx.font = '700 11px system-ui, sans-serif';
      ctx.fillText('chain', cx2 + 2, cy2 + 16);
      ctx.restore();
    }
    // cursore tastiera
    if (kbActive && playing) {
      var list = cursorList();
      if (list.length) {
        var cur = list[clamp(cursorIdx, 0, list.length - 1)];
        var cp = cur === -1 ? geo.stock : posOf(cur);
        outline(cp.x, cp.y, cw, ch, '#ffffff', true);
      }
    }
    // carte in volo
    flying.forEach(function (f) {
      var t = clamp(f.t, 0, 1), e = t * t * (3 - 2 * t);
      var x = f.x + (f.tx - f.x) * e;
      var y = f.y + (f.ty - f.y) * e - Math.sin(e * Math.PI) * 30;
      ctx.save(); ctx.translate(x + cw / 2, y + ch / 2);
      if (f.flip) {
        var kk = Math.abs(Math.cos(e * Math.PI));
        ctx.scale(Math.max(0.05, kk), 1);
        if (e < 0.5) C.back(ctx, -cw / 2, -ch / 2, cw, ch, BACK);
        else C.face(ctx, -cw / 2, -ch / 2, cw, ch, f.card);
      } else C.face(ctx, -cw / 2, -ch / 2, cw, ch, f.card);
      ctx.restore();
    });
    floats.forEach(function (f) {
      ctx.save();
      ctx.globalAlpha = clamp(1 - f.t, 0, 1);
      ctx.fillStyle = f.col;
      ctx.font = '800 18px system-ui, sans-serif';
      ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
      ctx.fillText(f.text, f.x, f.y - f.t * 44);
      ctx.restore();
    });
    particles.forEach(function (pt) {
      ctx.save(); ctx.globalAlpha = clamp(pt.life, 0, 1);
      ctx.fillStyle = pt.col; ctx.beginPath(); ctx.arc(pt.x, pt.y, 4, 0, Math.PI * 2); ctx.fill(); ctx.restore();
    });
  }

  var lastT = 0;
  function loop(t) {
    requestAnimationFrame(loop);
    var dt = Math.min(0.05, (t - lastT) / 1000 || 0); lastT = t;
    if (state === 'playing' && !overKind) {
      time += dt;
      if (Math.floor(time) !== loop._sec) {
        loop._sec = Math.floor(time);
        updateHud(); if (Math.floor(time) % 5 === 0) save();
      }
    }
    flying.forEach(function (f) { f.t += dt * 4.2; });
    flying = flying.filter(function (f) { return f.t < 1; });
    floats.forEach(function (f) { f.t += dt * 0.9; });
    floats = floats.filter(function (f) { return f.t < 1; });
    particles.forEach(function (pt) { pt.x += pt.vx * dt; pt.y += pt.vy * dt; pt.vy += 520 * dt; pt.life -= dt; });
    particles = particles.filter(function (pt) { return pt.life > 0; });
    if (loseAt && performance.now() >= loseAt && !flying.length && state === 'playing') lose();
    draw();
  }

  // ── input puntatore ──
  var inRect = function (p, x, y, w, h) { return p.x >= x && p.x <= x + w && p.y >= y && p.y <= y + h; };
  function tryPlay(i) {
    if (fitsRank(tab[i].r, top().r)) { play(i); return; }
    tone(170, 0.06, 'square', 0.05);
    var text = 'The ' + cardName(tab[i]) + ' does not fit the ' + cardName(top()) +
      ': you need ' + neededText(top().r) + '.';
    if (!LEVELS[level].wrap && ((top().r === 13 && tab[i].r === 1) || (top().r === 1 && tab[i].r === 13))) {
      text += ' On Hard, Kings and Aces do not connect.';
    }
    showMsg(text); announce(text);
  }
  canvas.addEventListener('pointerdown', function (e) {
    if (state !== 'playing' || overKind) return;
    kbActive = false;
    var p = { x: e.clientX, y: e.clientY };
    if (inRect(p, geo.stock.x, geo.stock.y, geo.cw, geo.ch)) { e.preventDefault(); draw1(); return; }
    for (var i = 27; i >= 0; i--) {
      if (!tab[i]) continue;
      var q = posOf(i);
      if (!inRect(p, q.x, q.y, geo.cw, geo.ch)) continue;
      e.preventDefault();
      if (!up[i] || !free(i)) {
        tone(180, 0.05, 'square', 0.04);
        var coverers = COVER[i].filter(function (j) { return tab[j]; }).length;
        var text = up[i]
          ? 'The ' + cardName(tab[i]) + ' is still covered by ' +
            (coverers === 1 ? 'a card' : coverers + ' cards') + ' below it. Clear those first.'
          : 'That card is still face down, covered by ' +
            (coverers === 1 ? 'a card' : coverers + ' cards') + ' below it. Clear those first.';
        showMsg(text); announce(text);
        return;
      }
      tryPlay(i);
      return;
    }
  });

  // ── tastiera ──
  function cursorList() {
    var list = freeUp();
    list.push(-1); // mazzo
    return list;
  }
  function describeCursor(i) {
    if (i === -1) {
      return stock.length
        ? 'Deck, ' + stock.length + ' cards. Enter draws' +
          (LEVELS[level].peek ? '; next is the ' + cardName(stock[stock.length - 1]) + '.' : '.')
        : 'Deck empty.';
    }
    var c = tab[i];
    return cardName(c) + (fitsRank(c.r, top().r)
      ? '. Enter plays it on the ' + cardName(top()) + '.'
      : '. It does not fit the ' + cardName(top()) + '; you need ' + neededText(top().r) + '. Enter explains.');
  }
  document.addEventListener('keydown', function (e) {
    var tag = (e.target && e.target.tagName) || '';
    if (tag === 'INPUT') return;
    if (state === 'menu') return;
    if (e.code === 'KeyM') { toggleSound(); return; }
    if (e.code === 'Escape' && fsElement()) return; // Esc exits fullscreen, no pause/resume
    if (state === 'paused') { if (e.code === 'Escape' || e.code === 'KeyP') resume(); return; }
    if (state !== 'playing') return;
    var handled = true;
    if (e.code === 'Escape' || e.code === 'KeyP') pause();
    else if (e.code === 'KeyZ' || e.code === 'Backspace') undo();
    else if (e.code === 'KeyH') showHint();
    else if (e.code === 'KeyD') draw1();
    else if (e.code === 'Space') { if (tag === 'BUTTON') handled = false; else draw1(); }
    else if (e.code === 'ArrowLeft' || e.code === 'ArrowRight' ||
             e.code === 'ArrowUp' || e.code === 'ArrowDown') {
      kbActive = true;
      var list = cursorList();
      var step = (e.code === 'ArrowLeft' || e.code === 'ArrowUp') ? -1 : 1;
      cursorIdx = ((cursorIdx + step) % list.length + list.length) % list.length;
      announce(describeCursor(list[cursorIdx]));
    } else if (e.code === 'Enter') {
      if (tag === 'BUTTON') handled = false;
      else {
        kbActive = true;
        var list2 = cursorList();
        var cur = list2[clamp(cursorIdx, 0, list2.length - 1)];
        if (cur === -1) draw1(); else tryPlay(cur);
      }
    } else handled = false;
    if (handled) e.preventDefault();
  });

  // ── HUD / messaggi / pannelli ──
  function updateHud() {
    if (!tab) return;
    $('hud-mode-name').textContent = LEVELS[level].label + ' · Deal #' + gameNo;
    $('hud-mode-sub').textContent = LEVELS[level].desc + ' · ±1';
    $('hud-score').textContent = score;
    $('hud-left').textContent = left() + ' left · ' + fmt(time);
    $('hud-bar').style.width = ((28 - left()) / 28 * 100) + '%';
    $('hud-chain').textContent = chain > 1 ? 'Chain ×' + chain + ' · best ×' + bestChain
      : bestChain > 1 ? 'Best chain ×' + bestChain : 'Clear all three peaks';
    $('btn-undo').disabled = !history.length || overKind === 'win';
    $('btn-draw').disabled = !!overKind || !stock.length;
    $('btn-hint').disabled = !!overKind;
  }
  function showMsg(text) {
    msgEl.textContent = text; msgEl.classList.remove('hidden');
    clearTimeout(msgTimer);
    msgTimer = setTimeout(function () { msgEl.classList.add('hidden'); }, 4200);
  }
  function announce(text) { srEl.textContent = text; }
  var panelCb = {};
  function showPanel(eyebrow, title, text, primaryLabel, primaryCb, secondaryLabel, secondaryCb, extraLabel, extraCb) {
    $('ov-title').textContent = eyebrow;
    $('ov-name').textContent = title;
    $('ov-text').textContent = text;
    var bp = $('ov-primary'), bs = $('ov-secondary'), bx = $('ov-extra');
    bp.textContent = primaryLabel; panelCb.primary = primaryCb;
    if (secondaryLabel) { bs.textContent = secondaryLabel; bs.classList.remove('hidden'); panelCb.secondary = secondaryCb; }
    else bs.classList.add('hidden');
    if (extraLabel) { bx.textContent = extraLabel; bx.classList.remove('hidden'); panelCb.extra = extraCb; }
    else bx.classList.add('hidden');
    overlayEl.classList.remove('hidden');
    bp.focus();
  }
  $('ov-primary').addEventListener('click', function () { if (panelCb.primary) panelCb.primary(); });
  $('ov-secondary').addEventListener('click', function () { if (panelCb.secondary) panelCb.secondary(); });
  $('ov-extra').addEventListener('click', function () { if (panelCb.extra) panelCb.extra(); });
  $('ov-menu').addEventListener('click', toMenu);

  function pause() {
    if (state !== 'playing') return;
    state = 'paused'; save();
    showPanel('Paused', 'TriPeaks',
      LEVELS[level].label + ' · Deal #' + gameNo + ' · ' + score + ' points · ' +
      left() + ' cards left · ' + fmt(time),
      'Resume', resume,
      'Restart deal', function () { freshGame(level, gameNo, false); },
      'New deal', function () { freshGame(level, null, true); });
  }
  function resume() {
    if (state !== 'paused') return;
    state = 'playing'; overlayEl.classList.add('hidden'); updateHud();
  }
  function toMenu() {
    if (state === 'playing' || state === 'paused') save();
    state = 'menu'; overKind = null; loseAt = 0;
    overlayEl.classList.add('hidden');
    hudEl.classList.add('hidden'); scoreEl.classList.add('hidden'); btnPause.classList.add('hidden'); barEl.classList.add('hidden');
    msgEl.classList.add('hidden');
    refreshStart();
    startEl.classList.remove('hidden');
  }
  var fsGuardUntil = 0;
  document.addEventListener('visibilitychange', function () { if (document.hidden && state === 'playing') pause(); });
  window.addEventListener('blur', function () {
    if (state === 'playing' && performance.now() > fsGuardUntil) pause();
  });

  function toggleSound() {
    muted = !muted; store.set('muted', muted); paintSound();
    if (!muted) tone(660, 0.06, 'triangle', 0.07);
  }
  function paintSound() {
    var b = $('btn-sound');
    b.setAttribute('aria-pressed', String(!muted));
    b.setAttribute('aria-label', muted ? 'Sound off' : 'Sound on');
  }
  $('btn-sound').addEventListener('click', function (e) { toggleSound(); e.currentTarget.blur(); });
  $('btn-pause').addEventListener('click', function (e) { pause(); e.currentTarget.blur(); });

  // fullscreen: red button inside the game, also in the menu.
  // iPhone Safari has no element fullscreen: button hidden.
  // If the request is refused (iframe without allowfullscreen) it hides.
  function fsElement() { return document.fullscreenElement || document.webkitFullscreenElement || null; }
  function fsSupported() {
    var el = document.documentElement;
    return !!((document.fullscreenEnabled || document.webkitFullscreenEnabled) &&
              (el.requestFullscreen || el.webkitRequestFullscreen));
  }
  function syncFs() { btnFs.setAttribute('aria-label', fsElement() ? 'Exit fullscreen' : 'Enter fullscreen'); }
  if (!fsSupported()) btnFs.classList.add('hidden');
  document.addEventListener('fullscreenchange', function () { fsGuardUntil = performance.now() + 800; syncFs(); resize(); });
  document.addEventListener('webkitfullscreenchange', function () { fsGuardUntil = performance.now() + 800; syncFs(); resize(); });
  btnFs.addEventListener('click', function (e) {
    e.currentTarget.blur(); fsGuardUntil = performance.now() + 800;
    try {
      var pr;
      if (fsElement()) pr = document.exitFullscreen ? document.exitFullscreen() : document.webkitExitFullscreen();
      else {
        var el = document.documentElement;
        pr = el.requestFullscreen ? el.requestFullscreen() : el.webkitRequestFullscreen();
      }
      if (pr && pr.catch) pr.catch(function () { btnFs.classList.add('hidden'); });
    } catch (err) { btnFs.classList.add('hidden'); }
  });
  [btnFs, btnPause, $('btn-sound')].forEach(function (b) {
    b.addEventListener('pointerdown', function (e) { e.stopPropagation(); });
  });
  $('btn-undo').addEventListener('click', function (e) { undo(); e.currentTarget.blur(); });
  $('btn-hint').addEventListener('click', function (e) { showHint(); e.currentTarget.blur(); });
  $('btn-draw').addEventListener('click', function (e) { draw1(); e.currentTarget.blur(); });

  // ── schermata iniziale ──
  function refreshStart() {
    var sv = loadSave(), bc = $('btn-continue');
    if (sv) {
      var svLeft = sv.tab.filter(Boolean).length;
      bc.textContent = 'Continue ' + LEVELS[clamp(sv.level || 0, 0, 2)].label +
        ' — deal #' + (sv.gameNo || 1) + ', ' + svLeft + ' cards left, ' + (sv.score || 0) + ' pts';
      bc.classList.remove('hidden');
    } else bc.classList.add('hidden');
    $('deal-level').textContent = 'at ' + LEVELS[level].label + ' level';
    var st = store.get('stats', {}), parts = [];
    LEVELS.forEach(function (lv, i) {
      var cur = st['l' + i];
      if (cur && (cur.wins || cur.best)) {
        parts.push(lv.label + ' best ' + cur.best + ' · ' + cur.wins + ' wins' +
          (cur.chain ? ' · chain ×' + cur.chain : ''));
      }
    });
    var played = store.get('played', 0);
    $('record').textContent = parts.length
      ? parts.join('  ·  ') + (played ? '  ·  Games: ' + played : '')
      : 'Tip: look for the longest chain before you play the first card.';
  }
  [0, 1, 2].forEach(function (i) {
    $('btn-level-' + i).addEventListener('click', function () { freshGame(i, null, true); });
  });
  $('btn-continue').addEventListener('click', continueGame);
  $('deal-form').addEventListener('submit', function (e) {
    e.preventDefault();
    var n = parseInt($('deal-input').value, 10);
    if (!n || n < 1 || n > 99999) {
      $('deal-level').textContent = 'enter a deal number from 1 to 99999';
      $('deal-input').focus();
      return;
    }
    freshGame(level, n, true);
  });

  // ── disposizioni per screenshot e prove ──
  function arrange(n) {
    suppressSave = true;
    if (n === 4 || n === 5) {
      // 4: a una mossa dalla vittoria (cima centrale) · 5: sconfitta con undo
      level = 1; gameNo = 2024; time = 150;
      tab = []; up = [];
      for (var i = 0; i < 28; i++) { tab.push(null); up.push(false); }
      history = []; hintMark = null; flying = []; particles = []; floats = [];
      overKind = null; loseAt = 0; winCounted = false;
      if (n === 4) {
        tab[1] = { r: 8, s: 0 }; up[1] = true;
        stock = [{ r: 3, s: 1 }, { r: 11, s: 2 }, { r: 5, s: 3 }];
        waste = [{ r: 7, s: 1 }];
        score = 900; chain = 4; bestChain = 6;
      } else {
        tab[18] = { r: 4, s: 0 }; up[18] = true;
        tab[19] = { r: 4, s: 1 }; up[19] = true;
        stock = []; waste = [{ r: 9, s: 2 }, { r: 8, s: 3 }];
        score = 640; chain = 3; bestChain = 5;
        var prevTab = tab.slice(); prevTab[20] = { r: 8, s: 3 };
        var prevUp = up.slice(); prevUp[20] = true;
        history = [{
          tab: prevTab, up: prevUp, stock: [], waste: [{ r: 9, s: 2 }],
          score: 610, chain: 2, bestChain: 5
        }];
      }
      enterGame(); updateHud(); checkEnd();
      return;
    }
    level = n === 2 ? 2 : 1;
    var seeds = [0, 2024, 777, 31337], steps = [0, 14, 24, 8], times = [0, 64, 150, 30];
    deal(seeds[n] || 2024);
    score = 0; chain = 0; bestChain = 0; time = times[n] || 0;
    history = []; hintMark = null; flying = []; particles = []; floats = [];
    overKind = null; loseAt = 0; winCounted = false;
    state = 'playing';
    for (var k = 0; k < (steps[n] || 0); k++) {
      var bc = bestChainMove();
      if (bc.move >= 0) play(bc.move);
      else if (stock.length) draw1();
      else break;
      if (overKind) break;
    }
    flying = []; particles = []; floats = []; hintMark = null; loseAt = 0;
    enterGame(); updateHud();
    if (n === 3) showHint();
  }
  window.__tripeaks = {
    arrange: arrange,
    state: function () {
      var bc = tab && waste.length ? bestChainMove() : { move: -1, len: 0, unc: 0, path: [] };
      return {
        state: state, level: level, gameNo: gameNo, score: score,
        chain: chain, bestChain: bestChain,
        time: Math.floor(time), overKind: overKind, left: left(),
        tab: tab.map(pack), up: up.slice(),
        stock: stock.map(pack), waste: waste.map(pack),
        history: history.length,
        playable: playable(),
        hint: bc.move, hintLen: bc.len, hintPath: bc.path
      };
    },
    geo: function () {
      return { cw: geo.cw, ch: geo.ch, x0: geo.x0, y0: geo.y0, unit: geo.unit, ov: geo.ov };
    },
    cardXY: function (i) {
      var p = posOf(i);
      return { x: p.x + geo.cw / 2, y: p.y + geo.ch * 0.85 };
    },
    stockXY: function () { return { x: geo.stock.x + geo.cw / 2, y: geo.stock.y + geo.ch / 2 }; },
    wasteXY: function () { return { x: geo.waste.x + geo.cw / 2, y: geo.waste.y + geo.ch / 2 }; }
  };

  // ── avvio ──
  level = clamp(store.get('level', 1), 0, 2);
  deal(2024);
  score = 0; chain = 0; bestChain = 0; time = 0; history = [];
  resize(); paintSound(); refreshStart(); updateHud();
  requestAnimationFrame(loop);
})();
