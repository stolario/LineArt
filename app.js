'use strict';
(() => {
  // ---------- helpers ----------
  const $ = s => document.querySelector(s);
  const clamp = (v, a, b) => Math.min(b, Math.max(a, v));
  const r2 = v => Math.round(v * 100) / 100;
  const r1 = v => Math.round(v * 10) / 10;
  const uid = () => Math.random().toString(36).slice(2, 10);
  const isHex = c => typeof c === 'string' && /^#[0-9a-f]{6}$/i.test(c);
  const hexToRgb = h => [parseInt(h.slice(1, 3), 16), parseInt(h.slice(3, 5), 16), parseInt(h.slice(5, 7), 16)];
  const esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
  const CM_PER_INCH = 2.54;
  const MAX_SIDE = 12000, MAX_PIXELS = 60e6;
  const ACCENT = '#4f8ef7';
  const STORAGE_KEY = 'lineart.autosave.v1';

  // ---------- DOM ----------
  const view = $('#view'), ctx = view.getContext('2d');
  const stage = $('#stage'), panel = $('#panel');
  const fillCanvas = document.createElement('canvas'), fillCtx = fillCanvas.getContext('2d');
  const maskCanvas = document.createElement('canvas'), maskCtx = maskCanvas.getContext('2d', { willReadFrequently: true });

  // ---------- state ----------
  const makeDoc = (w, h, unit = 'px', dpi = 96, background = '#ffffff') =>
    ({ width: w, height: h, unit, dpi, background, lines: [], fills: [] });

  let doc = makeDoc(800, 600);
  let tool = 'select';
  let sel = null;          // {type:'line'|'fill', id}
  let selPoint = -1;       // index of selected point in selected line
  let draft = null;        // {points:[]} — line being drawn
  let preview = null;      // snapped mouse point for draft preview
  let snapHint = null;
  let drag = null;
  let shift = false, space = false;
  let hideUI = false;   // Ctrl+Shift held: only the artwork is drawn (no nodes, guides, handles, labels); dragging goes on
  let mouse = null;
  const vw = { s: 1, ox: 0, oy: 0 };
  let dpr = 1, cw = 0, ch = 0, fitted = false;
  let fillsDirty = true;
  let fillArea = {};
  const cur = { lineColor: '#1e1e1e', lineWidth: 3, smooth: true, fillColor: '#4f8ef7' };

  // ---------- history ----------
  let history = [], hIndex = -1;
  function commit() {
    const s = JSON.stringify(doc);
    if (history[hIndex] === s) return;
    history = history.slice(0, hIndex + 1);
    history.push(s);
    if (history.length > 300) history.shift();
    hIndex = history.length - 1;
    updateUndoButtons();
    try { localStorage.setItem(STORAGE_KEY, s); } catch (e) { /* ignore */ }
  }
  function restore(i) {
    hIndex = i;
    doc = JSON.parse(history[i]);
    afterDocReplaced();
    updateUndoButtons();
    try { localStorage.setItem(STORAGE_KEY, history[i]); } catch (e) { /* ignore */ }
  }
  const undo = () => { if (draft) { draft = null; req(); return; } if (hIndex > 0) restore(hIndex - 1); };
  const redo = () => { if (hIndex < history.length - 1) restore(hIndex + 1); };
  function updateUndoButtons() {
    $('#btnUndo').disabled = hIndex <= 0;
    $('#btnRedo').disabled = hIndex >= history.length - 1;
  }
  function afterDocReplaced() {
    if (sel && !(sel.type === 'line' ? selLine() : selFill())) sel = null;
    const l = selLine();
    if (!l || selPoint >= l.points.length) selPoint = -1;
    fillsDirty = true;
    renderPanel();
    updateDocInfo();
    req();
  }

  // ---------- geometry ----------
  // Catmull-Rom spline through points → cubic Bézier segments [p1, c1, c2, p2]
  // Tangent handles of every point: in-handle = p − v·ti (towards the previous point),
  // out-handle = p + v·to (towards the next point). Each side has its own curvature.
  // Direction v is automatic (Catmull-Rom) unless the point has its own angle `a`;
  // its length = automatic length × line tension.
  const KI = p => p.ti ?? 1, KO = p => p.to ?? 1;
  function tangents(line) {
    const p = line.points, n = p.length, closed = line.closed && n >= 3;
    const get = i => closed ? p[((i % n) + n) % n] : p[clamp(i, 0, n - 1)];
    const T = line.tension ?? 1;
    return p.map((q, i) => {
      const a = get(i - 1), b = get(i + 1);
      let vx = (b.x - a.x) / 6, vy = (b.y - a.y) / 6;
      const base = Math.hypot(vx, vy) || 30;
      if (q.a !== undefined) { vx = Math.cos(q.a) * base; vy = Math.sin(q.a) * base; }
      vx *= T; vy *= T;
      const ki = KI(q), ko = KO(q);
      return { dx: vx, dy: vy, base, ix: vx * ki, iy: vy * ki, ox: vx * ko, oy: vy * ko };
    });
  }
  function segments(line) {
    const p = line.points, n = p.length, segs = [];
    if (n < 2) return segs;
    const closed = line.closed && n >= 3;
    const count = closed ? n : n - 1;
    const tg = line.smooth ? tangents(line) : null;
    for (let i = 0; i < count; i++) {
      const j = (i + 1) % n, p1 = p[i], p2 = p[j];
      if (tg) {
        segs.push([p1,
          { x: p1.x + tg[i].ox, y: p1.y + tg[i].oy },
          { x: p2.x - tg[j].ix, y: p2.y - tg[j].iy },
          p2]);
      } else {
        segs.push([p1, p1, p2, p2]);
      }
    }
    return segs;
  }
  function tracePath(c, line) {
    const segs = segments(line);
    if (!segs.length) return;
    c.moveTo(segs[0][0].x, segs[0][0].y);
    for (const s of segs) c.bezierCurveTo(s[1].x, s[1].y, s[2].x, s[2].y, s[3].x, s[3].y);
    if (line.closed && line.points.length >= 3) c.closePath();
  }
  // ---- variable width: each node may add p.w px on each side of the stroke ----
  const KW = p => p.w || 0;
  const isThick = l => l.points.some(p => p.w);
  const halfW = (l, i) => Math.max(0.05, l.width / 2 + KW(l.points[i]));
  const smoothstep = t => t * t * (3 - 2 * t);
  // p.s — how gradually the width of the previous node passes into this node (independent of curvature):
  // the change happens over the last fraction s of the segment ending here. 1 — over the whole segment
  // (smooth), 0 — none: the previous width holds up to this node and the new one starts right at it.
  const KS = p => p.s ?? 1;
  function halfAt(l, si, t) {
    const n = l.points.length, a = halfW(l, si), b = halfW(l, (si + 1) % n), s = KS(l.points[(si + 1) % n]);
    if (t >= 1) return b;
    if (s <= 0) return a;
    return a + (b - a) * smoothstep(clamp((t - (1 - s)) / s, 0, 1));
  }
  // sample parameters of segment si as [t, halfWidth]: a plain part up to 1−s, then a denser
  // transition part; with s = 0 the node gets two samples (old width, then new) — a clean step.
  function thickSamples(l, si, N) {
    const n = l.points.length, s = KS(l.points[(si + 1) % n]), t0 = 1 - s, out = [];
    const Nf = t0 > 0 ? Math.max(1, Math.ceil(N * t0)) : 0, Nw = s > 0 ? Math.max(8, Math.ceil(N * s)) : 0;
    out.push([0, halfAt(l, si, 0)]);
    for (let k = 1; k <= Nf; k++) { const t = t0 * k / Nf; out.push([t, s > 0 ? halfAt(l, si, t) : halfW(l, si)]); }
    for (let k = 1; k <= Nw; k++) { const t = t0 + s * k / Nw; out.push([t, halfAt(l, si, t)]); }
    if (s <= 0) out.push([1, halfW(l, (si + 1) % n)]);
    return out;
  }
  // Outline of a variable-width line as a union of convex pieces: a trapezoid between neighbouring
  // samples plus a disc at every sample (round joins/caps). All pieces share one winding direction,
  // so a single nonzero fill gives their union without holes or seams.
  function thickShape(l) {
    const quads = [], discs = [];
    segments(l).forEach((sg, si) => {
      const len = Math.hypot(sg[1].x - sg[0].x, sg[1].y - sg[0].y) + Math.hypot(sg[2].x - sg[1].x, sg[2].y - sg[1].y) + Math.hypot(sg[3].x - sg[2].x, sg[3].y - sg[2].y);
      const N = clamp(Math.ceil(len / 3), 6, 300);
      let prev = null;
      thickSamples(l, si, N).forEach(([t, h], k) => {
        const q = bez(sg, t);
        if (k > 0 || si === 0) discs.push([q.x, q.y, h]);
        if (prev) {
          const dx = q.x - prev.x, dy = q.y - prev.y, L = Math.hypot(dx, dy);
          if (L > 1e-6) {
            const nx = -dy / L, ny = dx / L;
            quads.push([prev.x - nx * prev.h, prev.y - ny * prev.h, q.x - nx * h, q.y - ny * h,
              q.x + nx * h, q.y + ny * h, prev.x + nx * prev.h, prev.y + ny * prev.h]);
          }
        }
        prev = { x: q.x, y: q.y, h };
      });
    });
    return { quads, discs };
  }
  function traceThick(c, l) {
    const { quads, discs } = thickShape(l);
    for (const q of quads) { c.moveTo(q[0], q[1]); c.lineTo(q[2], q[3]); c.lineTo(q[4], q[5]); c.lineTo(q[6], q[7]); c.closePath(); }
    for (const d of discs) { c.moveTo(d[0] + d[2], d[1]); c.arc(d[0], d[1], d[2], 0, Math.PI * 2); c.closePath(); }
  }
  // draws a line with its own width model (plain stroke, or filled outline when nodes are thickened)
  function paintLine(c, l, color) {
    if (l.points.length < 2) return;
    c.beginPath();
    if (isThick(l)) { traceThick(c, l); c.fillStyle = color; c.fill('nonzero'); return; }
    tracePath(c, l);
    c.lineWidth = Math.max(c === maskCtx ? 1 : 0, l.width); c.strokeStyle = color;
    c.lineCap = 'round'; c.lineJoin = 'round';
    c.stroke();
  }
  function bez(s, t) {
    const u = 1 - t, a = u * u * u, b = 3 * u * u * t, c = 3 * u * t * t, d = t * t * t;
    return { x: a * s[0].x + b * s[1].x + c * s[2].x + d * s[3].x, y: a * s[0].y + b * s[1].y + c * s[2].y + d * s[3].y };
  }
  function flatten(line) {
    const out = [];
    segments(line).forEach((sg, si) => {
      const straight = sg[0] === sg[1] && sg[2] === sg[3];
      const N = straight ? 1 : 24;
      for (let k = si === 0 ? 0 : 1; k <= N; k++) { const q = bez(sg, k / N); q.seg = si; q.t = k / N; out.push(q); }
    });
    return out;
  }
  function projSeg(p, a, b) {
    const dx = b.x - a.x, dy = b.y - a.y, L = dx * dx + dy * dy;
    let t = L ? ((p.x - a.x) * dx + (p.y - a.y) * dy) / L : 0;
    t = clamp(t, 0, 1);
    const x = a.x + dx * t, y = a.y + dy * t;
    return { x, y, d: Math.hypot(p.x - x, p.y - y) };
  }
  function nearestOnLine(line, p) {
    const pts = flatten(line);
    let best = null;
    for (let j = 1; j < pts.length; j++) {
      const q = projSeg(p, pts[j - 1], pts[j]);
      if (!best || q.d < best.d) { best = q; best.seg = pts[j].seg; best.t = pts[j].t; }
    }
    return best;
  }

  // ---------- lookups / hit tests ----------
  const selLine = () => sel && sel.type === 'line' ? doc.lines.find(l => l.id === sel.id) : null;
  const selFill = () => sel && sel.type === 'fill' ? doc.fills.find(f => f.id === sel.id) : null;
  const screenDist = (a, b) => Math.hypot(a.x - b.x, a.y - b.y) * vw.s;

  function hitLine(m) {
    for (let i = doc.lines.length - 1; i >= 0; i--) {
      const l = doc.lines[i];
      const q = nearestOnLine(l, m);
      if (q && q.d <= (isThick(l) ? halfAt(l, q.seg, q.t) : l.width / 2) + 5 / vw.s) return l;
    }
    return null;
  }
  function hitPointIdx(line, m) {
    let best = -1, bd = 9;
    line.points.forEach((p, i) => { const d = screenDist(p, m); if (d < bd) { bd = d; best = i; } });
    return best;
  }
  function hitAnyPoint(m) {
    const l = selLine();
    if (l) { const i = hitPointIdx(l, m); if (i >= 0) return { line: l, i }; }
    for (let j = doc.lines.length - 1; j >= 0; j--) {
      const i = hitPointIdx(doc.lines[j], m);
      if (i >= 0) return { line: doc.lines[j], i };
    }
    return null;
  }
  // visible handle ends of a line: [{i, side, x, y}] in doc coords
  function handleEnds(line) {
    if (!line || !line.smooth) return [];
    const tg = tangents(line), n = line.points.length, open = !(line.closed && n >= 3), out = [];
    line.points.forEach((p, i) => {
      for (const side of [-1, 1]) {
        if (open && ((i === 0 && side < 0) || (i === n - 1 && side > 0))) continue;
        const vx = side < 0 ? -tg[i].ix : tg[i].ox, vy = side < 0 ? -tg[i].iy : tg[i].oy;
        out.push({ i, side, x: p.x + vx, y: p.y + vy, len: Math.hypot(vx, vy) * vw.s });
      }
    });
    return out;
  }
  function hitHandle(line, m) {
    if (tool !== 'select' && tool !== 'bend') return null;
    let best = null, bd = 8;
    for (const h of handleEnds(line)) {
      if (h.len < 4) continue;
      const d = screenDist(h, m);
      if (d < bd) { bd = d; best = h; }
    }
    return best;
  }
  // drag one handle end: sets that side's curvature; the direction is shared by both sides.
  // keepAngle (Alt) — change only the length; both (Ctrl) — set the same curvature on both sides.
  function dragHandle(d, m, keepAngle, both) {
    const l = d.line, p = l.points[d.i];
    const vx = (m.x - p.x) * d.side, vy = (m.y - p.y) * d.side;
    const len = Math.hypot(vx, vy);
    if ((l.tension ?? 1) === 0) l.tension = 1;
    const T = l.tension ?? 1;
    const base = tangents(l)[d.i].base;
    if (!keepAngle && len > 0.5) p.a = Math.round(Math.atan2(vy, vx) * 1e4) / 1e4;
    let L = len;
    if (keepAngle) { const tg = tangents(l)[d.i], tl = Math.hypot(tg.dx, tg.dy) || 1; L = (vx * tg.dx + vy * tg.dy) / tl; }
    const k = clamp(Math.round(Math.max(0, L) / (base * T) * 100) / 100, 0, 5);
    if (both || d.side > 0) setK(p, 'to', k);
    if (both || d.side < 0) setK(p, 'ti', k);
    l.smooth = true;
  }
  const kLabel = p => `до ${KI(p).toFixed(2)} · после ${KO(p).toFixed(2)}`;
  function setK(p, key, v) { if (v === 1) delete p[key]; else p[key] = v; }
  function setW(p, v) { v = clamp(Math.round(v * 100) / 100, -500, 500); if (v) p.w = v; else delete p.w; }
  function setS(p, v) { v = clamp(Math.round(v * 100) / 100, 0, 1); if (v === 1) delete p.s; else p.s = v; }
  const kVal = (p, key) => key === 'ti' ? KI(p) : key === 'to' ? KO(p) : key === 's' ? KS(p) : KW(p);
  function hitFillSquare(f, m) {
    return Math.abs(f.x - m.x) * vw.s <= 9 && Math.abs(f.y - m.y) * vw.s <= 9;
  }
  function hitFill(m) {
    for (let i = doc.fills.length - 1; i >= 0; i--) if (hitFillSquare(doc.fills[i], m)) return doc.fills[i];
    return null;
  }
  // snap to existing line points (helps close regions for fills)
  function snap(m, exclude) {
    let best = null, bd = 9;
    const test = (p) => { const d = screenDist(p, m); if (d < bd) { bd = d; best = p; } };
    for (const l of doc.lines) l.points.forEach((p, i) => { if (!(exclude && exclude.line === l && exclude.i === i)) test(p); });
    if (draft) draft.points.forEach((p, i) => { if (i < draft.points.length - 1 || !exclude) test(p); });
    if (best) return { x: best.x, y: best.y, snapped: true };
    return { x: r2(m.x), y: r2(m.y), snapped: false };
  }

  // ---------- fills (flood fill on rasterised line mask) ----------
  let bufW = 0, bufH = 0, barrier, marks, region, owner, stamp = 0, fillImg;
  function ensureBuffers(W, H) {
    if (W === bufW && H === bufH) return;
    bufW = W; bufH = H;
    fillCanvas.width = maskCanvas.width = W;
    fillCanvas.height = maskCanvas.height = H;
    const N = W * H;
    barrier = new Uint8Array(N); marks = new Int32Array(N); region = new Int32Array(N); owner = new Int32Array(N);
    stamp = 0;
    fillImg = fillCtx.createImageData(W, H);
  }
  function flood(sx, sy, W, H) {
    const st = ++stamp;
    let n = 0;
    if (barrier[sy * W + sx]) return { n: 0, core: 0 };
    const free = i => !barrier[i] && marks[i] !== st;
    const stack = [sx, sy];
    while (stack.length) {
      const y = stack.pop(); let x = stack.pop();
      const row = y * W;
      if (!free(row + x)) continue;
      while (x > 0 && free(row + x - 1)) x--;
      let up = false, down = false;
      for (; x < W; x++) {
        const i = row + x;
        if (!free(i)) break;
        marks[i] = st; region[n++] = i;
        if (y > 0) { const f = free(i - W); if (f && !up) { stack.push(x, y - 1); up = true; } else if (!f) up = false; }
        if (y < H - 1) { const f = free(i + W); if (f && !down) { stack.push(x, y + 1); down = true; } else if (!f) down = false; }
      }
    }
    // Grow under the stroke so its anti-aliased edge blends over the fill, not over the background.
    // `barrier` holds the stroke's alpha: climb only "uphill" (towards the middle of the line),
    // so the fill covers this side of the line and its interior but never the far side's edge.
    const core = n, last = W * (H - 1);
    const grow = (j, from) => {
      const aj = barrier[j];
      if (aj && marks[j] !== st && aj + 4 >= from) { marks[j] = st; region[n++] = j; }
    };
    for (let k = 0; k < n; k++) {
      const i = region[k], x = i % W, ai = k < core ? 0 : barrier[i];
      if (x > 0) grow(i - 1, ai);
      if (x < W - 1) grow(i + 1, ai);
      if (i >= W) grow(i - W, ai);
      if (i < last) grow(i + W, ai);
    }
    return { n, core };
  }
  function computeFills() {
    const W = doc.width, H = doc.height;
    ensureBuffers(W, H);
    const data = fillImg.data;
    data.fill(0);
    owner.fill(-1);
    fillArea = {};
    if (doc.fills.length) {
      maskCtx.setTransform(1, 0, 0, 1, 0, 0);
      maskCtx.clearRect(0, 0, W, H);
      for (const l of doc.lines) paintLine(maskCtx, l, '#000');
      const md = maskCtx.getImageData(0, 0, W, H).data;
      for (let i = 0, j = 3, N = W * H; i < N; i++, j += 4) barrier[i] = md[j];   // stroke alpha, 0 = free
      doc.fills.forEach((f, fi) => {
        const sx = Math.floor(f.x), sy = Math.floor(f.y);
        if (sx < 0 || sy < 0 || sx >= W || sy >= H) { fillArea[f.id] = 0; return; }
        const { n, core } = flood(sx, sy, W, H);
        fillArea[f.id] = core;
        const [r, g, b] = hexToRgb(f.color);
        const a = Math.round(255 * clamp(f.opacity, 0, 1));
        for (let k = 0; k < n; k++) {
          const i = region[k], p = i * 4;
          data[p] = r; data[p + 1] = g; data[p + 2] = b; data[p + 3] = a;
          if (k < core) owner[i] = fi;
        }
      });
    }
    fillCtx.putImageData(fillImg, 0, 0);
    fillsDirty = false;
    const el = panel.querySelector('#fillArea');
    if (el) el.innerHTML = areaText(selFill());
  }
  function areaText(f) {
    if (!f) return '';
    const a = fillArea[f.id];
    if (a === undefined) return '…';
    if (a === 0) return '<span class="warn">Точка стоит на линии или вне холста — заливки нет</span>';
    const total = doc.width * doc.height;
    return `Площадь: ${a.toLocaleString('ru')} px (${(a / total * 100).toFixed(1)}%)` +
      (a / total > 0.98 && doc.lines.length ? '<br><span class="warn">Область не замкнута — залит почти весь холст</span>' : '');
  }
  const markFills = () => { fillsDirty = true; req(); };

  // ---------- rendering ----------
  let rafPending = false;
  function req() {
    if (rafPending) return;
    rafPending = true;
    requestAnimationFrame(() => { rafPending = false; render(); });
  }
  const strokeLine = (c, l) => paintLine(c, l, l.color);
  function draftLine() {
    if (!draft) return null;
    const pts = draft.points.slice();
    if (preview && tool === 'line') pts.push(preview);
    return { points: pts, color: cur.lineColor, width: cur.lineWidth, smooth: cur.smooth, closed: false };
  }
  function render() {
    if (fillsDirty) computeFills();
    const W = doc.width, H = doc.height, s = vw.s;
    ctx.setTransform(1, 0, 0, 1, 0, 0);
    ctx.fillStyle = '#3a3d44';
    ctx.fillRect(0, 0, view.width, view.height);

    const docT = () => ctx.setTransform(dpr * s, 0, 0, dpr * s, dpr * vw.ox, dpr * vw.oy);
    docT();
    ctx.save();
    ctx.shadowColor = 'rgba(0,0,0,.45)'; ctx.shadowBlur = 14 * dpr;
    ctx.fillStyle = doc.background; ctx.fillRect(0, 0, W, H);
    ctx.restore();

    ctx.save();
    ctx.beginPath(); ctx.rect(0, 0, W, H); ctx.clip();
    ctx.imageSmoothingEnabled = s < 2;
    ctx.drawImage(fillCanvas, 0, 0);
    for (const l of doc.lines) strokeLine(ctx, l);
    const dl = draftLine();
    if (dl) { ctx.globalAlpha = 0.85; strokeLine(ctx, dl); ctx.globalAlpha = 1; }
    ctx.restore();
    if (hideUI) { $('#stZoom').textContent = Math.round(s * 100) + '%'; return; }

    // ---- overlay in screen space ----
    const S = p => ({ x: p.x * s + vw.ox, y: p.y * s + vw.oy });
    const l = selLine();
    if (tool === 'bend' || shift) {   // show grab-able points of every line
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
      for (const ln of doc.lines) {
        if (ln === l) continue;
        for (const p of ln.points) {
          const q = S(p);
          ctx.beginPath(); ctx.arc(q.x, q.y, 3.5, 0, Math.PI * 2);
          ctx.fillStyle = 'rgba(255,255,255,.85)'; ctx.fill();
          ctx.lineWidth = 1; ctx.strokeStyle = '#888'; ctx.stroke();
        }
      }
    }
    if (l) {
      docT(); ctx.beginPath(); tracePath(ctx, l);
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
      ctx.lineWidth = 1.5; ctx.strokeStyle = ACCENT; ctx.setLineDash([5, 4]); ctx.stroke(); ctx.setLineDash([]);
      if (l.smooth && l.points.length > 2) {
        ctx.beginPath();
        l.points.forEach((p, i) => { const q = S(p); i ? ctx.lineTo(q.x, q.y) : ctx.moveTo(q.x, q.y); });
        if (l.closed) ctx.closePath();
        ctx.lineWidth = 1; ctx.strokeStyle = 'rgba(79,142,247,.4)'; ctx.stroke();
      }
      if (tool === 'select' || tool === 'bend') {   // tangent handles on both sides of each node
        for (const h of handleEnds(l)) {
          if (h.len < 4) continue;
          const q = S(l.points[h.i]), e = S(h), on = h.i === selPoint;
          ctx.beginPath(); ctx.moveTo(q.x, q.y); ctx.lineTo(e.x, e.y);
          ctx.lineWidth = on ? 1.5 : 1; ctx.strokeStyle = on ? '#ff7a45' : 'rgba(255,122,69,.6)'; ctx.stroke();
          const z = on ? 4.5 : 3.5;
          ctx.beginPath(); ctx.moveTo(e.x, e.y - z); ctx.lineTo(e.x + z, e.y); ctx.lineTo(e.x, e.y + z); ctx.lineTo(e.x - z, e.y); ctx.closePath();
          ctx.fillStyle = on ? '#ff7a45' : '#fff'; ctx.fill();
          ctx.lineWidth = 1.2; ctx.strokeStyle = '#ff7a45'; ctx.stroke();
        }
      }
      l.points.forEach((p, i) => {
        const q = S(p), on = i === selPoint;
        ctx.beginPath(); ctx.arc(q.x, q.y, on ? 6.5 : 4.5, 0, Math.PI * 2);
        ctx.fillStyle = on ? ACCENT : '#fff'; ctx.fill();
        ctx.lineWidth = 1.5; ctx.strokeStyle = on ? '#fff' : ACCENT; ctx.stroke();
      });
    }
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    const sf = selFill();
    for (const f of doc.fills) {
      if (!shift && f !== sf) continue;
      const q = S(f), z = f === sf ? 14 : 10, h = z / 2;
      ctx.fillStyle = f.color; ctx.fillRect(q.x - h, q.y - h, z, z);
      ctx.lineWidth = 1;
      ctx.strokeStyle = '#000'; ctx.strokeRect(q.x - h + .5, q.y - h + .5, z - 1, z - 1);
      ctx.strokeStyle = '#fff'; ctx.strokeRect(q.x - h - .5, q.y - h - .5, z + 1, z + 1);
      if (f === sf) { ctx.lineWidth = 2; ctx.strokeStyle = ACCENT; ctx.strokeRect(q.x - h - 3, q.y - h - 3, z + 6, z + 6); }
    }
    if (draft) {
      draft.points.forEach((p, i) => {
        const q = S(p);
        ctx.beginPath(); ctx.arc(q.x, q.y, i === 0 ? 5 : 3.5, 0, Math.PI * 2);
        ctx.fillStyle = '#fff'; ctx.fill(); ctx.lineWidth = 1.5; ctx.strokeStyle = ACCENT; ctx.stroke();
      });
    }
    if ((tool === 'bend' || (drag && drag.type === 'handle')) && mouse) {   // curvature value label
      let label = null, at = null;
      if (drag && drag.type === 'handle') {
        const p = drag.line.points[drag.i];
        label = kLabel(p) + (p.a !== undefined ? ` · ${Math.round(p.a * 180 / Math.PI)}°` : '');
        at = S(p);
      } else if (drag && drag.type === 'bend') {
        label = drag.pt ? kLabel(drag.pt) : `кривизна линии ${(drag.line.tension ?? 1).toFixed(2)}`;
        at = drag.pt ? S(drag.pt) : { x: mouse.sx, y: mouse.sy };
      } else {
        const hp = hitAnyPoint(mouse);
        if (hp) { const p = hp.line.points[hp.i]; label = kLabel(p); at = S(p); }
      }
      if (label) {
        ctx.font = '12px system-ui, sans-serif';
        const w = ctx.measureText(label).width + 10;
        ctx.fillStyle = 'rgba(20,20,24,.9)'; ctx.fillRect(at.x + 10, at.y - 26, w, 18);
        ctx.fillStyle = '#fff'; ctx.fillText(label, at.x + 15, at.y - 13);
      }
    }
    if (shift && !drag && mouse && tool !== 'bend') {   // thickness label of the hovered node
      const hp = hitAnyPoint(mouse);
      if (hp) {
        const p = hp.line.points[hp.i], at = S(p), w = KW(p);
        const label = `толщина ${r2(hp.line.width + 2 * w)} px (${w >= 0 ? '+' : ''}${r2(w)}) · переход ${KS(p).toFixed(2)}`;
        ctx.font = '12px system-ui, sans-serif';
        const tw = ctx.measureText(label).width + 10;
        ctx.fillStyle = 'rgba(20,20,24,.9)'; ctx.fillRect(at.x + 10, at.y - 26, tw, 18);
        ctx.fillStyle = '#fff'; ctx.fillText(label, at.x + 15, at.y - 13);
      }
    }
    if (snapHint) {
      const q = S(snapHint);
      ctx.beginPath(); ctx.arc(q.x, q.y, 9, 0, Math.PI * 2);
      ctx.lineWidth = 2; ctx.strokeStyle = '#ffb02e'; ctx.stroke();
    }
    $('#stZoom').textContent = Math.round(s * 100) + '%';
  }

  // ---------- view ----------
  function resize() {
    const r = stage.getBoundingClientRect();
    dpr = window.devicePixelRatio || 1;
    cw = r.width; ch = r.height;
    view.width = Math.max(1, Math.round(cw * dpr));
    view.height = Math.max(1, Math.round(ch * dpr));
    if (!fitted && cw > 0) { fit(); fitted = true; }
    req();
  }
  function fit() {
    const s = Math.min((cw - 60) / doc.width, (ch - 60) / doc.height, 4);
    vw.s = s > 0 ? s : 1;
    vw.ox = (cw - doc.width * vw.s) / 2;
    vw.oy = (ch - doc.height * vw.s) / 2;
    req();
  }
  function zoomAt(sx, sy, k) {
    const ns = clamp(vw.s * k, 0.02, 64);
    vw.ox = sx - (sx - vw.ox) * ns / vw.s;
    vw.oy = sy - (sy - vw.oy) * ns / vw.s;
    vw.s = ns;
    req();
  }
  new ResizeObserver(resize).observe(stage);

  // ---------- selection & editing ----------
  function select(s) {
    sel = s; selPoint = -1;
    renderPanel(); req();
  }
  function setTool(t) {
    if (draft && t !== 'line') finishDraft(false);
    tool = t;
    document.querySelectorAll('.tool').forEach(b => b.classList.toggle('active', b.dataset.tool === t));
    snapHint = null; preview = null;
    updateCursor(); updateHint(); req();
  }
  function finishDraft(closed) {
    if (draft && draft.points.length >= 2) {
      const pts = draft.points.map(p => ({ x: p.x, y: p.y }));
      const line = { id: uid(), color: cur.lineColor, width: cur.lineWidth, smooth: cur.smooth, closed: closed && pts.length >= 3, points: pts };
      doc.lines.push(line);
      draft = null; preview = null; snapHint = null;
      commit(); markFills();
      select({ type: 'line', id: line.id });   // open its settings panel right away
      return;
    }
    draft = null; preview = null; snapHint = null;
    req();
  }
  function deletePoint(i) {
    const l = selLine();
    if (!l) return;
    if (l.points.length <= 2) { toast('У линии должно остаться минимум 2 точки'); return; }
    l.points.splice(i, 1);
    if (l.closed && l.points.length < 3) l.closed = false;
    selPoint = -1;
    commit(); markFills(); renderPanel();
  }
  function deleteSelected() {
    if (!sel) return;
    if (sel.type === 'line') {
      const l = selLine();
      if (selPoint >= 0) { deletePoint(selPoint); return; }
      doc.lines = doc.lines.filter(x => x !== l);
    } else {
      doc.fills = doc.fills.filter(f => f.id !== sel.id);
    }
    sel = null; selPoint = -1;
    commit(); markFills(); renderPanel();
  }

  // ---------- pointer ----------
  function toDoc(e) {
    const r = view.getBoundingClientRect();
    const sx = e.clientX - r.left, sy = e.clientY - r.top;
    return { sx, sy, x: (sx - vw.ox) / vw.s, y: (sy - vw.oy) / vw.s };
  }
  // Shift+wheel selects the node it thickens only for as long as Shift is held
  let shiftWheelPrev = null;
  function endShiftWheel() {
    if (!shiftWheelPrev) return;
    const p = shiftWheelPrev; shiftWheelPrev = null;
    const same = p.sel && sel && p.sel.type === sel.type && p.sel.id === sel.id;
    if (same) { selPoint = p.selPoint; highlightPointRow(); req(); }
    else select(p.sel && (p.sel.type === 'line' ? doc.lines.some(l => l.id === p.sel.id) : doc.fills.some(f => f.id === p.sel.id)) ? p.sel : null);
  }
  function syncShift(e) {
    if (e.shiftKey !== shift) { shift = e.shiftKey; if (!shift) endShiftWheel(); req(); }
    const hide = e.ctrlKey && e.shiftKey;
    if (hide !== hideUI) { hideUI = hide; req(); }
  }
  const insideDoc = m => m.x >= 0 && m.y >= 0 && m.x < doc.width && m.y < doc.height;

  let downAt = { x: 0, y: 0, sx: 0, sy: 0 };
  view.addEventListener('pointerdown', e => {
    const m = toDoc(e);
    downAt = m;
    syncShift(e);
    shiftWheelPrev = null;   // a click makes the selection deliberate — keep it after Shift is released
    view.setPointerCapture(e.pointerId);
    if (e.button === 1 || (e.button === 0 && space)) {
      e.preventDefault();
      drag = { type: 'pan', sx: m.sx, sy: m.sy, ox: vw.ox, oy: vw.oy };
      updateCursor(); return;
    }
    if (e.button === 2) {
      if (tool === 'line') { if (draft) finishDraft(false); return; }
      const hp = e.shiftKey ? hitAnyPoint(m) : (selLine() && { line: selLine(), i: hitPointIdx(selLine(), m) });
      if (hp && hp.i >= 0) {
        if (selLine() !== hp.line) select({ type: 'line', id: hp.line.id });
        deletePoint(hp.i);
      }
      return;
    }
    if (e.button !== 0) return;

    // Shift: fill markers become visible & clickable in any tool
    if (e.shiftKey) {
      const f = hitFill(m);
      if (f) {
        if (!sel || sel.id !== f.id) select({ type: 'fill', id: f.id });
        drag = { type: 'fill', f, dx: m.x - f.x, dy: m.y - f.y, moved: false };
        return;
      }
      // Shift: every line's nodes are visible — grab any of them
      const hp = tool !== 'bend' && hitAnyPoint(m);
      if (hp) {
        if (selLine() !== hp.line) select({ type: 'line', id: hp.line.id });
        selPoint = hp.i; highlightPointRow();
        drag = { type: 'point', line: hp.line, i: hp.i, moved: false };
        req(); return;
      }
    }

    if (tool === 'line') {
      const p = snap(m);
      if (!draft) { draft = { points: [{ x: p.x, y: p.y }] }; }
      else {
        const last = draft.points[draft.points.length - 1];
        if (screenDist(p, last) < 4) return; // second click of a double-click
        if (draft.points.length >= 3 && screenDist(p, draft.points[0]) < 9) { finishDraft(true); return; }
        draft.points.push({ x: p.x, y: p.y });
      }
      req(); return;
    }

    if (tool === 'bend') {
      const hp = hitAnyPoint(m);
      if (hp) {
        if (selLine() !== hp.line) select({ type: 'line', id: hp.line.id });
        selPoint = hp.i; highlightPointRow();
        const pt = hp.line.points[hp.i];
        drag = { type: 'bend', line: hp.line, pt, sx: m.sx, t0i: KI(pt), t0o: KO(pt), moved: false };
        req(); return;
      }
      const h = hitHandle(selLine(), m);
      if (h) {
        selPoint = h.i; highlightPointRow();
        drag = { type: 'handle', line: selLine(), i: h.i, side: h.side, moved: false };
        req(); return;
      }
      const hl = hitLine(m);
      if (hl) {
        if (selLine() !== hl) select({ type: 'line', id: hl.id });
        else { selPoint = -1; highlightPointRow(); }
        drag = { type: 'bend', line: hl, pt: null, sx: m.sx, t0: hl.tension ?? 1, moved: false };
        req(); return;
      }
      if (sel) select(null);
      return;
    }

    if (tool === 'fill') {
      if (!insideDoc(m)) return;
      if (fillsDirty) computeFills();
      const x = Math.floor(m.x), y = Math.floor(m.y);
      const oi = owner[y * doc.width + x];
      if (oi >= 0 && doc.fills[oi]) {          // region already filled → recolour it
        const f = doc.fills[oi];
        f.color = cur.fillColor;
        select({ type: 'fill', id: f.id });
      } else {
        const f = { id: uid(), x: x + 0.5, y: y + 0.5, color: cur.fillColor, opacity: 1 };
        doc.fills.push(f);
        select({ type: 'fill', id: f.id });
      }
      commit(); markFills(); return;
    }

    // select tool
    const l = selLine();
    if (l) {
      const i = hitPointIdx(l, m);
      if (i >= 0) {
        if (e.altKey) { deletePoint(i); return; }
        selPoint = i;
        drag = { type: 'point', line: l, i, moved: false };
        highlightPointRow(); req(); return;
      }
      const h = hitHandle(l, m);
      if (h) {
        selPoint = h.i; highlightPointRow();
        drag = { type: 'handle', line: l, i: h.i, side: h.side, moved: false };
        req(); return;
      }
    }
    const sf = selFill();
    if (sf && hitFillSquare(sf, m)) {
      drag = { type: 'fill', f: sf, dx: m.x - sf.x, dy: m.y - sf.y, moved: false };
      return;
    }
    const hl = hitLine(m);
    if (hl) {
      if (!l || l !== hl) select({ type: 'line', id: hl.id });
      else { selPoint = -1; highlightPointRow(); req(); }
      drag = { type: 'move', line: hl, lx: m.x, ly: m.y, moved: false };
      return;
    }
    if (sel) select(null);
  });

  view.addEventListener('pointermove', e => {
    const m = toDoc(e);
    mouse = m;
    syncShift(e);
    updateCoords(m);
    if (drag) {
      // drag follows the pointer from the very first pixel; only a move event with no travel at all is ignored
      if (drag.type !== 'pan' && !drag.moved && m.sx === downAt.sx && m.sy === downAt.sy) { req(); return; }
      if (drag.type === 'pan') {
        vw.ox = drag.ox + m.sx - drag.sx; vw.oy = drag.oy + m.sy - drag.sy;
      } else if (drag.type === 'point') {
        const pt = drag.line.points[drag.i];
        if (drag.ox === undefined) { drag.ox = pt.x - downAt.x; drag.oy = pt.y - downAt.y; }   // keep the grab offset
        const p = snap({ x: m.x + drag.ox, y: m.y + drag.oy }, { line: drag.line, i: drag.i });
        pt.x = p.x; pt.y = p.y;
        snapHint = p.snapped ? p : null;
        drag.moved = true; fillsDirty = true;
      } else if (drag.type === 'move') {
        const dx = m.x - drag.lx, dy = m.y - drag.ly;
        if (dx || dy) {
          for (const p of drag.line.points) { p.x = r2(p.x + dx); p.y = r2(p.y + dy); }
          drag.lx = m.x; drag.ly = m.y; drag.moved = true; fillsDirty = true;
        }
      } else if (drag.type === 'handle') {
        dragHandle(drag, m, e.altKey, e.ctrlKey || e.metaKey);
        drag.moved = true; fillsDirty = true;
        syncBendInputs();
      } else if (drag.type === 'bend') {
        const dv = (m.sx - drag.sx) / 80, rk = v => clamp(Math.round(v * 20) / 20, 0, 5);
        if (drag.pt) {   // both sides shift by the same amount; Alt — only "до", Ctrl — only "после"
          if (!(e.ctrlKey || e.metaKey)) setK(drag.pt, 'ti', rk(drag.t0i + dv));
          if (!e.altKey) setK(drag.pt, 'to', rk(drag.t0o + dv));
        } else drag.line.tension = rk(drag.t0 + dv);
        if (!drag.line.smooth) drag.line.smooth = true;
        drag.moved = true; fillsDirty = true;
        syncBendInputs();
      } else if (drag.type === 'fill') {
        drag.f.x = r2(clamp(m.x - drag.dx, 0, doc.width - 0.01));
        drag.f.y = r2(clamp(m.y - drag.dy, 0, doc.height - 0.01));
        drag.moved = true; fillsDirty = true;
      }
      req(); return;
    }
    if (tool === 'line') {
      const p = snap(m);
      preview = { x: p.x, y: p.y };
      snapHint = p.snapped ? p : null;
      req();
    }
    if (tool === 'bend' || shift) req(); // hover label
    updateCursor(m);
  });

  // keep panel inputs in step while bending on the canvas
  function syncBendInputs() {
    const l = selLine();
    if (!l) return;
    panel.querySelectorAll('[data-k=tension]').forEach(x => { if (x !== document.activeElement) x.value = l.tension ?? 1; });
    if (selPoint >= 0) {
      const p = l.points[selPoint];
      for (const key of ['ti', 'to', 'w', 's']) {
        const v = kVal(p, key);
        panel.querySelectorAll(`[data-k=pk_${key}]`).forEach(x => { if (x !== document.activeElement) x.value = v; });
        const row = panel.querySelector(`[data-pi="${selPoint}"][data-c=${key}]`);
        if (row && row !== document.activeElement) row.value = v;
      }
      const rd = panel.querySelector('#resetDir');
      if (rd) rd.disabled = l.points[selPoint].a === undefined;
    }
  }
  let wheelCommit;

  function endDrag() {
    if (!drag) return;
    const moved = drag.moved;
    drag = null; snapHint = null;
    if (moved) { commit(); renderPanel(); }
    updateCursor(mouse); req();
  }
  view.addEventListener('pointerup', endDrag);
  view.addEventListener('pointercancel', endDrag);
  view.addEventListener('pointerleave', () => { if (!drag) { preview = null; snapHint = null; req(); } });
  view.addEventListener('contextmenu', e => e.preventDefault());

  view.addEventListener('dblclick', e => {
    const m = toDoc(e);
    if (tool === 'line') { if (draft && draft.points.length >= 2) finishDraft(false); return; }
    if (tool !== 'select' && tool !== 'bend') return;
    const sl = selLine(), h = sl && hitHandle(sl, m);
    if (h) {   // double-click on a handle end → back to automatic direction
      delete sl.points[h.i].a;
      selPoint = h.i;
      commit(); markFills(); renderPanel();
      return;
    }
    if (tool !== 'select') return;
    const hl = hitLine(m);
    if (!hl) return;
    if (hitPointIdx(hl, m) >= 0) return;
    const q = nearestOnLine(hl, m);
    const at = q.seg + 1;
    hl.points.splice(at, 0, { x: r2(q.x), y: r2(q.y) });
    sel = { type: 'line', id: hl.id };
    selPoint = at;
    commit(); markFills(); renderPanel();
  });

  view.addEventListener('wheel', e => {
    e.preventDefault();
    const m = toDoc(e);
    if (e.shiftKey) {   // Shift: nodes are visible — wheel over a node thickens / thins the line there
      const hp = hitAnyPoint(m);
      if (hp) {
        if (!shiftWheelPrev) shiftWheelPrev = { sel, selPoint };   // restored when Shift is released
        if (selLine() !== hp.line) select({ type: 'line', id: hp.line.id });
        selPoint = hp.i; highlightPointRow();
        const pt = hp.line.points[hp.i];
        const d = e.deltaY || e.deltaX;   // Shift+wheel is often reported as horizontal scroll
        const step = (e.ctrlKey || e.metaKey) ? 2 : 0.5;
        setW(pt, Math.max(-hp.line.width / 2 + 0.25, KW(pt) + (d < 0 ? step : -step)));
        syncBendInputs(); markFills();
        clearTimeout(wheelCommit); wheelCommit = setTimeout(commit, 400);
        return;
      }
    }
    if (tool === 'bend') {
      const hp = hitAnyPoint(m);
      if (hp) {
        if (selLine() !== hp.line) select({ type: 'line', id: hp.line.id });
        selPoint = hp.i; highlightPointRow();
        const pt = hp.line.points[hp.i];
        const dv = e.deltaY < 0 ? 0.1 : -0.1, rk = v => clamp(Math.round(v * 20) / 20, 0, 5);
        if (!(e.ctrlKey || e.metaKey)) setK(pt, 'ti', rk(KI(pt) + dv));
        if (!e.altKey) setK(pt, 'to', rk(KO(pt) + dv));
        hp.line.smooth = true;
        syncBendInputs(); markFills();
        clearTimeout(wheelCommit); wheelCommit = setTimeout(commit, 400);
        return;
      }
    }
    zoomAt(m.sx, m.sy, Math.exp(-e.deltaY * (e.deltaMode === 1 ? 0.05 : 0.0015)));
  }, { passive: false });

  function updateCursor(m) {
    let c = 'default';
    if (drag && drag.type === 'pan') c = 'grabbing';
    else if (space) c = 'grab';
    else if (m && hitHandle(selLine(), m) && !hitAnyPoint(m)) c = 'grab';
    else if (shift && m && tool !== 'bend' && (hitAnyPoint(m) || hitFill(m))) c = 'pointer';
    else if (tool === 'line' || tool === 'fill') c = 'crosshair';
    else if (tool === 'bend') c = m && (hitAnyPoint(m) || hitLine(m)) ? 'ew-resize' : 'default';
    else if (m) {
      const l = selLine();
      if (l && hitPointIdx(l, m) >= 0) c = 'pointer';
      else if (shift && hitFill(m)) c = 'pointer';
      else if (hitLine(m)) c = 'move';
    }
    view.style.cursor = c;
  }
  function updateCoords(m) {
    const x = Math.floor(m.x), y = Math.floor(m.y);
    let t = `${x}, ${y} px`;
    if (doc.unit === 'cm') t += `  (${(m.x / doc.dpi * CM_PER_INCH).toFixed(2)}, ${(m.y / doc.dpi * CM_PER_INCH).toFixed(2)} см)`;
    $('#stCoords').textContent = t;
  }
  function updateHint() {
    const h = {
      select: 'Клик — выбрать линию · Двойной клик по линии — добавить точку · Тяните ромбики на концах касательных — крутизна и направление (Alt — только крутизна, двойной клик — сброс направления) ·Правый клик по точке — удалить · Shift — показать все узлы и точки заливки (Shift + колесо над узлом — толще/тоньше, Ctrl — шаг крупнее) · Колесо — масштаб, Пробел/средняя кнопка — сдвиг',
      line: 'Клик — точка · Правый клик / двойной клик / Enter — закончить · Клик по первой точке — замкнуть · Backspace — убрать последнюю · Esc — отмена',
      bend: 'Тяните точку вправо — изгиб круче, влево — положе (0 = острый угол); Alt — только «до», Ctrl — только «после» · Колесо над точкой — точно · Ромбики — каждая сторона отдельно · Тяните саму линию — кривизна всей линии',
      fill: 'Клик внутри области, ограниченной линиями — залить текущим цветом (повторный клик перекрашивает) · Shift — показать точки заливки',
    };
    $('#stHint').textContent = h[tool];
  }

  // copy of a line placed just above the original and shifted 15 screen px, then selected
  function duplicateLine(l) {
    if (!l) { toast('Выберите линию, чтобы её дублировать'); return; }
    const c = JSON.parse(JSON.stringify(l)), d = 15 / vw.s;
    c.id = uid();
    c.points.forEach(p => { p.x = r2(p.x + d); p.y = r2(p.y + d); });
    doc.lines.splice(doc.lines.indexOf(l) + 1, 0, c);
    selPoint = -1;
    select({ type: 'line', id: c.id });
    commit(); markFills();
  }

  // ---------- keyboard ----------
  const typing = t => t && /^(INPUT|SELECT|TEXTAREA)$/.test(t.tagName) && t.type !== 'checkbox' && t.type !== 'range' && t.type !== 'color';
  window.addEventListener('keydown', e => {
    if (e.key === 'Shift' && !shift) { shift = true; req(); }
    if ((e.key === 'Control' || e.key === 'Shift') && e.ctrlKey && e.shiftKey && !hideUI) { hideUI = true; req(); }
    if ($('#sizeDlg').open) return;
    const ctrl = e.ctrlKey || e.metaKey;
    const inInput = typing(e.target);
    if (ctrl && !inInput) {
      if (e.code === 'KeyZ') { e.preventDefault(); e.shiftKey ? redo() : undo(); return; }
      if (e.code === 'KeyY') { e.preventDefault(); redo(); return; }
    }
    if (ctrl && e.code === 'KeyD') { e.preventDefault(); if (!draft) duplicateLine(selLine()); return; }
    if (ctrl && e.code === 'KeyS') { e.preventDefault(); saveJSON(); return; }
    if (ctrl && e.code === 'KeyO') { e.preventDefault(); $('#fileInput').click(); return; }
    if (inInput || ctrl || e.altKey) return;
    switch (e.code) {
      case 'Space': e.preventDefault(); if (!space) { space = true; updateCursor(); } break;
      case 'KeyV': setTool('select'); break;
      case 'KeyL': setTool('line'); break;
      case 'KeyF': setTool('fill'); break;
      case 'KeyB': setTool('bend'); break;
      case 'Digit0': case 'Numpad0': fit(); break;
      case 'Enter': case 'NumpadEnter': if (draft) finishDraft(false); break;
      case 'Escape':
        if (draft) { draft = null; preview = null; snapHint = null; req(); }
        else if (selPoint >= 0) { selPoint = -1; highlightPointRow(); req(); }
        else select(null);
        break;
      case 'Delete': case 'Backspace':
        e.preventDefault();
        if (draft) { draft.points.pop(); if (!draft.points.length) draft = null; req(); }
        else deleteSelected();
        break;
    }
  });
  window.addEventListener('keyup', e => {
    if (e.key === 'Shift') { shift = false; endShiftWheel(); req(); }
    if ((e.key === 'Control' || e.key === 'Shift') && hideUI) { hideUI = false; req(); }
    if (e.code === 'Space') { space = false; updateCursor(mouse); }
  });
  window.addEventListener('blur', () => { shift = false; space = false; hideUI = false; endShiftWheel(); req(); });

  // ---------- side panel ----------
  function renderPanel() {
    const l = selLine(), f = selFill();
    if (!l && !f) { sel = null; panel.hidden = true; panel.innerHTML = ''; return; }
    panel.hidden = false;
    if (l) {
      const n = l.points.length;
      panel.innerHTML = `
        <div class="ph"><h3>Линия</h3><button class="x" data-act="close" title="Закрыть (Esc)">✕</button></div>
        <div class="row"><label>Цвет</label><input type="color" data-k="color" value="${esc(l.color)}"></div>
        <div class="row"><label>Толщина, px</label>
          <input type="range" min="0.5" max="60" step="0.5" data-k="width" value="${l.width}">
          <input type="number" class="num" min="0.5" max="500" step="0.5" data-k="width" value="${l.width}"></div>
        <div class="row"><label class="wide"><input type="checkbox" data-k="smooth" ${l.smooth ? 'checked' : ''}> Плавная кривая через точки</label></div>
        <div class="row"><label title="Общая кривизна всех изгибов: 0 — ломаная, 1 — обычно, больше — круче">Кривизна</label>
          <input type="range" min="0" max="3" step="0.05" data-k="tension" value="${l.tension ?? 1}">
          <input type="number" class="num" min="0" max="5" step="0.05" data-k="tension" value="${l.tension ?? 1}"></div>
        <h4 id="ptkLabel">${selPoint >= 0 ? 'Точка ' + (selPoint + 1) : 'Точка — (выберите точку)'}</h4>
        ${[['ti', 'До точки', 'Кривизна со стороны предыдущей точки (0 — угол)'], ['to', 'После точки', 'Кривизна со стороны следующей точки (0 — угол)']].map(([key, name, tip]) => {
          const v = selPoint >= 0 ? (key === 'ti' ? KI(l.points[selPoint]) : KO(l.points[selPoint])) : 1, dis = selPoint < 0 ? 'disabled' : '';
          return `<div class="row"><label title="${tip}">${name}</label>
          <input type="range" min="0" max="3" step="0.05" data-k="pk_${key}" value="${v}" ${dis}>
          <input type="number" class="num" min="0" max="5" step="0.05" data-k="pk_${key}" value="${v}" ${dis}></div>`;
        }).join('')}
        ${(() => {
          const v = selPoint >= 0 ? KW(l.points[selPoint]) : 0, dis = selPoint < 0 ? 'disabled' : '';
          return `<div class="row"><label title="Сколько пикселей добавляется к толщине с каждой стороны в этом узле; к соседним узлам толщина меняется плавно. 0 — без утолщения">Утолщение</label>
          <input type="range" min="-10" max="40" step="0.5" data-k="pk_w" value="${v}" ${dis}>
          <input type="number" class="num" min="-500" max="500" step="0.5" data-k="pk_w" value="${v}" ${dis}></div>`;
        })()}
        ${(() => {
          const v = selPoint >= 0 ? KS(l.points[selPoint]) : 1, dis = selPoint < 0 ? 'disabled' : '';
          return `<div class="row"><label title="Насколько плавно толщина предыдущего узла переходит в толщину этого узла (не зависит от кривизны). 1 — плавно по всему отрезку, 0 — без перехода: новая толщина начинается сразу от этого узла">Переход толщ.</label>
          <input type="range" min="0" max="1" step="0.05" data-k="pk_s" value="${v}" ${dis}>
          <input type="number" class="num" min="0" max="1" step="0.05" data-k="pk_s" value="${v}" ${dis}></div>`;
        })()}
        <div class="row btns"><button data-act="resetdir" id="resetDir" title="Вернуть автоматическое направление касательной (или двойной клик по ромбику)" ${selPoint >= 0 && l.points[selPoint].a !== undefined ? '' : 'disabled'}>Сбросить направление касательной</button></div>
        <div class="row"><label class="wide"><input type="checkbox" data-k="closed" ${l.closed ? 'checked' : ''} ${n < 3 ? 'disabled' : ''}> Замкнутая</label></div>
        <div class="row btns">
          <button data-act="up" title="Поднять над другими линиями">Выше</button>
          <button data-act="down" title="Опустить под другие линии">Ниже</button>
          <button data-act="dup" title="Дублировать линию (Ctrl+D)">Копия</button>
        </div>
        <h4>Точки изгиба (${n})</h4>
        <div class="hint">Двойной клик по линии — добавить точку. Перетаскивайте точки на холсте. Удалить точку: ✕, правый клик, Alt+клик или Delete. Колонки: X, Y, кривизна <b>до</b> и <b>после</b> точки (или тяните ромбики касательной; Ctrl — обе стороны сразу), <b>утолщение</b> в px с каждой стороны, <b>переход</b> толщины в узел (0 — сразу, 1 — плавно).</div>
        <div class="pts-head"><span class="idx">#</span><span>X</span><span>Y</span><span class="k">до</span><span class="k">после</span><span class="k">утолщ.</span><span class="k">перех.</span><span class="del"></span></div>
        <ol class="pts">${l.points.map((p, i) => `
          <li data-i="${i}" class="${i === selPoint ? 'sel' : ''}">
            <span class="idx">${i + 1}</span>
            <input type="number" step="any" data-pi="${i}" data-c="x" value="${r1(p.x)}" title="X, px">
            <input type="number" step="any" data-pi="${i}" data-c="y" value="${r1(p.y)}" title="Y, px">
            <input type="number" step="0.05" min="0" max="5" data-pi="${i}" data-c="ti" value="${KI(p)}" class="k" title="Кривизна до точки (0 — угол)">
            <input type="number" step="0.05" min="0" max="5" data-pi="${i}" data-c="to" value="${KO(p)}" class="k" title="Кривизна после точки (0 — угол)">
            <input type="number" step="0.5" min="-500" max="500" data-pi="${i}" data-c="w" value="${KW(p)}" class="k" title="Утолщение в узле: px с каждой стороны (0 — нет)">
            <input type="number" step="0.05" min="0" max="1" data-pi="${i}" data-c="s" value="${KS(p)}" class="k" title="Переход толщины в этот узел: 0 — сразу, 1 — плавно по всему отрезку">
            <button data-act="delpt" data-i="${i}" title="Удалить точку" ${n <= 2 ? 'disabled' : ''}>✕</button>
          </li>`).join('')}</ol>
        <button class="danger" data-act="delete">Удалить линию</button>`;
    } else {
      panel.innerHTML = `
        <div class="ph"><h3>Заливка</h3><button class="x" data-act="close" title="Закрыть (Esc)">✕</button></div>
        <div class="row"><label>Цвет</label><input type="color" data-k="color" value="${esc(f.color)}"></div>
        <div class="row"><label>Непрозр.</label>
          <input type="range" min="0" max="1" step="0.01" data-k="opacity" value="${f.opacity}">
          <span id="opVal">${Math.round(f.opacity * 100)}%</span></div>
        <div class="row"><label>X, px</label><input type="number" step="any" data-k="x" value="${r1(f.x)}" class="num"></div>
        <div class="row"><label>Y, px</label><input type="number" step="any" data-k="y" value="${r1(f.y)}" class="num"></div>
        <div class="row info" id="fillArea">${areaText(f)}</div>
        <div class="row btns"><button data-act="pickcolor" title="Сделать цвет текущим для новых заливок">Цвет → текущий</button></div>
        <div class="hint">Точка заливки заливает всё вокруг себя до ближайших линий. Она невидима — зажмите <b>Shift</b>, чтобы увидеть квадратики всех заливок и перетащить их.</div>
        <button class="danger" data-act="delete">Удалить заливку</button>`;
    }
  }
  function highlightPointRow() {
    panel.querySelectorAll('.pts li').forEach(li => li.classList.toggle('sel', +li.dataset.i === selPoint));
    const l = selLine(), lab = panel.querySelector('#ptkLabel');
    if (!l || !lab) return;
    lab.textContent = selPoint >= 0 ? 'Точка ' + (selPoint + 1) : 'Точка — (выберите точку)';
    const rd = panel.querySelector('#resetDir');
    if (rd) rd.disabled = !(selPoint >= 0 && l.points[selPoint].a !== undefined);
    const p = selPoint >= 0 ? l.points[selPoint] : null;
    for (const key of ['ti', 'to', 'w', 's']) {
      panel.querySelectorAll(`[data-k=pk_${key}]`).forEach(x => {
        x.disabled = !p;
        if (document.activeElement !== x) x.value = p ? kVal(p, key) : (key === 'w' ? 0 : 1);
      });
    }
  }
  panel.addEventListener('input', e => {
    const t = e.target, l = selLine(), f = selFill();
    const obj = l || f;
    if (!obj) return;
    if (t.dataset.pi !== undefined && l) {
      const v = parseFloat(t.value);
      if (!Number.isFinite(v)) return;
      const c = t.dataset.c, pt = l.points[+t.dataset.pi];
      if (c === 'ti' || c === 'to') { setK(pt, c, clamp(v, 0, 5)); l.smooth = true; }
      else if (c === 'w') setW(pt, v);
      else if (c === 's') setS(pt, v);
      else pt[c] = v;
      selPoint = +t.dataset.pi; highlightPointRow();
      markFills(); return;
    }
    const k = t.dataset.k;
    if (!k) return;
    if ((k === 'pk_w' || k === 'pk_s') && l) {
      const v = parseFloat(t.value);
      if (!Number.isFinite(v) || selPoint < 0) return;
      (k === 'pk_w' ? setW : setS)(l.points[selPoint], v);
      syncBendInputs(); markFills(); return;
    }
    if ((k === 'tension' || k === 'pk_ti' || k === 'pk_to') && l) {
      const v = parseFloat(t.value);
      if (!Number.isFinite(v)) return;
      if (k === 'tension') l.tension = clamp(v, 0, 5);
      else if (selPoint >= 0) setK(l.points[selPoint], k.slice(3), clamp(v, 0, 5));
      l.smooth = true;
      const sm = panel.querySelector('[data-k=smooth]'); if (sm) sm.checked = true;
      syncBendInputs(); markFills(); return;
    }
    if (t.type === 'checkbox') obj[k] = t.checked;
    else if (k === 'color') obj[k] = t.value;
    else {
      const v = parseFloat(t.value);
      if (!Number.isFinite(v)) return;
      if (k === 'width') { obj.width = clamp(v, 0.1, 1000); panel.querySelectorAll('[data-k=width]').forEach(x => { if (x !== t) x.value = obj.width; }); }
      else if (k === 'opacity') { obj.opacity = clamp(v, 0, 1); $('#opVal').textContent = Math.round(obj.opacity * 100) + '%'; }
      else if (k === 'x') obj.x = clamp(v, 0, doc.width - 0.01);
      else if (k === 'y') obj.y = clamp(v, 0, doc.height - 0.01);
    }
    markFills();
  });
  panel.addEventListener('change', () => commit());
  panel.addEventListener('focusin', e => {
    const t = e.target;
    if (t.dataset && t.dataset.pi !== undefined) { selPoint = +t.dataset.pi; highlightPointRow(); req(); }
  });
  panel.addEventListener('click', e => {
    const b = e.target.closest('[data-act]');
    const li = e.target.closest('.pts li');
    if (!b) {
      if (li && e.target.tagName !== 'INPUT') { selPoint = +li.dataset.i; highlightPointRow(); req(); }
      return;
    }
    const l = selLine(), f = selFill();
    switch (b.dataset.act) {
      case 'close': select(null); break;
      case 'delete': selPoint = -1; deleteSelected(); break;
      case 'delpt': deletePoint(+b.dataset.i); break;
      case 'resetdir':
        if (l && selPoint >= 0) { delete l.points[selPoint].a; commit(); markFills(); highlightPointRow(); }
        break;
      case 'up': case 'down': {
        const i = doc.lines.indexOf(l), j = b.dataset.act === 'up' ? i + 1 : i - 1;
        if (j < 0 || j >= doc.lines.length) return;
        [doc.lines[i], doc.lines[j]] = [doc.lines[j], doc.lines[i]];
        commit(); markFills(); break;
      }
      case 'dup': duplicateLine(l); break;
      case 'pickcolor':
        cur.fillColor = f.color; $('#curFillColor').value = f.color; toast('Цвет заливки выбран'); break;
    }
  });

  // ---------- toolbar ----------
  document.querySelectorAll('.tool').forEach(b => b.addEventListener('click', () => setTool(b.dataset.tool)));
  $('#curLineColor').addEventListener('input', e => { cur.lineColor = e.target.value; req(); });
  $('#curLineWidth').addEventListener('input', e => { const v = parseFloat(e.target.value); if (v > 0) { cur.lineWidth = v; req(); } });
  $('#curSmooth').addEventListener('change', e => { cur.smooth = e.target.checked; req(); });
  $('#curFillColor').addEventListener('input', e => { cur.fillColor = e.target.value; });
  $('#btnUndo').addEventListener('click', undo);
  $('#btnRedo').addEventListener('click', redo);
  $('#btnFit').addEventListener('click', fit);
  $('#btnSave').addEventListener('click', saveJSON);
  $('#btnOpen').addEventListener('click', () => $('#fileInput').click());
  $('#btnPng').addEventListener('click', exportPNG);
  $('#btnSvg').addEventListener('click', exportSVG);
  $('#btnSize').addEventListener('click', () => openSizeDlg('resize'));
  $('#btnNew').addEventListener('click', () => {
    if ((doc.lines.length || doc.fills.length) && !confirm('Создать новый холст? Несохранённый рисунок будет потерян.')) return;
    openSizeDlg('new');
  });

  function updateDocInfo() {
    $('#docInfo').textContent = doc.unit === 'cm'
      ? `${r2(doc.width / doc.dpi * CM_PER_INCH)} × ${r2(doc.height / doc.dpi * CM_PER_INCH)} см · ${doc.dpi} dpi`
      : `${doc.width} × ${doc.height} px`;
    $('#btnSize').title = `Размер холста: ${doc.width} × ${doc.height} px, ${doc.dpi} dpi`;
  }

  // ---------- canvas size dialog ----------
  const dlg = $('#sizeDlg');
  let dlgMode = 'resize', dlgUnit = 'px';
  const szW = $('#szW'), szH = $('#szH'), szDpi = $('#szDpi'), szUnit = $('#szUnit');
  function dlgPx() {
    const w = parseFloat(szW.value), h = parseFloat(szH.value), dpi = parseFloat(szDpi.value);
    if (!(w > 0 && h > 0 && dpi > 0)) return null;
    return szUnit.value === 'cm'
      ? [Math.round(w / CM_PER_INCH * dpi), Math.round(h / CM_PER_INCH * dpi), dpi]
      : [Math.round(w), Math.round(h), dpi];
  }
  function dlgUpdate() {
    const p = dlgPx();
    const err = $('#szErr');
    err.textContent = '';
    if (!p) { $('#szPx').textContent = ''; return false; }
    const [W, H, dpi] = p;
    $('#szPx').textContent = szUnit.value === 'cm'
      ? `= ${W} × ${H} px`
      : `= ${(W / dpi * CM_PER_INCH).toFixed(2)} × ${(H / dpi * CM_PER_INCH).toFixed(2)} см при ${dpi} dpi`;
    if (W < 1 || H < 1) { err.textContent = 'Слишком маленький размер'; return false; }
    if (W > MAX_SIDE || H > MAX_SIDE || W * H > MAX_PIXELS) {
      err.textContent = `Слишком большой холст (максимум ${MAX_SIDE} px по стороне и ${MAX_PIXELS / 1e6} Мп)`; return false;
    }
    return true;
  }
  function setDlgValues(unit, wPx, hPx, dpi) {
    szUnit.value = unit; dlgUnit = unit; szDpi.value = dpi;
    if (unit === 'cm') { szW.value = r2(wPx / dpi * CM_PER_INCH); szH.value = r2(hPx / dpi * CM_PER_INCH); }
    else { szW.value = wPx; szH.value = hPx; }
  }
  function openSizeDlg(mode) {
    dlgMode = mode;
    $('#sizeTitle').textContent = mode === 'new' ? 'Новый холст' : 'Размер холста';
    $('#szScaleRow').hidden = mode === 'new';
    $('#szScale').checked = false;
    setDlgValues(doc.unit, doc.width, doc.height, doc.dpi);
    $('#szBg').value = mode === 'new' ? '#ffffff' : doc.background;
    dlgUpdate();
    dlg.showModal();
  }
  szUnit.addEventListener('change', () => {
    const w = parseFloat(szW.value), h = parseFloat(szH.value), dpi = parseFloat(szDpi.value) || 96;
    if (dlgUnit === 'px' && szUnit.value === 'cm') { szW.value = r2(w / dpi * CM_PER_INCH); szH.value = r2(h / dpi * CM_PER_INCH); }
    if (dlgUnit === 'cm' && szUnit.value === 'px') { szW.value = Math.round(w / CM_PER_INCH * dpi); szH.value = Math.round(h / CM_PER_INCH * dpi); }
    dlgUnit = szUnit.value;
    dlgUpdate();
  });
  [szW, szH, szDpi].forEach(i => i.addEventListener('input', dlgUpdate));
  dlg.querySelectorAll('[data-preset]').forEach(b => b.addEventListener('click', () => {
    const [u, w, h] = b.dataset.preset.split(',');
    szUnit.value = dlgUnit = u; szW.value = w; szH.value = h;
    if (u === 'cm' && (parseFloat(szDpi.value) || 0) < 150) szDpi.value = 300;
    dlgUpdate();
  }));
  $('#sizeForm').addEventListener('submit', e => {
    if (e.submitter && e.submitter.value === 'ok' && !dlgUpdate()) e.preventDefault();
  });
  dlg.addEventListener('close', () => {
    if (dlg.returnValue !== 'ok') return;
    const p = dlgPx(); if (!p) return;
    const [W, H, dpi] = p;
    const unit = szUnit.value, bg = $('#szBg').value;
    if (dlgMode === 'new') {
      doc = makeDoc(W, H, unit, dpi, bg);
      sel = null; selPoint = -1; draft = null;
      history = []; hIndex = -1;
      commit(); afterDocReplaced(); fit();
      return;
    }
    if ($('#szScale').checked) {
      const kx = W / doc.width, ky = H / doc.height, kw = (kx + ky) / 2;
      for (const l of doc.lines) { l.width = r2(l.width * kw); for (const pt of l.points) { pt.x = r2(pt.x * kx); pt.y = r2(pt.y * ky); if (pt.w) pt.w = r2(pt.w * kw); } }
      for (const f of doc.fills) { f.x = r2(f.x * kx); f.y = r2(f.y * ky); }
    }
    for (const f of doc.fills) { f.x = clamp(f.x, 0, W - 0.01); f.y = clamp(f.y, 0, H - 0.01); }
    Object.assign(doc, { width: W, height: H, unit, dpi, background: bg });
    commit(); afterDocReplaced(); fit();
  });

  // ---------- save / load ----------
  function serialize() {
    return {
      format: 'lineart', version: 3,
      width: doc.width, height: doc.height, unit: doc.unit, dpi: doc.dpi, background: doc.background,
      lines: doc.lines.map(l => ({
        color: l.color, width: l.width, smooth: l.smooth, closed: l.closed, tension: l.tension ?? 1,
        // [x, y] | [x, y, curvatureBefore, curvatureAfter] | [x, y, before, after, handleAngleRad | null]
        // | [x, y, before, after, angle | null, thickening]   (thickening: px added on each side, default 0)
        // | [x, y, before, after, angle | null, thickening, widthTransition]   (0 — step at this node, 1 — smooth, default 1)
        points: l.points.map(p => {
          const out = [r2(p.x), r2(p.y)], hasA = p.a !== undefined, w = KW(p), hs = KS(p) !== 1;
          if (hs || w || hasA || KI(p) !== 1 || KO(p) !== 1) out.push(r2(KI(p)), r2(KO(p)));
          if (hs || w || hasA) out.push(hasA ? Math.round(p.a * 1e4) / 1e4 : null);
          if (hs || w) out.push(r2(w));
          if (hs) out.push(r2(KS(p)));
          return out;
        }),
      })),
      fills: doc.fills.map(f => ({ x: r2(f.x), y: r2(f.y), color: f.color, opacity: f.opacity })),
    };
  }
  function normalize(o) {
    if (!o || typeof o !== 'object') throw new Error('файл не содержит объект JSON');
    const W = Math.round(+o.width), H = Math.round(+o.height);
    if (!(W >= 1 && H >= 1 && W <= MAX_SIDE && H <= MAX_SIDE && W * H <= MAX_PIXELS)) throw new Error('неверный размер холста');
    const num = (v, d) => Number.isFinite(+v) && v !== null && v !== '' ? +v : d;
    const d = makeDoc(W, H, o.unit === 'cm' ? 'cm' : 'px', clamp(num(o.dpi, 96), 1, 2400), isHex(o.background) ? o.background : '#ffffff');
    const v2 = num(o.version, 1) >= 2;
    for (const l of Array.isArray(o.lines) ? o.lines : []) {
      if (!l || !Array.isArray(l.points)) continue;
      const pts = l.points.map(p => {
        // v2 arrays: [x, y, before, after, angle]; v1 arrays: [x, y, curvature, angle] (same both sides)
        let q, ti, to, w, sv;
        if (Array.isArray(p)) {
          if (v2) { q = { x: +p[0], y: +p[1], a: p[4] }; ti = p[2]; to = p[3]; w = p[5]; sv = p[6]; }
          else { q = { x: +p[0], y: +p[1], a: p[3] }; ti = to = p[2]; }
        } else {
          p = p || {};
          q = { x: +p.x, y: +p.y, a: p.a }; ti = p.ti ?? p.t; to = p.to ?? p.t; w = p.w; sv = p.s;
        }
        setK(q, 'ti', clamp(num(ti, 1), 0, 5));
        setK(q, 'to', clamp(num(to, 1), 0, 5));
        const wv = clamp(num(w, 0), -500, 500);
        if (wv) q.w = wv;
        setS(q, num(sv, 1));
        if (q.a !== undefined && q.a !== null && Number.isFinite(+q.a)) q.a = +q.a; else delete q.a;
        return q;
      }).filter(p => Number.isFinite(p.x) && Number.isFinite(p.y));
      if (pts.length < 2) continue;
      d.lines.push({
        id: uid(), color: isHex(l.color) ? l.color : '#000000', width: clamp(num(l.width, 2), 0.1, 1000),
        tension: clamp(num(l.tension, 1), 0, 5),
        smooth: l.smooth === undefined ? true : !!l.smooth, closed: !!l.closed && pts.length >= 3, points: pts,
      });
    }
    for (const f of Array.isArray(o.fills) ? o.fills : []) {
      if (!f || !Number.isFinite(+f.x) || !Number.isFinite(+f.y)) continue;
      d.fills.push({ id: uid(), x: clamp(+f.x, 0, W - 0.01), y: clamp(+f.y, 0, H - 0.01), color: isHex(f.color) ? f.color : '#808080', opacity: clamp(num(f.opacity, 1), 0, 1) });
    }
    return d;
  }
  let fileName = 'drawing';
  async function saveJSON() {
    const text = JSON.stringify(serialize(), null, 2);
    if (window.showSaveFilePicker) {
      try {
        const h = await window.showSaveFilePicker({ suggestedName: fileName + '.json', types: [{ description: 'LineArt JSON', accept: { 'application/json': ['.json'] } }] });
        const w = await h.createWritable(); await w.write(text); await w.close();
        fileName = h.name.replace(/\.json$/i, '');
        toast('Сохранено: ' + h.name); return;
      } catch (e) { if (e.name === 'AbortError') return; }
    }
    download(new Blob([text], { type: 'application/json' }), fileName + '.json');
  }
  function download(blob, name) {
    const a = document.createElement('a');
    a.href = URL.createObjectURL(blob); a.download = name;
    document.body.appendChild(a); a.click(); a.remove();
    setTimeout(() => URL.revokeObjectURL(a.href), 2000);
  }
  $('#fileInput').addEventListener('change', async e => {
    const file = e.target.files[0];
    e.target.value = '';
    if (!file) return;
    try {
      const d = normalize(JSON.parse(await file.text()));
      doc = d; sel = null; selPoint = -1; draft = null;
      fileName = file.name.replace(/\.json$/i, '') || 'drawing';
      history = []; hIndex = -1;
      commit(); afterDocReplaced(); fit();
      toast(`Загружено: ${file.name}`);
    } catch (err) {
      alert('Не удалось открыть файл: ' + err.message);
    }
  });
  // ---------- SVG export ----------
  // Lines become Bézier paths. Fills are flood-fill regions, so their outline is traced from the
  // pixel mask (the region already reaches under the stroke, so the traced edge is hidden by it).
  function lineToD(l) {
    const segs = segments(l);
    if (!segs.length) return '';
    const f = v => r2(v);
    let d = `M${f(segs[0][0].x)} ${f(segs[0][0].y)}`;
    for (const s of segs) {
      d += s[0] === s[1] && s[2] === s[3]
        ? `L${f(s[3].x)} ${f(s[3].y)}`
        : `C${f(s[1].x)} ${f(s[1].y)} ${f(s[2].x)} ${f(s[2].y)} ${f(s[3].x)} ${f(s[3].y)}`;
    }
    if (l.closed && l.points.length >= 3) d += 'Z';
    return d;
  }
  function simplifyOpen(pts, eps) {
    const n = pts.length;
    if (n < 3) return pts.slice();
    const keep = new Uint8Array(n); keep[0] = keep[n - 1] = 1;
    const stack = [[0, n - 1]], e2 = eps * eps;
    while (stack.length) {
      const [a, b] = stack.pop();
      const ax = pts[a][0], ay = pts[a][1], dx = pts[b][0] - ax, dy = pts[b][1] - ay, L = dx * dx + dy * dy;
      let best = -1, bd = e2;
      for (let i = a + 1; i < b; i++) {
        const px = pts[i][0] - ax, py = pts[i][1] - ay;
        const t = L ? clamp((px * dx + py * dy) / L, 0, 1) : 0;
        const qx = px - t * dx, qy = py - t * dy, d = qx * qx + qy * qy;
        if (d > bd) { bd = d; best = i; }
      }
      if (best >= 0) { keep[best] = 1; stack.push([a, best], [best, b]); }
    }
    return pts.filter((_, i) => keep[i]);
  }
  function simplifyClosed(pts, eps) {
    if (pts.length < 5) return pts;
    let far = 0, fd = -1;
    for (let i = 1; i < pts.length; i++) {
      const d = (pts[i][0] - pts[0][0]) ** 2 + (pts[i][1] - pts[0][1]) ** 2;
      if (d > fd) { fd = d; far = i; }
    }
    const a = simplifyOpen(pts.slice(0, far + 1), eps);
    const b = simplifyOpen(pts.slice(far).concat([pts[0]]), eps);
    return a.slice(0, -1).concat(b.slice(0, -1));
  }
  function fillOutlines() {
    const W = doc.width, H = doc.height, N = W * H;
    if (!doc.fills.length) return [];
    computeFills();
    // who owns each pixel in the final picture (later fills overwrite earlier ones, as on screen)
    const last = new Int32Array(N).fill(-1);
    doc.fills.forEach((f, fi) => {
      const sx = Math.floor(f.x), sy = Math.floor(f.y);
      if (sx < 0 || sy < 0 || sx >= W || sy >= H) return;
      const { n } = flood(sx, sy, W, H);
      for (let k = 0; k < n; k++) last[region[k]] = fi;
    });
    // directed boundary edges (clockwise around the inside), one map per fill: vertex → next vertices
    const maps = doc.fills.map(() => new Map());
    const V1 = W + 1;
    const add = (m, a, b) => { let l = m.get(a); if (!l) m.set(a, l = []); l.push(b); };
    for (let y = 0, i = 0; y < H; y++) {
      for (let x = 0; x < W; x++, i++) {
        const fi = last[i];
        if (fi < 0) continue;
        const m = maps[fi];
        if (y === 0 || last[i - W] !== fi) add(m, y * V1 + x, y * V1 + x + 1);
        if (x === W - 1 || last[i + 1] !== fi) add(m, y * V1 + x + 1, (y + 1) * V1 + x + 1);
        if (y === H - 1 || last[i + W] !== fi) add(m, (y + 1) * V1 + x + 1, (y + 1) * V1 + x);
        if (x === 0 || last[i - 1] !== fi) add(m, (y + 1) * V1 + x, y * V1 + x);
      }
    }
    return maps.map(m => {
      let d = '';
      for (const [start, list] of m) {
        while (list.length) {
          const loop = [start];
          let cur = list.pop();
          while (cur !== start) { loop.push(cur); cur = m.get(cur).pop(); }
          // to coordinates, dropping vertices on straight runs
          let pts = loop.map(v => [v % V1, Math.floor(v / V1)]);
          pts = pts.filter((p, k) => {
            const a = pts[(k - 1 + pts.length) % pts.length], b = pts[(k + 1) % pts.length];
            return (p[0] - a[0]) * (b[1] - p[1]) !== (p[1] - a[1]) * (b[0] - p[0]);
          });
          if (pts.length < 3) continue;
          pts = simplifyClosed(pts, 0.5);   // small enough that the outline stays under the stroke
          d += 'M' + pts.map(p => `${p[0]} ${p[1]}`).join('L') + 'Z';
        }
      }
      return d;
    });
  }
  function buildSVG() {
    const W = doc.width, H = doc.height;
    const size = doc.unit === 'cm'
      ? `width="${r2(W / doc.dpi * CM_PER_INCH)}cm" height="${r2(H / doc.dpi * CM_PER_INCH)}cm"`
      : `width="${W}" height="${H}"`;
    const out = [`<?xml version="1.0" encoding="UTF-8"?>`,
      `<svg xmlns="http://www.w3.org/2000/svg" ${size} viewBox="0 0 ${W} ${H}">`,
      `<rect width="${W}" height="${H}" fill="${doc.background}"/>`];
    const fills = fillOutlines();
    if (fills.some(Boolean)) {
      out.push('<g id="fills" stroke="none" fill-rule="nonzero">');
      doc.fills.forEach((f, fi) => {
        if (!fills[fi]) return;
        const op = clamp(f.opacity, 0, 1);
        out.push(`<path fill="${f.color}"${op < 1 ? ` fill-opacity="${op}"` : ''} d="${fills[fi]}"/>`);
      });
      out.push('</g>');
    }
    out.push('<g id="lines" fill="none" stroke-linecap="round" stroke-linejoin="round">');
    for (const l of doc.lines) {
      if (l.points.length < 2) continue;
      if (isThick(l)) {   // variable width → filled outline (same pieces as on screen)
        const { quads, discs } = thickShape(l), f = r2;
        let d = '';
        for (const q of quads) d += `M${f(q[0])} ${f(q[1])}L${f(q[2])} ${f(q[3])}L${f(q[4])} ${f(q[5])}L${f(q[6])} ${f(q[7])}Z`;
        for (const [x, y, r] of discs) d += `M${f(x + r)} ${f(y)}A${f(r)} ${f(r)} 0 1 1 ${f(x - r)} ${f(y)}A${f(r)} ${f(r)} 0 1 1 ${f(x + r)} ${f(y)}Z`;
        out.push(`<path fill="${l.color}" stroke="none" fill-rule="nonzero" d="${d}"/>`);
        continue;
      }
      const d = lineToD(l);
      if (d) out.push(`<path stroke="${l.color}" stroke-width="${l.width}" d="${d}"/>`);
    }
    out.push('</g>', '</svg>');
    return out.join('\n');
  }
  function exportSVG() {
    try {
      download(new Blob([buildSVG()], { type: 'image/svg+xml' }), fileName + '.svg');
    } catch (err) {
      alert('Не удалось экспортировать SVG: ' + err.message);
    }
  }

  function exportPNG() {
    if (fillsDirty) computeFills();
    const c = document.createElement('canvas');
    c.width = doc.width; c.height = doc.height;
    const x = c.getContext('2d');
    x.fillStyle = doc.background; x.fillRect(0, 0, c.width, c.height);
    x.drawImage(fillCanvas, 0, 0);
    for (const l of doc.lines) strokeLine(x, l);
    c.toBlob(b => download(b, fileName + '.png'), 'image/png');
  }

  // ---------- toast ----------
  let toastTimer;
  function toast(msg) {
    const t = $('#toast');
    t.textContent = msg; t.hidden = false;
    clearTimeout(toastTimer);
    toastTimer = setTimeout(() => { t.hidden = true; }, 2200);
  }

  // ---------- init ----------
  try {
    const saved = localStorage.getItem(STORAGE_KEY);
    if (saved) {
      const o = JSON.parse(saved);
      // autosave keeps ids; normalize regenerates them, which is fine
      doc = normalize({ ...o, lines: (o.lines || []).map(l => ({ ...l })), fills: o.fills || [] });
    }
  } catch (e) { doc = makeDoc(800, 600); }
  $('#curLineColor').value = cur.lineColor;
  $('#curFillColor').value = cur.fillColor;
  commit();
  updateDocInfo();
  setTool('select');
  resize();
})();
