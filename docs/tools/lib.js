// Slide-building library for the ladder-cat explainer deck(s).
//
// Design goals
//  * Content is DATA (see ./content/*.js); layout is CODE (this file).
//  * Every layout is reusable, so per-module decks can be generated from the same content.
//  * A text-fit estimator warns at build time when text probably overflows its box,
//    so layout problems are found without needing to render.
//
// Slide canvas: LAYOUT_WIDE, 13.333in x 7.5in.

const pptxgen = require("pptxgenjs");

// ---------------------------------------------------------------- palette & fonts
const C = {
  bg: "F5F3EE", ink: "14213D", muted: "5B6478", line: "CFD4DC", card: "FFFFFF",
  orange: "E8590C", orangeBg: "FDEBDD",
  blue: "1D4ED8", blueBg: "E3EBFD",
  teal: "0F766E", tealBg: "DCF1EE",
  purple: "6D28D9", purpleBg: "ECE4FB",
  gold: "A16207", goldBg: "FBF0D5",
  crimson: "BE123C", crimsonBg: "FCE4EA",
  slate: "334155", slateBg: "E5E9F0",
  green: "15803D", greenBg: "DDF3E4",
  red: "B91C1C", redBg: "FBE4E4",
  code: "101827", codeInk: "E5E7EB", codeMuted: "8A94A8", codeKw: "7CB7FF", codeHi: "FBBF24",
  white: "FFFFFF",
};
const F = { head: "Trebuchet MS", body: "Calibri", mono: "Consolas" };

const W = 13.333, H = 7.5, MX = 0.6, CW = W - 2 * MX; // content width 12.133
const BODY_TOP = 1.75;

let P = null; // current pptxgen instance
const warnings = [];
let curId = "?";

// ---------------------------------------------------------------- text estimation
function plain(s) { return String(s).replace(/\*\*/g, "").replace(/(^|[^*])\*([^*\s][^*]*)\*/g, "$1$2").replace(/`/g, ""); }
function charW(font, bold) {
  if (font === F.mono) return 0.6;
  if (font === F.head) return bold ? 0.6 : 0.56;
  return bold ? 0.53 : 0.5;
}
// Estimate wrapped height (inches) of paragraphs of plain text.
function estimate(paras, wIn, size, font, bold, bulleted, spaceAfterPt) {
  const usable = Math.max(0.3, wIn - (bulleted ? 0.28 : 0));
  const perLine = Math.max(4, Math.floor((usable * 72) / (size * charW(font, bold))));
  let lines = 0;
  for (const p of paras) {
    const t = plain(p);
    // word-wrap simulation
    let cur = 0, l = 1;
    for (const word of t.split(/\s+/)) {
      const n = word.length;
      if (cur === 0) cur = n;
      else if (cur + 1 + n <= perLine) cur += 1 + n;
      else { l++; cur = n; }
    }
    lines += l;
  }
  return (lines * size * 1.2) / 72 + (paras.length * (spaceAfterPt || 0)) / 72;
}
function checkFit(label, paras, w, h, size, font, bold, bulleted, margin, spaceAfter) {
  const m = ((margin || 0) * 2) / 72;
  const need = estimate(paras, w - m, size, font, bold, bulleted, spaceAfter) + m;
  if (need > h * 1.03) {
    warnings.push(`[fit] ${curId} ${label}: needs ~${need.toFixed(2)}in, box ${h.toFixed(2)}in (${size}pt)`);
  }
}

// Largest font size in [min,max] whose estimated height fits (with headroom) in a w x h box.
function fitSize(items, w, h, o) {
  const arr = Array.isArray(items) ? items : [items];
  const font = o.font || F.body, m = ((o.margin === undefined ? 4 : o.margin) * 2) / 72;
  for (let sz = o.max; sz >= o.min; sz -= 0.5) {
    const need = estimate(arr, w - m, sz, font, o.bold, !!o.bullet, o.space === undefined ? 6 : o.space) + m;
    if (need <= h * (o.fill || 0.92)) return sz;
  }
  return o.min;
}

// ---------------------------------------------------------------- rich text
// **bold**  `code`  (everything else plain)
function runs(str, base) {
  const out = [];
  const re = /(\*\*[^*]+\*\*|\*[^*\s][^*]*\*|`[^`]+`)/g;
  let last = 0, m;
  const s = String(str);
  while ((m = re.exec(s))) {
    if (m.index > last) out.push({ text: s.slice(last, m.index), options: { ...base } });
    const tok = m[0];
    if (tok.startsWith("**")) out.push({ text: tok.slice(2, -2), options: { ...base, bold: true } });
    else if (tok.startsWith("*")) out.push({ text: tok.slice(1, -1), options: { ...base, italic: true } });
    else out.push({ text: tok.slice(1, -1), options: { ...base, fontFace: F.mono, color: base.codeColor || C.orange, fontSize: (base.fontSize || 14) - 1 } });
    last = m.index + tok.length;
  }
  if (last < s.length) out.push({ text: s.slice(last), options: { ...base } });
  if (!out.length) out.push({ text: "", options: { ...base } });
  return out;
}

// Paragraph list -> pptx text runs. Items starting with "- " become level-1 bullets.
function paraRuns(items, o) {
  const res = [];
  items.forEach((raw, i) => {
    let t = raw, lvl = 0;
    if (t.startsWith("- ")) { lvl = 1; t = t.slice(2); }
    const base = {
      fontFace: o.font || F.body, fontSize: lvl ? (o.size || 14) - 1 : o.size || 14,
      color: o.color || C.ink, bold: !!o.bold, italic: !!o.italic, codeColor: o.codeColor,
    };
    const rs = runs(t, base);
    // pptxgenjs emits paragraph properties once PER RUN and the last run wins, so every run of
    // a paragraph must carry the same paragraph-level options.
    rs.forEach((r) => {
      const op = r.options;
      if (o.bullet) op.bullet = o.bulletType ? { type: o.bulletType } : { indent: 16 };
      if (o.bullet && lvl) op.indentLevel = 1;
      if (o.align) op.align = o.align;
      op.paraSpaceAfter = o.space === undefined ? 6 : o.space;
    });
    rs[rs.length - 1].options.breakLine = i < items.length - 1;
    res.push(...rs);
  });
  return res;
}

// Add text (single string or array of paragraphs) with fit-checking.
function T(s, items, o) {
  const arr = Array.isArray(items) ? items : [items];
  if (o.auto) o = { ...o, size: fitSize(arr, o.w, o.h, { min: o.auto[0], max: o.auto[1], font: o.font, bold: o.bold, bullet: o.bullet, margin: o.margin, space: o.space }) };
  const size = o.size || 14, font = o.font || F.body;
  checkFit(o.label || plain(arr[0]).slice(0, 28), arr, o.w, o.h, size, font, o.bold, !!o.bullet, o.margin === undefined ? 4 : o.margin, o.space === undefined ? 6 : o.space);
  const opts = {
    x: o.x, y: o.y, w: o.w, h: o.h, valign: o.valign || "top", margin: o.margin === undefined ? 4 : o.margin,
    align: o.align || "left", fit: "none",
  };
  if (o.fill) opts.fill = { color: o.fill };
  if (o.line) opts.line = { color: o.line, width: o.lineW || 1 };
  if (o.shape) opts.shape = o.shape;
  if (o.rectRadius) opts.rectRadius = o.rectRadius;
  if (o.shadow) opts.shadow = shadow();
  s.addText(paraRuns(arr, o), opts);
}

const shadow = () => ({ type: "outer", color: "000000", blur: 6, offset: 2, angle: 90, opacity: 0.12 });

// ---------------------------------------------------------------- drawing primitives
const D = {};
D.rect = (s, x, y, w, h, fill, line, lw) =>
  s.addShape(P.shapes.RECTANGLE, { x, y, w, h, fill: { color: fill }, line: line ? { color: line, width: lw || 1 } : { color: fill, width: 0 } });
D.oval = (s, x, y, w, h, fill, line, lw, transparency) =>
  s.addShape(P.shapes.OVAL, { x, y, w, h, fill: fill ? { color: fill, transparency: transparency || 0 } : { type: "none" }, line: line ? { color: line, width: lw || 1.5 } : { color: fill || C.bg, width: 0 } });
D.text = (s, str, x, y, w, h, o = {}) => T(s, str, { x, y, w, h, ...o });
// Labelled box. `title` bold, `sub` regular (both rich text).
D.box = (s, x, y, w, h, title, sub, o = {}) => {
  const items = [];
  if (title) items.push(title);
  if (sub) (Array.isArray(sub) ? sub : [sub]).forEach((t) => items.push(t));
  const size = o.size || 14;
  const rs = [];
  items.forEach((t, i) => {
    const isTitle = i === 0 && title;
    const base = { fontFace: o.font || F.body, fontSize: isTitle ? size + (o.titleBoost === undefined ? 1 : o.titleBoost) : size - 1, color: isTitle ? (o.titleColor || o.color || C.ink) : (o.subColor || o.color || C.ink), bold: isTitle, align: o.align || "center" };
    const r = runs(t, base);
    r.forEach((q) => { q.options.paraSpaceAfter = 2; });
    r[r.length - 1].options.breakLine = i < items.length - 1;
    rs.push(...r);
  });
  checkFit(`box "${plain(items[0] || "").slice(0, 20)}"`, items, w, h, size, o.font || F.body, false, false, 4, 2);
  s.addText(rs, {
    x, y, w, h, shape: o.round ? P.shapes.ROUNDED_RECTANGLE : P.shapes.RECTANGLE, rectRadius: o.round ? 0.08 : undefined,
    fill: { color: o.fill || C.card }, line: { color: o.line || o.fill || C.line, width: o.lineW || 1 },
    valign: o.valign || "middle", margin: 4, align: o.align || "center", fit: "none",
    shadow: o.shadow ? shadow() : undefined, dashType: o.dash ? "dash" : undefined,
  });
};
// Arrow from (x1,y1) to (x2,y2). Optional label centred on the midpoint.
D.arrow = (s, x1, y1, x2, y2, o = {}) => {
  const dx = x2 - x1, dy = y2 - y1;
  s.addShape(P.shapes.LINE, {
    x: Math.min(x1, x2), y: Math.min(y1, y2), w: Math.abs(dx), h: Math.abs(dy),
    flipH: dx < 0, flipV: dy < 0,
    line: { color: o.color || C.muted, width: o.width || 2, endArrowType: o.noHead ? undefined : "triangle", beginArrowType: o.both ? "triangle" : undefined, dashType: o.dash ? "dash" : undefined },
  });
  if (o.label) {
    const lw = o.labelW || 1.6, lh = o.labelH || 0.3;
    const horiz = Math.abs(dx) >= Math.abs(dy);
    const mx = (x1 + x2) / 2, my = (y1 + y2) / 2;
    T(s, o.label, { x: horiz ? mx - lw / 2 : mx + 0.08, y: horiz ? my - lh - 0.03 : my - lh / 2, w: lw, h: lh, size: o.labelSize || 11, color: o.labelColor || C.muted, italic: true, align: horiz ? "center" : "left", margin: 0, space: 0 });
  }
};
D.pill = (s, x, y, w, h, text, fill, color, size) =>
  T(s, text, { x, y, w, h, shape: P.shapes.ROUNDED_RECTANGLE, rectRadius: 0.12, fill, color: color || C.white, bold: true, size: size || 11, align: "center", valign: "middle", margin: 2, space: 0, font: F.body });
D.badge = (s, x, y, d, text, fill) =>
  T(s, text, { x, y, w: d, h: d, shape: P.shapes.OVAL, fill: fill || C.orange, color: C.white, bold: true, size: d > 0.4 ? 14 : 11, align: "center", valign: "middle", margin: 0, space: 0, font: F.head });
D.code = (s, lines, x, y, w, h, o = {}) => codeBlock(s, lines, x, y, w, h, o);
// Euler diagram: small oval inside big oval, each with a label.
D.nested = (s, x, y, w, h, bigLabel, smallLabel, col, o = {}) => {
  D.oval(s, x, y, w, h, o.bigFill || C.card, col, 2);
  T(s, bigLabel, { x: x + 0.2, y: y + h * 0.13, w: w - 0.4, h: 0.4, size: o.size || 12, bold: true, color: col, align: "center", margin: 0, space: 0, label: "nested.big" });
  const sw = w * 0.52, sh = h * 0.42;
  D.oval(s, x + (w - sw) / 2, y + h * 0.4, sw, sh * 0.95, o.smallFill || col, col, 1.5, o.smallFill ? 0 : 75);
  T(s, smallLabel, { x: x + (w - sw) / 2 + 0.1, y: y + h * 0.4, w: sw - 0.2, h: sh * 0.95, size: (o.size || 12) - 0.5, color: C.ink, align: "center", valign: "middle", margin: 0, space: 0, label: "nested.small" });
};

// A chain of boxes left->right with labelled arrows. Returns node centres.
D.chain = (s, nodes, x, y, w, h, o = {}) => {
  const n = nodes.length, gap = o.gap || 0.7;
  const bw = (w - gap * (n - 1)) / n;
  nodes.forEach((nd, i) => {
    const bx = x + i * (bw + gap);
    D.box(s, bx, y, bw, h, nd.t, nd.s, { fill: nd.fill || o.fill || C.card, line: nd.line || o.line || C.line, color: nd.color || o.color || C.ink, size: o.size || 14, shadow: true, round: true });
    if (i < n - 1) D.arrow(s, bx + bw + 0.06, y + h / 2, bx + bw + gap - 0.06, y + h / 2, { label: (o.edges || [])[i], labelW: gap + 0.5, color: o.arrow || C.muted });
  });
};

// ---------------------------------------------------------------- code block
const KW = /\b(def|theorem|structure|inductive|abbrev|instance|where|fun|by|example|import|namespace|end|lemma|variable|open|deriving|match|with|if|then|else|let|in|have|show|exact|intro|decide|simp|omega|rfl)\b/g;
function codeLine(line, size) {
  // split comment
  let code = line, cmt = "";
  const ci = line.indexOf("--");
  if (ci >= 0) { code = line.slice(0, ci); cmt = line.slice(ci); }
  const out = [];
  let last = 0, m;
  KW.lastIndex = 0;
  while ((m = KW.exec(code))) {
    if (m.index > last) out.push({ text: code.slice(last, m.index), options: { color: C.codeInk } });
    out.push({ text: m[0], options: { color: C.codeKw, bold: true } });
    last = m.index + m[0].length;
  }
  if (last < code.length) out.push({ text: code.slice(last), options: { color: C.codeInk } });
  if (cmt) out.push({ text: cmt, options: { color: C.codeMuted, italic: true } });
  if (!out.length) out.push({ text: " ", options: { color: C.codeInk } });
  out.forEach((r) => { r.options.fontFace = F.mono; r.options.fontSize = size; });
  return out;
}
function codeBlock(s, lines, x, y, w, h, o = {}) {
  const arr = Array.isArray(lines) ? lines : String(lines).split("\n");
  const hdr = o.title ? 0.34 : 0;
  const longest0 = Math.max(...arr.map((l) => l.length));
  let size = o.size;
  if (o.auto !== false) {
    size = 10;
    for (let sz = o.max || 14; sz >= 10; sz -= 0.5) {
      const fitsW = Math.floor(((w - 0.3) * 72) / (sz * 0.6)) >= longest0;
      const fitsH = (arr.length * sz * 1.25) / 72 + 0.3 + hdr <= h;
      if (fitsW && fitsH) { size = sz; break; }
    }
  }
  size = size || 12;
  if (o.shrink !== false) h = Math.min(h, Math.max(h * 0.55, hdr + (arr.length * size * 1.3) / 72 + 0.35));
  D.rect(s, x, y, w, h, C.code);
  if (o.title) {
    D.rect(s, x, y, w, hdr, "1F2A3F");
    T(s, o.title, { x: x + 0.1, y, w: w - 0.2, h: hdr, size: 10, font: F.mono, color: C.codeMuted, valign: "middle", margin: 0, space: 0 });
  }
  // fit check: monospace
  const innerW = w - 0.3;
  const perLine = Math.floor((innerW * 72) / (size * 0.6));
  const longest = Math.max(...arr.map((l) => l.length));
  if (longest > perLine) warnings.push(`[fit] ${curId} code: line of ${longest} chars > ${perLine} fits at ${size}pt`);
  const need = (arr.length * size * 1.2) / 72 + 0.2;
  if (need > h - hdr) warnings.push(`[fit] ${curId} code: ${arr.length} lines need ${need.toFixed(2)}in > ${(h - hdr).toFixed(2)}in`);
  const rs = [];
  arr.forEach((ln, i) => {
    const r = codeLine(ln, size);
    r[0].options.paraSpaceAfter = 0;
    r[r.length - 1].options.breakLine = i < arr.length - 1;
    rs.push(...r);
  });
  s.addText(rs, { x: x + 0.1, y: y + hdr + 0.08, w: w - 0.2, h: h - hdr - 0.12, valign: "top", margin: 2, fit: "none", align: "left" });
}

// ---------------------------------------------------------------- frame
const PARTS = {
  intro: { name: "INTRODUCTION", color: C.ink },
  A: { name: "PART A · FOUNDATIONS", color: C.blue },
  B: { name: "PART B · HIERARCHY", color: C.teal },
  C: { name: "PART C · OPERATION", color: C.orange },
  D: { name: "PART D · THE LADDER DESIGN", color: C.purple },
  E: { name: "PART E · PROCESS", color: C.gold },
  F: { name: "PART F · DEEPER REQUIREMENTS", color: C.crimson },
  G: { name: "PART G · SEMANTIC TARGET", color: C.slate },
  sum: { name: "SUMMARY", color: C.ink },
};
const PART_BG = { A: C.blueBg, B: C.tealBg, C: C.orangeBg, D: C.purpleBg, E: C.goldBg, F: C.crimsonBg, G: C.slateBg, intro: C.slateBg, sum: C.slateBg };

function frame(s, spec, meta) {
  s.background = { color: spec.dark ? C.ink : C.bg };
  const part = PARTS[meta.part];
  const tag = meta.module ? `${part.name}   ▸   ${meta.module.file}   ·   ${meta.i + 1}/${meta.n}` : part.name;
  D.rect(s, MX, 0.42, 0.16, 0.16, spec.dark ? C.orange : part.color);
  T(s, tag, { x: MX + 0.26, y: 0.34, w: 10, h: 0.32, size: 10.5, color: spec.dark ? "C9D1E0" : part.color, bold: true, font: F.mono, margin: 0, space: 0, valign: "middle", label: "tag" });
  T(s, spec.title, { x: MX, y: 0.7, w: CW, h: 0.95, size: 26, bold: true, font: F.head, color: spec.dark ? C.white : C.ink, margin: 0, space: 0, valign: "top", label: "TITLE" });
  // footer
  T(s, `ladder-cat · explainer deck`, { x: MX, y: 7.08, w: 5, h: 0.25, size: 9, color: spec.dark ? "9AA5BC" : C.muted, margin: 0, space: 0 });
  T(s, String(meta.num), { x: W - MX - 1, y: 7.08, w: 1, h: 0.25, size: 9, color: spec.dark ? "9AA5BC" : C.muted, align: "right", margin: 0, space: 0 });
  if (spec.ref) T(s, `Source: ${spec.ref}`, { x: 4.2, y: 7.08, w: 5, h: 0.25, size: 9, color: spec.dark ? "9AA5BC" : C.muted, font: F.mono, align: "center", margin: 0, space: 0 });
  // analogy band
  let bottom = 6.85;
  if (spec.analogy) {
    const by = 6.0, bh = 0.85;
    D.rect(s, MX, by, CW, bh, C.orangeBg);
    T(s, "ANALOGY", { x: MX, y: by, w: 1.35, h: bh, fill: C.orange, color: C.white, bold: true, size: 11, charSpacing: 2, align: "center", valign: "middle", margin: 0, space: 0, font: F.body });
    T(s, spec.analogy, { x: MX + 1.5, y: by, w: CW - 1.65, h: bh, size: 14, valign: "middle", margin: 2, space: 0, label: "analogy" });
    bottom = 5.85;
  }
  return { x: MX, y: BODY_TOP, w: CW, h: bottom - BODY_TOP, bottom };
}

// ---------------------------------------------------------------- layouts
const L = {};

// cards: 1-6 cards of header + body
L.cards = (s, sp, b) => {
  const n = sp.cards.length;
  const cols = sp.cols || (n <= 4 ? n : 3);
  const rows = Math.ceil(n / cols);
  let y = b.y;
  if (sp.lead) {
    T(s, sp.lead, { x: b.x, y, w: b.w, h: 0.6, size: 16, color: C.muted, margin: 0, space: 0, label: "lead" });
    y += 0.7;
  }
  const gap = 0.25, ch = (b.bottom - y - gap * (rows - 1)) / rows, cw = (b.w - gap * (cols - 1)) / cols;
  sp.cards.forEach((c, i) => {
    const cx = b.x + (i % cols) * (cw + gap), cy = y + Math.floor(i / cols) * (ch + gap);
    D.rect(s, cx, cy, cw, ch, c.fill || C.card, C.line);
    D.rect(s, cx, cy, 0.09, ch, c.color || sp.color || PARTS[sp._part].color);
    let ty = cy + 0.12;
    if (c.tag) { T(s, c.tag, { x: cx + 0.25, y: ty, w: cw - 0.4, h: 0.26, size: 10, font: F.mono, color: C.muted, margin: 0, space: 0, bold: true }); ty += 0.28; }
    const hh = c.hh || Math.max(0.42, estimate([c.h], cw - 0.4, sp.hsize || 16, F.head, true, false, 0) + 0.08);
    T(s, c.h, { x: cx + 0.25, y: ty, w: cw - 0.4, h: hh, size: sp.hsize || 16, bold: true, color: c.color || PARTS[sp._part].color, margin: 0, space: 0, font: F.head, valign: "top", label: `card${i}.h` });
    T(s, c.b, { x: cx + 0.25, y: ty + hh, w: cw - 0.4, h: ch - (ty - cy) - hh - 0.08, auto: [sp.bsize || 13.5, 17], margin: 0, space: 4, bullet: Array.isArray(c.b), label: `card${i}.b` });
  });
};

// flow: chain of nodes + bullets underneath
L.flow = (s, sp, b) => {
  const nh = sp.nodeH || 1.25;
  D.chain(s, sp.nodes, b.x, b.y + 0.1, b.w, nh, { edges: sp.edges, gap: sp.gap || (sp.nodes.length > 4 ? 0.62 : 0.85), size: sp.size || 14 });
  if (sp.points) T(s, sp.points, { x: b.x, y: b.y + nh + 0.45, w: b.w, h: b.bottom - (b.y + nh + 0.45), auto: [sp.psize || 14.5, 18], bullet: true, space: 7, label: "flow.points" });
};

// code on the left, reading notes on the right
L.code = (s, sp, b) => {
  const cw = sp.codeW || 6.7;
  codeBlock(s, sp.code, b.x, b.y, cw, b.h, { title: sp.codeTitle, max: sp.csize || 15 });
  const rx = b.x + cw + 0.35;
  if (sp.readTitle) T(s, sp.readTitle, { x: rx, y: b.y, w: b.w - cw - 0.35, h: 0.35, size: 12, bold: true, color: C.muted, charSpacing: 1.5, margin: 0, space: 0 });
  const ry = b.y + (sp.readTitle ? 0.4 : 0);
  T(s, sp.points, { x: rx, y: ry, w: b.w - cw - 0.35, h: b.bottom - ry, auto: [sp.psize || 14, 17.5], bullet: true, space: 8, label: "code.points" });
};

// mapping table
L.mapping = (s, sp, b) => {
  const cols = sp.head.length;
  const cwid = sp.colW || Array(cols).fill(b.w / cols);
  const size = (sp.size || 13) + 1;
  const hdr = sp.head.map((h) => ({ text: h, options: { bold: true, color: C.white, fill: { color: sp.headFill || C.ink }, fontFace: F.body, fontSize: size, valign: "middle" } }));
  const rows = [hdr];
  sp.rows.forEach((r, ri) =>
    rows.push(r.map((c, ci) => ({ text: runs(c, { fontFace: ci === 0 && sp.monoFirst ? F.mono : F.body, fontSize: size, color: C.ink, bold: ci === 0 && !sp.monoFirst, codeColor: C.orange }), options: { fill: { color: ri % 2 ? "F0EEE8" : C.white }, valign: "middle" } })))
  );
  // estimate height
  const rowH = Math.min(0.78, Math.max(0.42, (b.h - (sp.note ? 0.85 : 0.15)) / (sp.rows.length + 1)));
  let est = rowH;
  sp.rows.forEach((r) => { est += Math.max(rowH, Math.max(...r.map((c, ci) => estimate([c], cwid[ci] - 0.2, size, F.body, false, false, 0))) + 0.2); });
  if (est > b.h + 0.05) warnings.push(`[fit] ${curId} table: needs ~${est.toFixed(2)}in > ${b.h.toFixed(2)}in`);
  s.addTable(rows, { x: b.x, y: b.y, w: b.w, colW: cwid, border: { type: "solid", pt: 0.75, color: C.line }, margin: [0.05, 0.1, 0.05, 0.1], rowH });
  if (sp.note) T(s, sp.note, { x: b.x, y: Math.min(b.bottom - 0.5, b.y + est + 0.15), w: b.w, h: 0.5, size: 13, color: C.muted, italic: true, margin: 0, space: 0, label: "table.note" });
};

// compare: two columns
L.compare = (s, sp, b) => {
  const gap = sp.gap || 0.5, cw = (b.w - gap) / 2;
  [sp.left, sp.right].forEach((c, i) => {
    const cx = b.x + i * (cw + gap);
    const col = c.color || (i === 0 ? C.blue : C.orange);
    D.rect(s, cx, b.y, cw, b.h, C.card, C.line);
    T(s, c.h, { x: cx, y: b.y, w: cw, h: 0.5, fill: col, color: C.white, bold: true, size: 14, valign: "middle", align: "left", margin: 8, space: 0, font: F.head, label: "compare.h" });
    T(s, c.pts, { x: cx + 0.15, y: b.y + 0.62, w: cw - 0.3, h: b.h - 0.7, auto: [sp.size || 14, 18], bullet: true, space: 7, label: `compare${i}` });
  });
  if (sp.mid) T(s, sp.mid, { x: b.x + cw - 0.05, y: b.y + b.h / 2 - 0.3, w: gap + 0.1, h: 0.6, size: 22, bold: true, color: C.muted, align: "center", valign: "middle", margin: 0, space: 0 });
};

// layers: stack (top first) + side notes
L.layers = (s, sp, b) => {
  const sw = sp.sideW || 4.6, lw = b.w - sw - 0.4;
  const n = sp.layers.length, gap = 0.1, lh = (b.h - gap * (n - 1)) / n;
  sp.layers.forEach((l, i) => {
    const y = b.y + i * (lh + gap);
    const col = l.color || PARTS[sp._part].color;
    D.rect(s, b.x, y, lw, lh, l.fill || C.card, C.line);
    T(s, l.t, { x: b.x, y, w: l.tw || 2.3, h: lh, fill: col, color: C.white, bold: true, size: 14, valign: "middle", align: "left", margin: 10, space: 0, font: F.head, label: "layer.t" });
    T(s, l.s, { x: b.x + (l.tw || 2.3) + 0.12, y, w: lw - (l.tw || 2.3) - 0.2, h: lh, size: 13, valign: "middle", margin: 2, space: 0, label: "layer.s" });
  });
  T(s, sp.side, { x: b.x + lw + 0.4, y: b.y, w: sw, h: b.h, auto: [14, 17.5], bullet: true, space: 8, label: "layers.side" });
};

// stats: big numbers row + bullets
L.stats = (s, sp, b) => {
  const n = sp.stats.length, gap = 0.25, sw = (b.w - gap * (n - 1)) / n, sh = sp.statH || 1.55;
  sp.stats.forEach((st, i) => {
    const x = b.x + i * (sw + gap);
    D.rect(s, x, b.y, sw, sh, C.card, C.line);
    T(s, st.n, { x, y: b.y + 0.08, w: sw, h: 0.85, size: st.nsize || 38, bold: true, color: st.color || C.orange, align: "center", valign: "middle", margin: 0, space: 0, font: F.head, label: "stat.n" });
    T(s, st.l, { x: x + 0.1, y: b.y + 0.92, w: sw - 0.2, h: sh - 0.97, size: 12.5, align: "center", valign: "top", margin: 0, space: 0, color: C.muted, label: "stat.l" });
  });
  if (sp.points) T(s, sp.points, { x: b.x, y: b.y + sh + 0.35, w: b.w, h: b.bottom - (b.y + sh + 0.35), auto: [sp.psize || 14.5, 18], bullet: true, space: 7, label: "stats.points" });
};

// split: bullets on one side, custom visual on the other
L.split = (s, sp, b) => {
  const pw = sp.pw || 5.3, vw = b.w - pw - 0.4;
  const left = sp.visualSide === "left";
  const px = left ? b.x + vw + 0.4 : b.x, vx = left ? b.x : b.x + pw + 0.4;
  if (sp.points) T(s, sp.points, { x: px, y: b.y, w: pw, h: b.h, auto: [sp.psize || 14, 17.5], bullet: true, space: 8, label: "split.points" });
  sp.visual(s, { x: vx, y: b.y, w: vw, h: b.h }, D);
};

// custom: draw anything
L.custom = (s, sp, b) => sp.draw(s, b, D);

// title (dark) slide
function titleSlide(s, sp, meta) {
  s.background = { color: C.ink };
  D.rect(s, 0, 0, 0.35, H, C.orange);
  T(s, sp.kicker || "", { x: 1.0, y: 1.2, w: 10, h: 0.4, size: 14, color: C.orange, bold: true, charSpacing: 3, font: F.mono, margin: 0, space: 0 });
  T(s, sp.title, { x: 1.0, y: 1.75, w: 8.9, h: 2.1, size: 40, bold: true, color: C.white, font: F.head, margin: 0, space: 0, valign: "top", label: "TITLE" });
  T(s, sp.subtitle, { x: 1.0, y: 3.75, w: 10.5, h: 2.2, auto: [14, 19], color: "C9D1E0", margin: 0, space: 4, label: "subtitle" });
  T(s, sp.foot || "", { x: 1.0, y: 6.4, w: 11, h: 0.6, size: 13, color: "9AA5BC", margin: 0, space: 0, label: "foot" });
  if (sp.deco) sp.deco(s, D);
}

// ---------------------------------------------------------------- deck assembly
function newDeck(title) {
  P = new pptxgen();
  P.layout = "LAYOUT_WIDE";
  P.author = "AOSD";
  P.title = title;
  return P;
}

function addSlide(spec, meta) {
  curId = `${meta.module ? meta.module.id : meta.part}#${(meta.i || 0) + 1}`;
  const s = P.addSlide();
  spec._part = meta.part;
  if (spec.layout === "title") titleSlide(s, spec, meta);
  else {
    const b = frame(s, spec, meta);
    (L[spec.layout] || (() => { throw new Error("unknown layout " + spec.layout); }))(s, spec, b);
  }
  if (spec.notes) s.addNotes(spec.notes);
  return s;
}

module.exports = { newDeck, addSlide, C, F, D, T, PARTS, PART_BG, warnings, W, H, MX, CW, BODY_TOP, runs, getP: () => P };
