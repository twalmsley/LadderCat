#!/usr/bin/env node
// Build the ladder-cat explainer deck.
//
//   node build.js                          full overview -> ../ladder-cat-overview.pptx
//   node build.js --only=Wiring,Behaviour  module deck (title + closing)
//   node build.js --deep                   include slides marked depth: true
//   node build.js --sessions               all 10 workshop decks with depth
//   node build.js --out=/tmp/x.pptx        choose output path
//   node build.js --list                   modules, slide counts, sessions
//
// Content lives in ./content/*.js; layouts live in ./lib.js.

const path = require("path");
const lib = require("./lib");

const args = Object.fromEntries(
  process.argv.slice(2).map((a) => {
    const [k, v] = a.replace(/^--/, "").split("=");
    return [k, v === undefined ? true : v];
  })
);

// --sessions always includes depth slides.
const deep = !!args.deep || !!args.sessions;

const intro = require("./content/intro");
const parts = [];
for (const f of ["partA", "partB", "partC", "partD", "partE", "partF", "partG"]) {
  try { parts.push(...require("./content/" + f).modules); } catch (e) {
    if (e.code === "MODULE_NOT_FOUND" && e.message.includes(f)) continue;
    throw e;
  }
}
let summary = [];
try { summary = require("./content/summary"); } catch (e) { if (e.code !== "MODULE_NOT_FOUND") throw e; }

// Suggested workshop sessions (PLAN-per-module-presentations.md).
const SESSIONS = [
  { name: "01-Kinds-Wiring", only: ["Kinds", "Wiring"], focus: "Vocabulary: kinds as types; assembly as typed wiring" },
  { name: "02-Behaviour-Requirement", only: ["Behaviour", "Requirement"], focus: "Specs, satisfaction, leafwise composition" },
  { name: "03-Hierarchy-Joint", only: ["Hierarchy", "Joint"], focus: "Expansion; rigid rung forces equal sockets" },
  { name: "04-Operation-Reach", only: ["Operation", "Reach"], focus: "LTS, safety invariant, exact reachable set" },
  { name: "05-Design-Slide-Hinge", only: ["Design", "Slide", "Hinge"], focus: "Parameters; extension and A-frame slices" },
  { name: "06-Convertible-AsBuilt", only: ["Convertible", "AsBuilt"], focus: "One design both modes; tolerance ⇒ requirement" },
  { name: "07-Algebra-Process-ProcessCat", only: ["Algebra", "Process", "ProcessCat"], focus: "Folds; BOM; monoidal resources" },
  { name: "08-Galois-Hidden-Capability", only: ["Galois", "Hidden", "Capability"], focus: "Residuals; ∀ vs ∃; duality" },
  { name: "09-TappedExpand-Modes", only: ["TappedExpand", "Modes"], focus: "Fine/coarse hidden values; modes_hold_D0" },
  { name: "10-IES-IESModel", only: ["IES", "IESModel"], focus: "Ontology fragment; finite model; reachable_conform" },
];

function slideList(m) {
  return (m.slides || []).filter((sp) => deep || !sp.depth);
}

if (args.list) {
  let total = intro.length + summary.length;
  parts.forEach((m) => {
    const all = m.slides || [];
    const n = all.filter((s) => deep || !s.depth).length;
    const nd = all.filter((s) => s.depth).length;
    console.log(`${m.part}  ${m.id.padEnd(13)} ${String(n).padStart(2)} slides` +
      (nd ? `  (+${nd} deep)` : "           ") +
      `  (${m.file}, ${m.lines} lines)`);
    total += n;
  });
  console.log(`intro ${intro.length}, summary ${summary.length}, total ${total}` +
    (deep ? "  [--deep]" : "  [overview; pass --deep to include depth slides]"));
  console.log("\nsessions:");
  SESSIONS.forEach((s, i) => console.log(`  ${String(i + 1).padStart(2)}. ${s.name.padEnd(34)} ${s.only.join(", ")}`));
  process.exit(0);
}

function closingSlide(only, sessionMeta) {
  const selected = parts.filter((m) => only.includes(m.id));
  const idx = SESSIONS.findIndex((s) => s.only.join(",") === only.join(","));
  const next = idx >= 0 && idx < SESSIONS.length - 1 ? SESSIONS[idx + 1] : null;
  const openEdges = selected.map((m) => m.openEdge).filter(Boolean);
  return {
    layout: "cards",
    cols: 2,
    title: "Closing: what this session enables, and what stays open here",
    cards: [
      {
        tag: "TAKE AWAY",
        h: only.length === 1 ? `${only[0]} in one sentence` : "This session in one sentence",
        b: sessionMeta
          ? sessionMeta.focus
          : selected.map((m) => `**${m.id}:** ${m.question}`).join(" "),
        color: lib.C.blue,
      },
      next
        ? { tag: "NEXT SESSION", h: next.only.join(" · "), b: next.focus, color: lib.C.orange }
        : {
            tag: "SERIES",
            h: "End of the planned series",
            b: "Return to the overview summary: scoreboard, patterns, Rosetta, and the trust boundary.",
            color: lib.C.orange,
          },
      {
        tag: "OPEN / PATTERNS",
        h: openEdges.length ? "Edges in these files" : "Reusable without Lean",
        b: openEdges.length
          ? openEdges.slice(0, 2).map((e) => (e.length > 90 ? e.slice(0, 87) + "…" : e))
          : "Free syntax + folds, leafwise contracts, expand-then-transfer, ∀/∃ duality, exact characterisation.",
        color: lib.C.teal,
      },
      {
        tag: "SOURCE OF TRUTH",
        h: "`lake build` with 0 sorry",
        b: "If a theorem moves, edit the matching `docs/tools/content/*.js` entry and rebuild. Do not fork a second narrative.",
        color: lib.C.slate,
      },
    ],
    analogy:
      "A sprint review: capture what landed, what the next slice is, and which tickets stay in this backlog.",
    notes:
      "End on the engineering takeaway, not on Lean syntax. Point people at docs/exercises/ if present. Negative tests and exactness theorems are the teeth of the model.",
  };
}

function buildOne(only, outPath, sessionMeta) {
  const title = only ? `ladder-cat: ${only.join(", ")}` : "ladder-cat explainer deck";
  const pres = lib.newDeck(title);
  lib.warnings.length = 0;
  let num = 0;

  const selected = only ? parts.filter((m) => only.includes(m.id)) : parts;

  if (!only) {
    intro.forEach((sp, i) => lib.addSlide(sp, { part: "intro", i, n: intro.length, num: ++num }));
  } else {
    const qs = selected.map((m) => m.question).filter(Boolean);
    // Keep the title slide short: focus line + at most two questions.
    const subtitle = sessionMeta
      ? `${sessionMeta.focus}${qs.length ? "\n\n" + qs.slice(0, 2).map((q, i) => `${selected[i].id}: ${q}`).join("\n") : ""}`
      : qs.length === 1
        ? qs[0]
        : qs.slice(0, 2).map((q, i) => `${selected[i].id}: ${q}`).join("\n");
    lib.addSlide(
      {
        layout: "title",
        kicker: deep ? "LADDER-CAT  ·  MODULE DECK  ·  DEEP" : "LADDER-CAT  ·  MODULE DECK",
        title: only.join(" · "),
        subtitle,
        foot: "Engineers first · Lean is the source of truth · analogies from systems / software",
      },
      { part: "intro", i: 0, n: 1, num: ++num }
    );
  }

  selected.forEach((m) => {
    const slides = slideList(m);
    slides.forEach((sp, i) => lib.addSlide(sp, { part: m.part, module: m, i, n: slides.length, num: ++num }));
  });

  if (!only) {
    summary.forEach((sp, i) => lib.addSlide(sp, { part: "sum", i, n: summary.length, num: ++num }));
  } else {
    lib.addSlide(closingSlide(only, sessionMeta), { part: "sum", i: 0, n: 1, num: ++num });
  }

  const out = outPath || path.join(
    __dirname, "..",
    only ? `module-${only.join("-")}.pptx` : "ladder-cat-overview.pptx"
  );

  return pres.writeFile({ fileName: out }).then((f) => {
    const warn = lib.warnings.length;
    console.log(`wrote ${f}  (${num} slides)` + (warn ? `  [${warn} fit warning(s)]` : ""));
    if (warn) lib.warnings.forEach((w) => console.log("  " + w));
    return { file: f, slides: num, warnings: warn };
  });
}

async function main() {
  if (args.sessions) {
    for (const s of SESSIONS) {
      const out = path.join(__dirname, "..", `module-${s.name}.pptx`);
      await buildOne(s.only, out, s);
    }
    console.log(`\nbuilt ${SESSIONS.length} session decks (with --deep)`);
    return;
  }

  const only = args.only ? String(args.only).split(",") : null;
  const sessionMeta = only
    ? SESSIONS.find((s) => s.only.join(",") === only.join(",")) || null
    : null;
  await buildOne(only, args.out ? String(args.out) : null, sessionMeta);
}

main().catch((e) => { console.error(e); process.exit(1); });
