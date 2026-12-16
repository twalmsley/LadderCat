#!/usr/bin/env node
// Build the ladder-cat explainer deck.
//
//   node build.js                          full overview deck -> ../ladder-cat-overview.pptx
//   node build.js --only=Wiring,Behaviour  a deck for just those modules (with title + closing slide)
//   node build.js --out=/tmp/x.pptx        choose output path
//   node build.js --list                   list modules and slide counts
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

if (args.list) {
  let total = intro.length + summary.length;
  parts.forEach((m) => { console.log(`${m.part}  ${m.id.padEnd(13)} ${String(m.slides.length).padStart(2)} slides  (${m.file}, ${m.lines} lines)`); total += m.slides.length; });
  console.log(`intro ${intro.length}, summary ${summary.length}, total ${total}`);
  process.exit(0);
}

const only = args.only ? String(args.only).split(",") : null;
const pres = lib.newDeck(only ? `ladder-cat: ${only.join(", ")}` : "ladder-cat explainer deck");
let num = 0;

if (!only) {
  intro.forEach((sp, i) => lib.addSlide(sp, { part: "intro", i, n: intro.length, num: ++num }));
} else {
  lib.addSlide(
    { layout: "title", kicker: "LADDER-CAT  ·  MODULE DECK", title: only.join(" · "), subtitle: "Per-module presentation (generated from the overview content)", foot: "" },
    { part: "intro", i: 0, n: 1, num: ++num }
  );
}

parts.forEach((m) => {
  if (only && !only.includes(m.id)) return;
  m.slides.forEach((sp, i) => lib.addSlide(sp, { part: m.part, module: m, i, n: m.slides.length, num: ++num }));
});

if (!only) summary.forEach((sp, i) => lib.addSlide(sp, { part: "sum", i, n: summary.length, num: ++num }));

const out = args.out ? String(args.out) : path.join(__dirname, "..", only ? `module-${only.join("-")}.pptx` : "ladder-cat-overview.pptx");
pres.writeFile({ fileName: out }).then((f) => {
  console.log(`wrote ${f}  (${num} slides)`);
  if (lib.warnings.length) {
    console.log(`\n${lib.warnings.length} layout warning(s):`);
    lib.warnings.forEach((w) => console.log("  " + w));
  }
});
