// Shared factories for per-module *depth* slides.
// Every returned slide has depth: true so overview builds stay slim.
const { C } = require("../lib");

/** Rosetta mapping table for a module that uses CT vocabulary. */
function rosetta(rows, ref, notes) {
  return {
    depth: true,
    layout: "mapping",
    head: ["In this module", "Category / Lean name", "SE / software reading"],
    colW: [4.0, 4.0, 4.133],
    size: 13.5,
    title: "Rosetta: you can follow this module with the right-hand column alone",
    ref: ref || "summary Rosetta",
    rows,
    note: "The left two columns are optional vocabulary; the engineering twin is enough to use the result.",
    analogy:
      "A bilingual datasheet: same pinout, two naming conventions. Ship with the SE column; keep the Mathlib names for readers who want them.",
    notes: notes ||
      "Do not invent new CT terms here. Point at the overview Rosetta if someone wants the full glossary. Emphasise that Lean is checking the SE claim, not that the audience must learn the left column.",
  };
}

/** Lean tour: where the file lives and how to poke the headline theorem. */
function leanTour({ file, check, edit, breakMsg, ref, notes }) {
  return {
    depth: true,
    layout: "code",
    codeW: 6.8,
    codeTitle: `${file} · live poke`,
    title: "Lean tour: find the file, check the headline, break a number on purpose",
    ref: ref || file,
    code: [
      "-- Lake project root:",
      `#check ${check}`,
      "",
      edit || "-- edit one constant the theorem depends on",
      "",
      "lake build",
      `-- expect: ${breakMsg || "error; still 0 sorry"}`,
    ],
    readTitle: "WHAT TO DO",
    points: [
      `Open \`LadderCat/${file}\`. The headline claim is \`${check}\`.`,
      "Edit one number the proof relies on (a min overlap, a guard, a length).",
      "`lake build` should fail with a concrete goal, not a `sorry`. That is the regression signal.",
      "Optional live demo: restore the number and watch green return.",
    ],
    psize: 14,
    analogy:
      "Breaking a golden unit test on purpose: if the suite still passes after you sabotage the fixture, the suite is lying.",
    notes: notes ||
      "Keep this short in a workshop. The point is the feedback loop, not the tactic script. Faciliators: have a second terminal with lake build already warm.",
  };
}

/** Paper / Lean exercises. */
function exercises({ paper, lean, ref, notes }) {
  return {
    depth: true,
    layout: "compare",
    title: "Exercises: one on paper, one optional in Lean",
    ref: ref || "workshop",
    left: {
      h: "Paper (10–15 min)",
      color: C.blue,
      pts: Array.isArray(paper) ? paper : [paper],
    },
    right: {
      h: "Lean (optional)",
      color: C.orange,
      pts: Array.isArray(lean) ? lean : [lean],
    },
    mid: "+",
    analogy:
      "A lab sheet: the paper question checks understanding; the Lean question checks that the tooling loop is real.",
    notes: notes ||
      "Paper first. Lean only if the room has lake build working. Accept English answers that match the theorem's meaning even if the syntax is rough.",
  };
}

/** Full theorem card(s). */
function theoremCards(title, cards, ref, analogy, notes) {
  return {
    depth: true,
    layout: "cards",
    cols: cards.length <= 2 ? cards.length : (cards.length === 4 ? 2 : Math.min(cards.length, 3)),
    hsize: 14,
    bsize: 12.5,
    title,
    ref,
    cards,
    analogy,
    notes,
  };
}

/** Proof sketch in plain language. */
function proofSketch({ title, steps, ref, analogy, notes, code, codeTitle }) {
  if (code) {
    return {
      depth: true,
      layout: "code",
      codeW: 6.6,
      codeTitle: codeTitle || "what Lean is checking",
      title,
      ref,
      code,
      readTitle: "PLAIN-LANGUAGE SKETCH",
      points: steps,
      psize: 13.5,
      analogy,
      notes,
    };
  }
  // One tall card with numbered bullets — fits long step text reliably.
  const bullets = steps.map((s, i) => {
    const body = typeof s === "string" ? s : (s.s || s.note || s.t || "");
    return `${i + 1}. ${body}`;
  });
  return {
    depth: true,
    layout: "cards",
    cols: 1,
    hsize: 15,
    bsize: 14,
    title,
    ref,
    cards: [{
      tag: "PROOF SKETCH",
      h: "What Lean is checking (plain language)",
      b: bullets,
      color: C.blue,
    }],
    analogy,
    notes,
  };
}

/** Negative / failed design. */
function counterexample({ title, cards, ref, analogy, notes }) {
  return {
    depth: true,
    layout: "cards",
    cols: cards.length <= 2 ? cards.length : (cards.length === 4 ? 2 : Math.min(cards.length, 3)),
    hsize: 14,
    bsize: 12.5,
    title,
    ref,
    cards: cards.map((c) => ({ ...c, color: c.color || C.red })),
    analogy: analogy ||
      "Mutation testing: deliberately break the design and confirm the check catches it.",
    notes,
  };
}

module.exports = { rosetta, leanTour, exercises, theoremCards, proofSketch, counterexample, C };
