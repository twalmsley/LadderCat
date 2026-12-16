// Summary slides (5).
const { C, F, T } = require("../lib");

const lbl = (s, str, x, y, w, h, o = {}) =>
  T(s, str, { x, y, w, h, size: o.size || 11.5, color: o.color || C.muted, bold: !!o.bold, italic: !!o.italic, align: o.align || "center", valign: o.valign || "top", margin: 0, space: 0 });

module.exports = [
  // 1 ------------------------------------------------------------------ scoreboard
  {
    layout: "cards", cols: 3,
    title: "What is established: every link in the assurance chain is a theorem",
    cards: [
      { tag: "SPEC ↔ DESIGN", h: "Satisfaction composes", b: "`Satisfies.of_leaves`, Slide/Hinge/Modes: leaf contracts + wiring ⇒ whole requirement. Exact iff checks at both hierarchy levels.", color: C.blue },
      { tag: "DESIGN ↔ BUILD", h: "Process covers BOM", b: "Non-cartesian resources; plan output ⊇ BOM; length conserved. BOM and length are algebra folds over the same assembly.", color: C.teal },
      { tag: "BUILD ↔ UNIT", h: "As-built implies req", b: "Tolerance boxes; worst-case corners. A conformant individual meets the open-interface requirements.", color: C.gold },
      { tag: "UNIT ↔ FIELD", h: "Operation is safe", b: "`Safe` preserved by moves; `reach_iff` characterises the reachable set; every reachable config is a supported IES State.", color: C.orange },
      { tag: "ALLOCATION", h: "Residuals where they exist", b: "Polarity always; weakest contract for a once-used part is a right adjoint. Twice-used parts: no adjoint claimed.", color: C.purple },
      { tag: "ONTOLOGY", h: "IES target inhabited", b: "Fragment axioms consistent via `ladderIES`. Kinds, inner-half parts and operating states land correctly; modes hold for D0.", color: C.crimson },
    ],
    analogy:
      "A green CI matrix: each lifecycle arrow has a passing suite, and the suites share fixtures (D0, R0, Asm.*) instead of drifting copies.",
    notes:
      "Close the tour by restating the five-box lifecycle from the intro as proved claims. Point at the headline theorems: modes_hold_D0, reach_iff, asBuilt_*_satisfies, half_plan_morphism, reachable_conform. Zero sorry is the global invariant.",
  },

  // 2 ------------------------------------------------------------------ patterns
  {
    layout: "mapping", head: ["Pattern", "Where it shows up", "Engineering twin"],
    colW: [3.2, 4.5, 4.43], size: 13.5,
    title: "Reusable patterns you can take without learning Lean",
    rows: [
      ["**Free syntax + many folds**", "Wiring `Asm` + Algebra `WAlg`", "AST + visitors / tagless-final"],
      ["**Leafwise composition**", "`eval_mono`, `Satisfies.of_leaves`", "Assume-guarantee / DbC"],
      ["**Expand then transfer**", "Hierarchy, TappedExpand", "Inlining a module; proofs follow"],
      ["**Constraint vs capability**", "HiddenOK ↔ CanHide", "∀ safety checks vs ∃ feature tests"],
      ["**Exact characterisation**", "`reach_iff`, `*_hidden_iff`", "Sound *and* complete checks"],
      ["**Ontology as interface**", "IESFragment + finite model", "Schema contract + fixture"],
    ],
    note: "The category-theory names (operad, adjoint, monoidal functor) are optional vocabulary for the same patterns.",
    analogy:
      "Design patterns: once you see Visitor, Assume-Guarantee and Sound+Complete testing, the Lean modules stop looking exotic.",
    notes:
      "This is the slide for engineers who will not open Lean. Emphasise that the patterns are portable: a team could adopt leafwise contracts and exact negative tests without a proof assistant, then later harden the same structure in Lean.",
  },

  // 3 ------------------------------------------------------------------ Rosetta
  {
    layout: "mapping", head: ["Category / Lean idea", "In this model", "SE / software reading"],
    colW: [3.4, 4.3, 4.43], size: 13,
    title: "Rosetta stone: the same ideas under three names",
    rows: [
      ["Thin category / preorder", "`ProductKind`, `Spec`, `Res`", "Subtype or implication order"],
      ["Functor (monotone map)", "`KindInterp`, `lenFunctor`", "Structure-preserving translation"],
      ["Operad / algebra", "`Asm`, `WAlg`, `fold`", "Typed wiring + interpreters"],
      ["Galois / residual", "`Asm.residual` (occ = 1)", "Weakest contract / budget left"],
      ["Monoidal (no copy)", "`Res`, BOM plan", "Linear resources; no cloning stock"],
      ["Initial object", "`Asm` free; `eq_fold`", "Canonical syntax; unique fold"],
    ],
    note: "You can follow every module with the right-hand column alone; the left column is for readers who want the Mathlib names.",
    analogy:
      "A bilingual glossary on a datasheet: same pinout, two naming conventions.",
    notes:
      "Use this as a handout. It answers 'where is the category theory?' without forcing the audience through definitions. Mention Mathlib supplies Preorder→Category, Functor, MonoidalCategory, GaloisConnection.",
  },

  // 4 ------------------------------------------------------------------ not claimed
  {
    layout: "compare",
    title: "What is not claimed: the trust boundary and the open edges",
    left: {
      h: "Deliberately out of scope",
      color: C.blue,
      pts: [
        "Physics and material strength: only arithmetic over mm and degrees.",
        "Numbers are invented (EN 131-shaped), not certified.",
        "Cost, mass, carbon and continuous kinematics.",
        "Full IES: no events, powertypes, periods or 4D bounding states.",
      ],
    },
    right: {
      h: "Open edges (roadmap)",
      color: C.orange,
      pts: [
        "Parts fidelity for the full ladder, not only the inner half.",
        "Residuals for parts used more than once (relational / approximate).",
        "As-built assembled into per-mode `Mode.Holds` for individuals.",
        "Deeper levels: rail as tube / caps / pin holes; hinge as a real leaf.",
      ],
    },
    mid: "≠",
    analogy:
      "A threat model and a backlog: saying what the proof does *not* cover is part of the assurance case.",
    notes:
      "Honesty slide. Tie back to intro: physical facts enter as hypotheses. Note that stowed now has a real Mode.Holds (HiddenOK on stowedClosed) — older README bullets that say stowed is True are stale relative to Modes.lean. Stress that negative tests (Dlong, Dstiff, Dshort) exist because the model refuses silent weakening.",
  },

  // 5 ------------------------------------------------------------------ next
  {
    layout: "flow",
    title: "Next: deeper per-module presentations from the same content source",
    nodes: [
      { t: "Overview", s: "This deck · 106 slides" },
      { t: "Per-module", s: "`--only=Mod` decks" },
      { t: "Workshop", s: "Exercises + Lean tour" },
      { t: "Extensions", s: "Roadmap slices" },
    ],
    edges: ["generate", "teach", "extend"],
    nodeH: 1.15,
    points: [
      "Content lives in `docs/tools/content/*.js`. Layouts in `lib.js`. `node build.js --only=Wiring,Behaviour` builds a module deck.",
      "The plan document (`PLAN-per-module-presentations.md`) spells out depth, exercises and suggested order for the series.",
      "The Lean build remains the source of truth: if a theorem moves, update the matching content file and rebuild.",
    ],
    analogy:
      "One design system, many pages: the overview is the marketing site; each module deck is a deep product page generated from the same components.",
    notes:
      "Hand off to the plan doc. Offer to generate a first module deck live (`--only=Modes` or `--only=IES,IESModel`) so the audience sees the pipeline. End on the assurance message: composition with proofs, not drawings.",
  },
];
