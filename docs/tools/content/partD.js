// Part D: The ladder design (Design, Slide, Hinge, Convertible, AsBuilt) -- 19 slides.
const { F, T } = require("../lib");
const { rosetta, leanTour, exercises, theoremCards, proofSketch, counterexample, C } = require("./deepCommon");

const lbl = (s, str, x, y, w, h, o = {}) =>
  T(s, str, { x, y, w, h, size: o.size || 11.5, color: o.color || C.muted, bold: !!o.bold, italic: !!o.italic, align: o.align || "center", valign: o.valign || "top", margin: 0, space: 0 });

// ------------------------------------------------------------------- Design
const designDepth = [
  theoremCards(
    "Headline theorems: one parameter record, derived halves, witnesses per mode",
    [
      { tag: "RECORD", h: "`ConvertibleDesign`", b: "Slide column (`halfLen`, `pitch`, `holes`) + hinge column (`firstAngle`, `step`, `detents`, `foldAngle`). Derived: `overlapAt k`, `angleAt j`, `configs m`.", color: C.purple },
      { tag: "DERIVE", h: "`halfIn_iff` / `halfOut_iff`", b: "Rail tables + rigid rung (Joint) ⇒ both rails share one `(k, j)` with consistent overlap and angle reports.", color: C.blue },
      { tag: "WITNESS", h: "`realisable_*`", b: "`realisable_extension` needs `0 < holes`; `realisable_aframe` needs `0 < detents`; `realisable_stowed` always. Fine versions via `Realisable.expand_iff`.", color: C.green },
    ],
    "Design.lean L28-184",
    "A typed config schema: validators derive component state; smoke tests prove each profile is reachable.",
    "Name the exact theorem identifiers. The audience should hear 'derive, don't declare halves' and 'realisability is not optional'."
  ),
  proofSketch({
    title: "Proof sketch: `halfIn_iff` is lookup plus the rung contract from Joint",
    ref: "Design.lean L82-121; Joint.lean",
    steps: [
      "Fine level: each rail picks one `(k, j)` from `configs m` and reports `overlapAt k` and `posAngle j`.",
      "Joint forces the rung (and both rails) to agree on the same configuration tuple.",
      "`halfIn_iff` re-packages that as membership in the coarse `halfIn` assignation — no extra physics.",
      "`Asm.coarsen` builds mode behaviour from fine; halves are never hand-written.",
    ],
    analogy: "DTO fields filled from one enum key; a shared foreign-key constraint ties two rows to the same key.",
    notes: "If someone asks where equality of rails is enforced, point at Joint and the rung leaf in `fineS`.",
  }),
  proofSketch({
    title: "Proof sketch: `realisable_*` exhibits one behaviour, not an existence axiom",
    ref: "Design.lean L136-184",
    code: [
      "theorem realisable_extension (D) (hk : 0 < holes) :",
      "  Realisable (Conv.behaviour D .extended) ...",
      "-- witness: hole 0, hinge folded (j = detents)",
    ],
    steps: [
      "Pick a concrete `(k, j)` allowed in the mode's `configs`.",
      "Build port values matching `fine D m` on rails; rung id constraint holds by construction.",
      "Apply `halfIn_iff` / `halfOut_iff` to show the coarse half behaviour is inhabited.",
      "`expand_iff` lifts the same witness to the decomposed assembly when needed.",
    ],
    analogy: "A factory acceptance test that builds one sample unit per SKU — not 'we assume inventory exists'.",
    notes: "Connect to Requirement.Realisable: without these lemmas, satisfaction proofs are vacuously easy.",
  }),
  counterexample({
    title: "Failed design: zero pin holes — extension mode has no configuration to witness",
    ref: "Design.lean L138-141",
    cards: [
      { tag: "PARAMETER", h: "`holes = 0`", b: "`configs .extended` needs some `k < holes`. Empty hole set ⇒ no extended configuration at all.", color: C.red },
      { tag: "PROOF BREAK", h: "`realisable_extension`", b: "Side condition `0 < holes` is exactly what rules out this corner. Without it you cannot exhibit a behaviour.", color: C.crimson },
      { tag: "SE READING", h: "Invalid profile", b: "Like shipping a build flag with no enabled variants: the 'extended' profile cannot start.", color: C.orange },
    ],
    analogy: "Feature flag with an empty enum: integration tests for that profile should fail fast, not pass vacuously.",
    notes: "Pair with Requirement Realisable slide. D0 uses 6 holes so the witness is real.",
  }),
  leanTour({
    file: "Design.lean",
    check: "halfIn_iff",
    edit: "-- try holes := 0 on a toy design copy",
    breakMsg: "realisable_extension or fine witness goals fail",
    ref: "Design.lean L110-162",
    notes: "Also `#check realisable_stowed` — no side condition. Good contrast.",
  }),
  exercises({
    paper: [
      "For D0 in **extended** mode, list the six `(k, j)` pairs in `configs` and the overlap at each `k`.",
      "Explain in one sentence why the rung forces `railIn` and `railOut` to share the same `k` and `j`.",
    ],
    lean: [
      "`#check halfOut_iff` and unfold `HalfBehaviour` on paper for `k = 2`, `j = detents` (folded).",
      "Find `realisable_aframe_fine` and name the detent used in the witness.",
    ],
    ref: "Design.lean",
    notes: "Paper answers should match the arithmetic on the overview slide (pitch 300).",
  }),
];

const design = {
  id: "Design", file: "Design.lean", lines: 187, part: "D",
  openEdge: "Joint+Hierarchy feed Slide/Hinge; `Conv.fine`/`behaviour`; `realisable_*` → Convertible",
  question: "What is the one ladder design, and what does each half of it actually do in each mode?",
  slides: [
    {
      layout: "split", pw: 5.0,
      title: "Design: a handful of numbers decide every pin position and hinge angle of the ladder",
      ref: "Design.lean L28-63",
      points: [
        "**Question:** what is the design, in numbers?",
        "`SlideDesign`: half length, pin pitch, number of holes. The overlap at hole `k` is `halfLen - k * pitch`.",
        "`HingeDesign`: first lock angle, step, number of detents, plus a folded angle. Detent `j` sits at `firstAngle + j * step`.",
        "One `ConvertibleDesign` = a slide design + a hinge design. All lengths in mm, angles in degrees.",
      ],
      visual: (s, vb, D) => {
        const vals = [2400, 2100, 1800, 1500, 1200, 900];
        lbl(s, "Overlap at each pin hole (D0 example)", vb.x, vb.y, vb.w, 0.3, { bold: true, color: C.ink, size: 12.5 });
        const base = vb.y + 3.3, maxH = 2.5, bw = 0.62, gap = (vb.w - 6 * bw) / 5;
        vals.forEach((v, k) => {
          const h = (v / 2400) * maxH, x = vb.x + k * (bw + gap);
          D.rect(s, x, base - h, bw, h, C.purple);
          lbl(s, String(v), x - 0.15, base - h - 0.3, bw + 0.3, 0.28, { bold: true, color: C.ink, size: 11 });
          lbl(s, "k=" + k, x - 0.1, base + 0.05, bw + 0.2, 0.28, { size: 11 });
        });
        D.arrow(s, vb.x, base, vb.x + vb.w, base, { color: C.muted, width: 1, noHead: true });
        lbl(s, "pin hole k, pitch 300 mm. Hole 0 is fully nested.", vb.x, base + 0.38, vb.w, 0.3, { italic: true });
      },
      analogy:
        "A configuration file with a few parameters and derived values. Everything in the model's tables is computed from them; nothing is typed in twice.",
      notes:
        "The concrete design D0 is halfLen 2400, pitch 300, 6 holes; first angle 24, step 6, 3 detents; folded angle 2. Hole 0 is fully nested (overlap equals half length), so the stowed length equals the half length. Everything is natural-number arithmetic, which is why Lean's `decide` can check it.",
    },
    {
      layout: "mapping", head: ["Mode", "Configurations a rail can be in", "In words"],
      colW: [1.9, 4.9, 5.33], monoFirst: false, size: 14,
      title: "Which positions are possible depends on the mode, so one design serves three uses",
      ref: "Design.lean L65-78",
      rows: [
        ["**stowed**", "`(0, detents)`", "Fully nested (hole 0) and hinge folded flat. Exactly one configuration."],
        ["**extended**", "`k < holes`, `j = detents`", "Any pin hole, hinge folded flat. Six configurations for D0."],
        ["**A-frame**", "`k = 0`, `j < detents`", "Fully nested, hinge at any lock detent. Three configurations for D0."],
      ],
      note: "A rail's configuration is a pair (k, j): which pin hole it is at and which hinge position. The rigid rung from Joint forces both rails of a half to share one pair.",
      analogy:
        "Feature flags per build profile: the same codebase, but each profile enables a different subset of configurations. Requirements are checked per profile.",
      notes:
        "This slide is the key modelling decision recorded in the README (decision 14). Before it, configurations were not mode-dependent, so a folded-hinge position broke the A-frame angle window. Making configs depend on the mode lets one design have a folded position without violating the A-frame requirement.",
    },
    {
      layout: "code", codeW: 7.0, codeTitle: "Design.lean: what a rail reports, and what a half derives",
      title: "Fine behaviour: each rail sits at one configuration and reports its overlap and angle",
      ref: "Design.lean L82-121",
      code: [
        "def fineS (D) (S : Set (ℕ × ℕ)) : Assign",
        "  | .railIn | .railOut =>",
        "      {v | ∃ c ∈ S,",
        "         v.1 = c ∧",
        "         v.2.1 = overlapAt c.1 ∧",
        "         v.2.2.1 = posAngle c.2}",
        "  | .rung => {v | v.1 = v.2.1}",
        "  | _ => Set.univ",
        "",
        "def fine D m := fineS D (D.configs m)",
        "",
        "theorem halfIn_iff : v ∈ halfIn.eval (fine D m)",
        "    ↔ HalfBehaviour D m v",
      ],
      readTitle: "READ IT AS",
      points: [
        "A rail picks one configuration `c` from the mode's allowed set, then reports its overlap and angle: a **lookup**.",
        "The rung is the rigid constraint (left = right) from Joint.",
        "`halfIn_iff` (via `ladderPart_iff`) derives what a whole half can do: both rails at one `(k, j)`.",
        "The coarse design is then `Asm.coarsen`: the halves are **computed**, never declared.",
      ],
      analogy:
        "A table-driven implementation: the primitive parts are lookup tables, and the module-level behaviour is derived by composing them. No hand-written summary to drift.",
      notes:
        "`fineS` takes the set S so the same definition serves all modes; `fine D m` picks S = configs m. Note that the leaves other than rails and rung (the coarse halves) are unconstrained at the fine level because they are never used there, they are decomposed.",
    },
    {
      layout: "cards", cols: 3,
      title: "Non-vacuity in all three modes: the design really can be in each mode, given some basic conditions",
      ref: "Design.lean L136-184",
      cards: [
        { tag: "EXTENDED", h: "Needs at least one pin hole", b: "`realisable_extension` builds an explicit behaviour at hole 0 with folded hinge ports. It needs `0 < holes`.", color: C.orange },
        { tag: "A-FRAME", h: "Needs at least one lock detent", b: "`realisable_aframe` builds a behaviour at detent 0, nested. It needs `0 < detents`.", color: C.purple },
        { tag: "STOWED", h: "Always realisable", b: "The nested, folded configuration always exists, so `realisable_stowed` has no side condition.", color: C.slate },
      ],
      analogy:
        "A smoke test per profile: before trusting any requirement checks, prove that the system actually starts in each configuration.",
      notes:
        "Each realisability proof exhibits one concrete behaviour (a witness) using `halfIn_iff`/`halfOut_iff`. There are also `_fine` versions for the fully decomposed assemblies, obtained by `Realisable.expand_iff` from Hierarchy. These witnesses are what rules out the 'empty design satisfies everything' trap on the Requirement slides.",
    },
  ].concat([
    {
      layout: "flow",
      title: "Design in one picture: parameters feed configurations, which feed rails, halves and modes",
      ref: "Design.lean L1-23",
      nodes: [
        { t: "parameters", s: ["halfLen, pitch, holes", "angles, detents"], fill: C.purpleBg, line: C.purple },
        { t: "configs", s: ["per mode,", "pairs `(k, j)`"], fill: C.card, line: C.purple },
        { t: "rails + rung", s: ["fine behaviour", "`fine D m`"], fill: C.card, line: C.purple },
        { t: "halves", s: ["derived by", "`halfIn_iff`"], fill: C.card, line: C.purple },
        { t: "mode assemblies", s: ["`halves` closed", "by mode"], fill: C.purpleBg, line: C.purple },
      ],
      edges: ["", "", "", ""],
      points: [
        "Slide and Hinge each take **one column** of this pipeline and check it against a requirement.",
        "The pipeline is shared. A change to `pitch` flows through every claim that depends on it, and the build tells you which ones break.",
        "Only five numbers are chosen by an engineer; everything else is derived.",
      ],
      analogy:
        "A build pipeline: source parameters go in, derived artefacts come out, and every downstream check reruns when an input changes.",
      notes:
        "Use this as the summary slide for Design. It also sets up the next two modules: Slide and Hinge are the two requirement checks hanging off the same design.",
    },
  ], designDepth),
};

const slideDepth = [
  theoremCards(
    "Headline theorems: contracts compose; arithmetic is the only design-specific work",
    [
      { tag: "ALLOCATE", h: "`contracts_meet_req m`", b: "If each half's slide ports are ≥ `m`, wiring `Asm.halves` meets `Slide.req m`. Proved once, any `m`.", color: C.blue },
      { tag: "PARTS", h: "`design_satisfies D m`", b: "Hypothesis `∀ k < holes, m ≤ overlapAt k` ⇒ `Satisfies (Conv.behaviour D .extended) Asm.halves (req m)` via `Satisfies.of_leaves`.", color: C.purple },
      { tag: "FINE", h: "`fine_satisfies`", b: "Same hypothesis ⇒ primitive rails/rungs satisfy `req m` on `Asm.halves.expand Comp.decomp` via `Satisfies.of_expansion`.", color: C.green },
    ],
    "Slide.lean L39-75",
    "Three-layer QA: system spec, subsystem contracts, component test — only the last layer mentions hole pitch.",
    "Walk the proof terms on screen: `parts_meet_contracts` and `contracts_meet_req` are the two leaves."
  ),
  proofSketch({
    title: "Proof sketch: `parts_meet_contracts` is `halfIn_iff` + one inequality per hole",
    ref: "Slide.lean L45-63",
    steps: [
      "`contracts_meet_req` is independent of `D`: pure Requirement + wiring.",
      "For `parts_meet_contracts`, case-split inner vs outer half; both rails share `(k, j)` by Design.",
      "Overlap reported at slide ports equals `overlapAt k`; hypothesis `h` supplies `m ≤ overlapAt k` for every allowed `k`.",
      "`design_satisfies` is literally `of_leaves` applied to those two lemmas.",
    ],
    analogy: "Parameterized test: the test harness is generic; only the data table (`overlapAt`) is design-specific.",
    notes: "Emphasise `minOverlap` in Convertible is the same `m` here — same slice, reused.",
  }),
  theoremCards(
    "Decidable tail: `s0_arith` and the invented minimum `minOverlap = 500`",
    [
      { tag: "CONST", h: "`minOverlap`", b: "Fixed in `Slide.lean` (EN 131-shaped fiction). Every check reads this constant.", color: C.orange },
      { tag: "D0", h: "`s0_arith`", b: "`∀ k < s0.holes, minOverlap ≤ s0.overlapAt k` — `by decide` on naturals.", color: C.green },
      { tag: "WORST", h: "k = 5", b: "Smallest overlap 900 mm ≥ 500. Tightening pitch without lengthening half eventually breaks `decide`.", color: C.purple },
    ],
    "Slide.lean L77-84",
    "Unit tests pinned to constants after a property proof — CI runs both.",
    "Live demo: pitch 400 ⇒ last overlap 400; build should reject `s0_arith` or `design_satisfies`."
  ),
  counterexample({
    title: "Failed design: last pin hole under minimum overlap — `fine_satisfies` cannot apply",
    ref: "Slide.lean L65-75; Design.overlapAt",
    cards: [
      { tag: "TWEAK", h: "pitch 400, halfLen 2400", b: "At `k = 5`: `overlapAt 5 = 2400 − 2000 = 400` mm.", color: C.red },
      { tag: "REQ", h: "`m = 500`", b: "Hypothesis `∀ k < holes, m ≤ overlapAt k` fails at `k = 5`. `design_satisfies` and `fine_satisfies` need that hypothesis.", color: C.crimson },
      { tag: "TRACE", h: "Not a wiring bug", b: "Contracts and `contracts_meet_req` still prove; only the arithmetic certificate is missing.", color: C.orange },
    ],
    analogy: "Load test passes on API shape but fails on one row of the capacity table — the adapter is fine, the parameters are not.",
    notes: "This is the intentional 'teeth' called out on the overview stats slide.",
  }),
  leanTour({
    file: "Slide.lean",
    check: "fine_satisfies",
    edit: "-- in Design params: slide.pitch := 400",
    breakMsg: "s0_arith or (∀ k, m ≤ overlapAt k) fails",
    ref: "Slide.lean L72-84",
  }),
  exercises({
    paper: [
      "With halfLen 2400, pitch 300, six holes, what is the smallest overlap? Which `k` achieves it?",
      "Write the two obligations in `Satisfies.of_leaves` for slice 1 in English (supplier vs integrator).",
    ],
    lean: [
      "Prove `500 ≤ s0.overlapAt 5` with `decide` in a scratch file, then break it with pitch 400.",
      "`#check parts_meet_contracts` — how many arguments does it expect?",
    ],
    ref: "Slide.lean",
  }),
];

// ------------------------------------------------------------------- Slide
const slide = {
  id: "Slide", file: "Slide.lean", lines: 87, part: "D",
  openEdge: "`req m` on `Asm.halves`; `minOverlap`/`s0_arith` → Convertible extended clause",
  question: "In extension mode, do the two halves always overlap enough to be safe?",
  slides: [
    {
      layout: "split", pw: 5.1,
      title: "Slice 1: in extension mode every slide joint must overlap by at least `m` mm at every pin hole",
      ref: "Slide.lean L1-36",
      points: [
        "**Question:** can the user pick any lock hole and still have enough overlap?",
        "The requirement is stated on the **open interface**: the four slide ports (two rails, two sides) each report an overlap of at least `m`.",
        "Stated before mating, so the shared overlap value is still visible.",
        "Invented value: `m = 500` mm (EN 131-shaped).",
      ],
      visual: (s, vb, D) => {
        const x0 = vb.x + 0.3, y = vb.y + 0.8, tot = vb.w - 0.6;
        D.rect(s, x0, y, tot * 0.62, 0.55, C.blueBg, C.blue, 1.5);
        D.rect(s, x0 + tot * 0.38, y + 0.9, tot * 0.62, 0.55, C.tealBg, C.teal, 1.5);
        lbl(s, "inner half", x0, y - 0.35, tot * 0.62, 0.3, { bold: true, color: C.blue, align: "left" });
        lbl(s, "outer half", x0 + tot * 0.38, y + 1.5, tot * 0.62, 0.3, { bold: true, color: C.teal, align: "right" });
        D.rect(s, x0 + tot * 0.38, y + 0.0, tot * 0.24, 1.45, C.orangeBg, null);
        D.arrow(s, x0 + tot * 0.38, y + 2.1, x0 + tot * 0.62, y + 2.1, { color: C.orange, width: 2, both: true, label: "overlap ≥ m", labelW: 1.6, labelSize: 12 });
        lbl(s, "pinned at hole k, overlap = halfLen − k·pitch", x0, y + 2.9, tot, 0.3, { italic: true });
      },
      analogy:
        "A minimum thread engagement or insertion depth: a plug has to go in at least a certain distance, whichever detent is used.",
      notes:
        "The requirement is a set of 8-tuples (the open interface has four ports per half: slide and hinge for each rail). Only the four slide components are constrained, the hinge components are free. This keeps requirement and design on the same footing: a requirement is a set of allowed port-value tuples.",
    },
    {
      layout: "flow",
      title: "One proof, two small obligations: contracts compose to the requirement, parts meet the contracts",
      ref: "Slide.lean L38-68",
      nodes: [
        { t: "requirement", s: ["`req m` on the", "wired halves"], fill: C.blueBg, line: C.blue },
        { t: "contracts", s: ["each half: both slide", "ports report ≥ m"], fill: C.card, line: C.purple },
        { t: "derived halves", s: ["`halfIn_iff`:", "rails at one `(k, j)`"], fill: C.card, line: C.purple },
        { t: "arithmetic", s: ["`∀ k < holes,", "m ≤ overlapAt k`"], fill: C.orangeBg, line: C.orange },
      ],
      edges: ["", "", ""],
      points: [
        "`contracts_meet_req`: with the contracts as the leaves, the wired result meets the requirement. Proved once for any `m`.",
        "`parts_meet_contracts`: the real half's behaviour (from Design) is inside its contract. Reduces to the arithmetic on the right.",
        "`Satisfies.of_leaves` glues them. The only thing left for a particular design is a **decidable inequality about numbers**.",
      ],
      analogy:
        "Flow-down in a requirements document: system requirement → per-subsystem allocation → component test. Each level proves its own piece; nothing is argued twice.",
      notes:
        "This is the pattern of the whole project, shown on the first slice. The requirement is allocated to the two halves, the same contract on each. The per-half proof is by cases on which half (inner or outer) and uses halfIn_iff / halfOut_iff from Design. The statement for the arithmetic is deliberately in terms of the design parameters only.",
    },
    {
      layout: "code", codeW: 6.9, codeTitle: "Slide.lean: coarse and fine satisfaction",
      title: "Coarse level by composing contracts, fine level by transfer: no new argument is needed",
      ref: "Slide.lean L64-75",
      code: [
        "theorem design_satisfies (D) (m)",
        "    (h : ∀ k < D.slide.holes,",
        "         m ≤ D.slide.overlapAt k) :",
        "  Satisfies (Conv.behaviour D .extended)",
        "            Asm.halves (req m) :=",
        "  Satisfies.of_leaves",
        "    (parts_meet_contracts D m h)",
        "    (contracts_meet_req m)",
        "",
        "theorem fine_satisfies ... :",
        "  Satisfies (Conv.fine D .extended)",
        "     (Asm.halves.expand Comp.decomp) (req m) :=",
        "  Satisfies.of_expansion (design_satisfies D m h)",
      ],
      readTitle: "READ IT AS",
      points: [
        "Each theorem is **one expression**: the earlier modules did the work.",
        "Coarse: `of_leaves` (Requirement).",
        "Fine: `of_expansion` (Hierarchy). The claim now covers the **primitive parts**: rails and rungs.",
        "Hypothesis `h` is the only design-specific fact needed.",
      ],
      analogy:
        "A test that is just three function calls because every helper already has its own tests: the assembly of previously proved lemmas is the proof.",
      notes:
        "Point out the names from earlier modules in the two proof terms. This is why the structure of the model matters: with the right lemmas, a whole requirement slice is two lines.",
    },
    {
      layout: "stats",
      title: "The concrete design D0 passes: the worst overlap is 900 mm against a 500 mm minimum",
      ref: "Slide.lean L77-84",
      stats: [
        { n: "2400", l: "half length, mm", color: C.purple },
        { n: "300", l: "pitch between pin holes, mm", color: C.purple },
        { n: "6", l: "pin holes (k = 0..5)", color: C.purple },
        { n: "900", l: "smallest overlap, at k = 5", color: C.green },
        { n: "500", l: "minimum overlap `m`", color: C.orange },
      ],
      points: [
        "`s0_arith` is `by decide`: Lean evaluates `500 ≤ 2400 - k * 300` for k = 0..5 and finds all true.",
        "The test has teeth. With pitch 400 the last hole would give 2400 − 2000 = 400 < 500, `decide` would fail and the build would break.",
        "Everything else (all behaviours, both levels) is covered by the theorem on the previous slide.",
      ],
      analogy:
        "A unit test with explicit numbers around a general property test: the general proof covers any design; the numeric check says this design meets it.",
      notes:
        "Mention that physical correctness of 500 mm is not claimed; the number is invented. What is claimed is that the formal chain from the requirement to the arithmetic is correct. Changing the pitch is a good live demo of the traceability.",
    },
  ].concat(slideDepth),
};

const hingeDepth = [
  theoremCards(
    "Headline theorems: same allocation pattern as Slide, hinge ports in a window",
    [
      { tag: "ALLOCATE", h: "`contracts_meet_req lo hi`", b: "Per-half hinge contracts `Ok lo hi` wired to `Hinge.req lo hi` on `Asm.halves`.", color: C.blue },
      { tag: "PARTS", h: "`design_satisfies` / `fine_satisfies`", b: "`∀ j < detents, Ok lo hi (angleAt j)` ⇒ satisfaction coarse then fine, same as slice 1.", color: C.purple },
      { tag: "D0", h: "`h0_arith`", b: "Detents 24°, 30°, 36° inside **[20, 40]** — proved with `omega`.", color: C.green },
    ],
    "Hinge.lean L35-71",
    "Copy-paste verification template: swap overlap for angle, reuse Hierarchy glue.",
    "The mapping slide in the overview is the cheat sheet; this card states the actual theorem names."
  ),
  proofSketch({
    title: "Proof sketch: lock detents use `posAngle_lock`; folded position is separate",
    ref: "Hinge.lean L73-89; Design L56-63",
    steps: [
      "A-frame `configs` use `j < detents` at nested slide hole `k = 0`.",
      "`parts_meet_contracts` reads `posAngle j`, which equals `angleAt j` on locks (`posAngle_lock`).",
      "Extended/stowed use `j = detents` → `foldAngle` via `posAngle_fold`, outside the A-frame window by design.",
      "`h0_fold`: `foldAngle ≤ maxFold` certifies the folded state for Convertible / AsBuilt later.",
    ],
    analogy: "Separate enums for `OPERATING` vs `STORAGE` calibration — storage must not be validated against operating tolerances.",
    notes: "README decision 14: mode-dependent `configs` are what make this sound.",
  }),
  theoremCards(
    "Fold vs window: `foldAngle` and `maxFold` are not `minAngle`/`maxAngle`",
    [
      { tag: "FOLD", h: "`foldAngle`", b: "D0 uses 2° — counts as 'flat' for stowed/extended, not an A-frame lock.", color: C.purple },
      { tag: "CAP", h: "`maxFold`", b: "ConvertibleReq field (5° for R0). `h0_fold` is `foldAngle ≤ maxFold` by `decide`.", color: C.orange },
      { tag: "WINDOW", h: "`Ok lo hi`", b: "Only **lock** indices `j < detents` appear in `h0_arith`. Folded index `j = detents` is excluded.", color: C.green },
    ],
    "Hinge.lean L83-89",
    "Two specs on one dial: operating range vs shipping latch position.",
    "If someone conflates fold with detent 0, walk `configs` per mode."
  ),
  counterexample({
    title: "Failed design (conceptual): force folded angle into the A-frame window",
    ref: "Design.lean L65-78; Hinge.lean L24-33",
    cards: [
      { tag: "BAD IDEA", h: "Only one hinge index set", b: "If extended mode had to use angles in [20, 40], a folded ~2° ladder could not be modelled.", color: C.red },
      { tag: "FIX", h: "Mode-dependent configs", b: "Extended allows `j = detents` (folded); A-frame allows `j < detents` (locks). Same parameters, different allowed pairs.", color: C.green },
      { tag: "CHECK", h: "Requirement unchanged", b: "A-frame slice still states `Ok lo hi` on hinge ports in A-frame mode only.", color: C.blue },
    ],
    analogy: "Don't validate Hibernate's `ddl-auto=create-drop` setting against production SLA metrics — different lifecycle profile.",
    notes: "Historical: this is the README decision 14 story; not a theorem failure but a modelling trap.",
  }),
  leanTour({
    file: "Hinge.lean",
    check: "h0_arith",
    edit: "-- try firstAngle := 19 on a copy",
    breakMsg: "omega fails on detent 0 below lo",
    ref: "Hinge.lean L85-89",
  }),
  exercises({
    paper: [
      "List D0 lock angles and verify manually they lie in [20, 40].",
      "Why does `parts_meet_contracts` case-split on half but not on detent index?",
    ],
    lean: [
      "`#check h0_fold` — what inequality does it state?",
      "Break `h0_arith` by setting `step := 10` and rebuilding.",
    ],
    ref: "Hinge.lean",
  }),
];

// ------------------------------------------------------------------- Hinge
const hinge = {
  id: "Hinge", file: "Hinge.lean", lines: 92, part: "D",
  openEdge: "`req lo hi`; `foldAngle`/`h0_fold` vs lock window; → Convertible aFrame clause",
  question: "In A-frame mode, is the opening angle always inside the allowed window?",
  slides: [
    {
      layout: "split", pw: 5.0,
      title: "Slice 2: in A-frame mode every hinge port must report an opening angle in a window",
      ref: "Hinge.lean L1-33",
      points: [
        "**Question:** at every lock detent, is the opening angle between `lo` and `hi`?",
        "Same open interface as Slide, but now the four **hinge** ports are constrained.",
        "`Ok lo hi a` is simply `lo ≤ a ≤ hi`. Invented window: **20° to 40°**.",
        "D0 has three detents: 24°, 30°, 36°.",
      ],
      visual: (s, vb, D) => {
        const x0 = vb.x + 0.2, w = vb.w - 0.4, y = vb.y + 1.4, scale = (a) => x0 + (a / 45) * w;
        D.rect(s, x0, y, w, 0.12, C.line);
        D.rect(s, scale(20), y - 0.35, scale(40) - scale(20), 0.82, C.greenBg, C.green, 1.5);
        lbl(s, "allowed window 20° to 40°", scale(20), y - 0.75, scale(40) - scale(20), 0.3, { bold: true, color: C.green });
        [24, 30, 36].forEach((a, j) => {
          D.oval(s, scale(a) - 0.12, y - 0.07, 0.24, 0.24, C.purple, C.purple);
          lbl(s, a + "°", scale(a) - 0.35, y + 0.6, 0.7, 0.3, { bold: true, color: C.purple, size: 13 });
          lbl(s, "detent " + j, scale(a) - 0.45, y + 0.95, 0.9, 0.3, { size: 10.5 });
        });
        [0, 10, 20, 30, 40].forEach((a) => lbl(s, String(a), scale(a) - 0.2, y + 1.5, 0.4, 0.25, { size: 10 }));
        lbl(s, "opening angle, degrees", x0, y + 1.8, w, 0.3, { italic: true });
      },
      analogy:
        "A tolerance window on a configuration setting: any discrete position of the dial must land inside the acceptable range.",
      notes:
        "Hinge is the second slice, and the point to make is how cheap it was: the same coarse leaves, the same rails and the same fine assignment as slice 1. Only the requirement, the contract and the arithmetic change.",
    },
    {
      layout: "mapping", head: ["Step", "Slide (slice 1)", "Hinge (slice 2)"],
      colW: [2.4, 4.8, 4.93], monoFirst: false, size: 14,
      title: "The method repeats: same shape as Slide, only the requirement, contract and arithmetic change",
      ref: "Hinge.lean L24-71 vs Slide.lean L28-75",
      rows: [
        ["**Requirement**", "`Slide.req m`: slide ports ≥ m", "`Hinge.req lo hi`: hinge ports in [lo, hi]"],
        ["**Contract per half**", "both slide ports ≥ m", "both hinge ports `Ok lo hi`"],
        ["**Parts meet contracts**", "via `halfIn_iff`, uses `overlapAt k`", "via `halfIn_iff`, uses `posAngle_lock`"],
        ["**Arithmetic**", "`∀ k < holes, m ≤ overlapAt k`", "`∀ j < detents, Ok lo hi (angleAt j)`"],
        ["**Coarse / fine**", "`of_leaves` then `of_expansion`", "`of_leaves` then `of_expansion`"],
      ],
      analogy:
        "The Template Method pattern: the skeleton of the verification is fixed, and each slice fills in the hooks. A third slice would copy this table again.",
      notes:
        "The point of this slide is the repetition. In a conventional workflow, a second requirement means re-doing the analysis; here the shared structure (Hierarchy, Joint, Requirement) is reused and only the arithmetic differs. The same method recurs for capability and mode requirements later.",
    },
    {
      layout: "cards", cols: 3,
      title: "The folded position is a separate hinge position, deliberately outside the A-frame angle window",
      ref: "Hinge.lean L73-89; Design.lean L43-63",
      cards: [
        { tag: "POSITIONS", h: "Locks 0..2, then folded", b: "Hinge position `j < detents` is a lock detent at `angleAt j`. Position `j = detents` is the **folded** (flat) position at `foldAngle`.", color: C.purple },
        { tag: "WHY NEEDED", h: "Folded ≈ 2° is outside 20-40°", b: "The A-frame window starts at 20°, but a stowed or extended ladder has its hinge folded flat. Without a separate fold position the model contradicts itself.", color: C.crimson },
        { tag: "CHECKED", h: "Two small facts", b: "`h0_arith`: the three detents sit in the window (via `omega`). `h0_fold`: `foldAngle ≤ maxFold`, 2 ≤ 5. Mode-dependent configs keep them apart.", color: C.green },
      ],
      analogy:
        "A device with a normal operating range and a separate storage state: the storage state must not be forced to meet the operating-range spec.",
      notes:
        "This is the folded-hinge position added later in the project (README decision 14). Before it, the hinge had only lock detents, so the A-frame angle window had to hold in every mode. Adding position `detents` as the folded position and making configurations mode-dependent fixed it without weakening the requirement.",
    },
  ].concat(hingeDepth),
};

const convertibleDepth = [
  theoremCards(
    "Headline theorems: conjunction of fine slices; arithmetic factors",
    [
      { tag: "SPEC", h: "`ConvertibleDesign.Satisfies D R`", b: "Extended fine assembly meets `Slide.req R.minOverlap` **and** A-frame fine meets `Hinge.req R.minAngle R.maxAngle`.", color: C.blue },
      { tag: "FACTOR", h: "`satisfies_of_arith`", b: "Slide hypothesis on `k` + hinge hypothesis on `j` ⇒ `D.Satisfies R` — only `Slide.fine_satisfies` and `Hinge.fine_satisfies`.", color: C.purple },
      { tag: "D0", h: "`D0_satisfies` / `D0_realisable`", b: "Instantiate R0 with `s0_arith` + `h0_arith`; witness all three mode assemblies inhabited.", color: C.green },
    ],
    "Convertible.lean L30-57",
    "Integration gate = AND of profile test suites; each profile proof is independent.",
    "`D0_satisfies` is the first big headline in the README scoreboard."
  ),
  proofSketch({
    title: "Proof sketch: `satisfies_of_arith` is two `decide`/`omega` certificates glued",
    ref: "Convertible.lean L39-49",
    code: [
      "theorem satisfies_of_arith D R",
      "    (hs : ∀ k < holes, R.minOverlap ≤ overlapAt k)",
      "    (hh : ∀ j < detents, Ok R.minAngle R.maxAngle (angleAt j)) :",
      "  D.Satisfies R :=",
      "  ⟨Slide.fine_satisfies D R.minOverlap hs,",
      "    Hinge.fine_satisfies D R.minAngle R.maxAngle hh⟩",
    ],
    steps: [
      "Unpack `Satisfies` as a conjunction of two fine-level claims.",
      "Slide column arithmetic never mentions hinge parameters; hinge column never mentions pitch.",
      "Changing one column's tolerance box does not reshape the other proof obligation.",
    ],
    analogy: "Microservices with separate health checks; the gateway returns 200 only if both are green.",
    notes: "Capability fields in `ConvertibleReq` are for later modules — call that out so nobody thinks D0 proves reach yet.",
  }),
  proofSketch({
    title: "Proof sketch: `D0_realisable` — three mode witnesses from Design",
    ref: "Convertible.lean L52-57; Design realisable_*",
    steps: [
      "Extended: `realisable_extension_fine` (needs holes > 0).",
      "A-frame: `realisable_aframe_fine` (needs detents > 0).",
      "Stowed: `realisable_stowed_fine` unconditionally.",
      "Conjunction ⇒ satisfaction claims are about nonempty behaviour sets, not empty types.",
    ],
    analogy: "Staging deploy smoke tests per environment before running conformance suites.",
    notes: "Pair with Requirement.Realisable from session 2.",
  }),
  counterexample({
    title: "Failed integration: design can pass slice 1 and fail slice 2 (or vice versa)",
    ref: "Convertible.lean L30-49",
    cards: [
      { tag: "SLIDE OK", h: "Overlap arithmetic passes", b: "`satisfies_of_arith` needs **both** `hs` and `hh`. Good overlap at every hole does not fix a bad detent angle.", color: C.orange },
      { tag: "HINGE OK", h: "Angles in window", b: "Symmetric: perfect locks do not rescue pitch that violates `minOverlap`.", color: C.orange },
      { tag: "CONJUNCTION", h: "`Satisfies`", b: "Type-level convertible ladder is the AND. One failed certificate blocks `D0_satisfies`-style claims.", color: C.red },
    ],
    analogy: "Ship checklist: passing backend load tests does not waive a failed accessibility audit.",
    notes: "Good bridge to session 6 closing: Convertible is only constraint half of R0; capabilities come in part F.",
  }),
  leanTour({
    file: "Convertible.lean",
    check: "D0_satisfies",
    edit: "-- weaken R0.minOverlap or break h0_arith in Hinge",
    breakMsg: "D0_satisfies does not apply",
    ref: "Convertible.lean L48-57",
  }),
  exercises({
    paper: [
      "Write `ConvertibleDesign.Satisfies` in English as two bullet requirements on the **same** D0 rails.",
      "Which fields of `R0` are unused in `satisfies_of_arith`?",
    ],
    lean: [
      "`#check D0_realisable` — how many conjuncts?",
      "State the types of `hs` and `hh` in `satisfies_of_arith` without opening Slide/Hinge.",
    ],
    ref: "Convertible.lean",
  }),
];

// ------------------------------------------------------------------- Convertible
const convertible = {
  id: "Convertible", file: "Convertible.lean", lines: 59, part: "D",
  openEdge: "AND of Slide+Hinge fine checks; `D0_realisable`; R0 capability fields → Capability/Modes",
  question: "Does one design meet the requirements of both modes at once?",
  slides: [
    {
      layout: "mapping", head: ["`ConvertibleReq` field", "Meaning", "`R0` value"],
      colW: [3.2, 6.43, 2.5], size: 14, monoFirst: true,
      title: "ConvertibleReq bundles every number the requirement set mentions, and R0 fills them in",
      ref: "Convertible.lean L14-46",
      rows: [
        ["minOverlap", "Slide overlap at every pin hole, mm", "500"],
        ["minAngle, maxAngle", "A-frame opening-angle window, degrees", "20, 40"],
        ["maxStowed", "Longest permitted stowed length, mm", "2500"],
        ["maxFold", "Largest angle that counts as folded flat, degrees", "5"],
        ["reachOverlap", "Capability: can extend to an overlap of at most this, mm", "1000"],
        ["workLo, workHi", "Capability: can lock at some angle in this range, degrees", "28, 34"],
      ],
      analogy:
        "A struct of configuration constants, a single source of truth that every check reads. Change `R0` and all the checks that mention that field re-run.",
      notes:
        "Constraints (overlap, angle window, stowed length, fold) say what must hold at every position. Capabilities (reachOverlap, workLo/workHi) say what must be possible. Capabilities are used from Capability.lean onwards; this module only uses the first three fields. Pre-announce the constraint versus capability duality for part F.",
    },
    {
      layout: "code", codeW: 7.0, codeTitle: "Convertible.lean: both modes in one statement",
      title: "A design satisfies the requirement set when both modes hold, checked by two arithmetic facts",
      ref: "Convertible.lean L30-49",
      code: [
        "def ConvertibleDesign.Satisfies D R :=",
        "  Satisfies (Conv.fine D .extended)",
        "    (Asm.halves.expand Comp.decomp)",
        "    (Slide.req R.minOverlap) ∧",
        "  Satisfies (Conv.fine D .aFrame)",
        "    (Asm.halves.expand Comp.decomp)",
        "    (Hinge.req R.minAngle R.maxAngle)",
        "",
        "theorem satisfies_of_arith D R",
        "    (hs : ∀ k < holes, minOverlap ≤ overlapAt k)",
        "    (hh : ∀ j < detents, Ok minAngle maxAngle ..) :",
        "  D.Satisfies R := ⟨Slide.fine_satisfies .., ..⟩",
        "",
        "theorem D0_satisfies : D0.Satisfies R0 :=",
        "  D0.satisfies_of_arith R0 s0_arith h0_arith",
      ],
      readTitle: "READ IT AS",
      points: [
        "`Satisfies` is a **conjunction**: one clause per mode, each over the fully decomposed assembly.",
        "The two requirements are independent (slide arithmetic mentions only the slide design; hinge arithmetic only the hinge design).",
        "So the whole check collapses to **two numeric inequalities**, which `decide` and `omega` already proved for D0.",
      ],
      psize: 14,
      analogy:
        "An integration test that is the AND of the per-profile test suites, which pass independently.",
      notes:
        "This slide is the top of the two-slice design. `D0_satisfies` is the first headline theorem: the concrete convertible ladder, at the level of primitive rails and rungs, meets both mode requirements.",
    },
    {
      layout: "cards", cols: 3,
      title: "What this module establishes, and what other modules still check",
      ref: "Convertible.lean L12-57",
      cards: [
        { tag: "HERE", h: "Two modes, one design", b: "`D0_satisfies`: overlap in extension mode and angle window in A-frame mode, for the same rails.", color: C.green },
        { tag: "HERE", h: "Non-vacuity", b: "`D0_realisable`: each of the three mode assemblies has at least one behaviour, so the satisfaction claims are not trivially true.", color: C.green },
        { tag: "ELSEWHERE", h: "Stowed length, fold, capabilities", b: "`maxStowed` and `maxFold` are used on as-built individuals (AsBuilt); the capability numbers and per-mode requirements arrive in Capability and Modes.", color: C.orange },
      ],
      analogy:
        "A release checklist: some items are ticked in this module, others are owned by later modules. The checklist says which.",
      notes:
        "Keeps the audience honest about scope: the Convertible module does not yet say anything about stowed behaviour or capabilities for the type-level design. Those come back in Modes.lean where every mode has a constraint and a capability.",
    },
  ].concat(convertibleDepth),
};

const asbuiltDepth = [
  theoremCards(
    "Headline theorems: tolerance box, worst corners, reuse type-level proofs",
    [
      { tag: "DATA", h: "`Tol` / `MeasuredLadder`", b: "Intervals per dimension; `Conforms` means each measurement ∈ its interval. `toDesign` projects to a nominal `ConvertibleDesign`.", color: C.gold },
      { tag: "SLIDE", h: "`overlap_conformant`", b: "Single `WorstCaseOK` on `[halfLen.lo, pitch.hi]` lifts to every conformant slide measurement.", color: C.blue },
      { tag: "HINGE", h: "`angle_conformant`", b: "Symmetric worst-case box on first angle + step; proves lock angles stay in `[lo, hi]`.", color: C.purple },
      { tag: "TOP", h: "`asBuilt_satisfies`", b: "If box passes worst-case checks ⇒ any conformant individual satisfies both fine mode requirements.", color: C.green },
    ],
    "AsBuilt.lean L13-132",
    "Semantic versioning range: prove once at min/max compatible versions; all instances in range inherit.",
    "Four cards — if layout wraps, facilitator reads top two then bottom two."
  ),
  proofSketch({
    title: "Proof sketch: worst-case overlap moves subtraction to one inequality",
    ref: "AsBuilt.lean L32-52",
    steps: [
      "Smallest overlap: smallest `halfLen`, largest `pitch`, largest hole index `holes - 1`.",
      "`WorstCaseOK`: `m + (holes-1)*pitch.hi ≤ halfLen.lo` — no chained nat subtraction on the conformant side.",
      "For conformant `x`, monotonicity bounds `x`′s overlap below the nominal worst case; `omega` closes.",
      "`asBuilt_satisfies` calls `Slide`/`Hinge` fine theorems on `x.toDesign d` — no duplicate slice proofs.",
    ],
    analogy: "Worst-case compiler flag matrix: one CI job on extreme flags covers the whole hyper-rectangle.",
    notes: "Angle and stowed/fold rows follow the same monotone pattern; overview table lists D0 numbers.",
  }),
  theoremCards(
    "D0 tolerance box `td0`: five `by decide` worst-case certificates",
    [
      { tag: "td0_slide_worst", h: "Overlap", b: "500 + 5·301 ≤ 2390", color: C.orange },
      { tag: "td0_hinge_worst", h: "Angle", b: "20 ≤ 23 and 25+2·7 ≤ 40 (tight 39°)", color: C.purple },
      { tag: "td0_stowed/fold", h: "Length & fold", b: "`td0_stowed_worst`, `td0_fold_worst` for max stowed and max fold angle", color: C.green },
    ],
    "AsBuilt.lean L139-151",
    "Pinned regression tests for the tolerance spreadsheet — edit one hi bound and watch decide fail.",
    "Angle margin 39° vs 40° is the teaching example on the overview mapping slide."
  ),
  counterexample({
    title: "Failed individual: measurement outside the box — conformity fails before satisfaction",
    ref: "AsBuilt.lean L13-52",
    cards: [
      { tag: "MEASURED", h: "halfLen = 2389 mm", b: "Below `td0.slide.halfLen.lo = 2390` — not `Conforms`.", color: C.red },
      { tag: "NO THEOREM", h: "`overlap_conformant`", b: "Hypothesis `hc : d.Conforms x` is missing. Worst-case proof does not apply to this serial number.", color: C.crimson },
      { tag: "PROCESS", h: "Inspection gate", b: "The model assumes conformity from metrology; garbage measurement ⇒ no certificate.", color: C.orange },
    ],
    analogy: "npm install outside declared `engines` range — you don't get the vendor warranty bundle.",
    notes: "Contrast with type-level D0: nominal design can satisfy while a non-conformant unit does not.",
  }),
  leanTour({
    file: "AsBuilt.lean",
    check: "asBuilt_satisfies",
    edit: "-- td0.slide.pitch.hi := 302 (or break td0_hinge_worst step.hi)",
    breakMsg: "td0_*_worst or asBuilt_satisfies hypotheses fail",
    ref: "AsBuilt.lean L125-151",
  }),
  exercises({
    paper: [
      "For overlap worst-case, explain why increasing `pitch.hi` hurts but increasing `halfLen.hi` does not fix the slide check.",
      "If `step.hi` were 8°, would `td0_hinge_worst` still pass? Show the arithmetic.",
    ],
    lean: [
      "Locate `WorstCaseOK` and restate it in English.",
      "Trace `asBuilt_satisfies` proof term to the two `fine_satisfies` calls.",
    ],
    ref: "AsBuilt.lean",
  }),
];

// ------------------------------------------------------------------- AsBuilt
const asbuilt = {
  id: "AsBuilt", file: "AsBuilt.lean", lines: 153, part: "D",
  openEdge: "`TolConvertible` worst corners; `toDesign` + unchanged Slide/Hinge; td0 → inspection gate",
  question: "If a real ladder is within tolerance of the design, does it still meet the requirements?",
  slides: [
    {
      layout: "split", pw: 5.0,
      title: "AsBuilt: design values carry tolerances, and a measured ladder is an individual inside the box",
      ref: "AsBuilt.lean L13-52",
      points: [
        "**Question:** the design says 2400 mm; real parts are never exactly 2400. What now?",
        "`Tol` is an interval `[lo, hi]`. A tolerance design has an interval per dimension.",
        "A `MeasuredLadder` has actual values. It **conforms** if each measurement is inside its interval.",
        "Type-level design vs individual: the as-built ladder is an instance of the design, not the design itself.",
      ],
      visual: (s, vb, D) => {
        const rows = [["halfLen", 2390, 2410, 2400, "mm"], ["pitch", 299, 301, 300, "mm"], ["firstAngle", 23, 25, 24, "°"]];
        rows.forEach((r, i) => {
          const y = vb.y + 0.3 + i * 1.15;
          lbl(s, r[0], vb.x, y, 1.4, 0.4, { bold: true, color: C.ink, align: "left", size: 13 });
          const x0 = vb.x + 1.5, w = vb.w - 1.7;
          D.rect(s, x0, y + 0.1, w, 0.28, C.goldBg, C.gold, 1.5);
          lbl(s, String(r[1]), x0 - 0.1, y + 0.45, 0.7, 0.28, { size: 11, align: "left" });
          lbl(s, String(r[2]), x0 + w - 0.6, y + 0.45, 0.7, 0.28, { size: 11, align: "right" });
          D.oval(s, x0 + w * 0.5 - 0.12, y + 0.16, 0.24, 0.24, C.orange, C.orange);
          lbl(s, "nominal " + r[3], x0 + w * 0.5 - 0.7, y + 0.45, 1.4, 0.28, { size: 11, color: C.orange, bold: true });
        });
        lbl(s, "tolerance interval; the dot is one measured individual", vb.x, vb.y + 3.8, vb.w, 0.3, { italic: true });
      },
      analogy:
        "Version ranges in dependency management: a component may be any version in `[lo, hi]`, and the guarantee must hold for every allowed version.",
      notes:
        "Only the design dimensions that feed the arithmetic carry tolerances: half length and pitch for the slide joint, first angle, step and fold angle for the hinge. The number of holes and detents are exact counts.",
    },
    {
      layout: "code", codeW: 7.0, codeTitle: "AsBuilt.lean: worst corner of the slide tolerance box",
      title: "Check only the worst corner: if it passes, every conformant individual passes",
      ref: "AsBuilt.lean L32-52",
      code: [
        "-- worst corner: shortest halves,",
        "-- largest pitch, last pin hole",
        "def WorstCaseOK (d) (m : ℕ) : Prop :=",
        "  m + (d.holes - 1) * d.pitch.hi",
        "    ≤ d.halfLen.lo",
        "",
        "theorem overlap_conformant (d) (m)",
        "    (hw : d.WorstCaseOK m)",
        "    (x : MeasuredSlide) (hc : d.Conforms x) :",
        "  ∀ k < d.holes,",
        "    m ≤ (x.toDesign d).overlapAt k",
        "-- proof: k * pitch ≤ (holes-1) * pitch.hi,",
        "-- then omega",
      ],
      readTitle: "READ IT AS",
      points: [
        "Overlap is `halfLen − k·pitch`: **smallest** when `halfLen` is smallest, `pitch` largest and `k` is the last hole.",
        "One inequality at that corner covers the whole box. It is monotone, so it is enough to check the extreme.",
        "The theorem lifts that single check to **any** individual whose measurements are inside the box.",
      ],
      psize: 14,
      analogy:
        "Worst-case tolerance stack-up: check the extreme combination once, and every part inside the tolerances is automatically fine.",
      notes:
        "The proof depends on monotonicity: k·pitch ≤ (holes−1)·pitch.hi uses k ≤ holes−1 and pitch ≤ pitch.hi. Natural-number subtraction is a trap in general; the worst-case form avoids it by moving everything to one side (`m + ... ≤ halfLen.lo`).",
    },
    {
      layout: "mapping", head: ["Check", "Worst-case condition", "D0 numbers", "Passes?"],
      colW: [2.4, 4.4, 3.6, 1.73], size: 14, monoFirst: false,
      title: "Five worst-case checks for the tolerance box td0: all of them pass, by `decide`",
      ref: "AsBuilt.lean L74-151",
      rows: [
        ["**Overlap**", "m + (holes−1)·pitch.hi ≤ halfLen.lo", "500 + 5·301 = 2005 ≤ 2390", "yes"],
        ["**Angle, low**", "lo ≤ firstAngle.lo", "20 ≤ 23", "yes"],
        ["**Angle, high**", "firstAngle.hi + (detents−1)·step.hi ≤ hi", "25 + 2·7 = 39 ≤ 40", "yes"],
        ["**Stowed length**", "halfLen.hi ≤ L", "2410 ≤ 2500", "yes"],
        ["**Folded angle**", "foldAngle.hi ≤ F", "3 ≤ 5", "yes"],
      ],
      note: "The angle margin is the tightest: 39° against 40°. A step tolerance up to 8 would break it: 25 + 2·8 = 41 > 40.",
      analogy:
        "A tolerance stack-up spreadsheet whose rows are compiled and checked: no cell can be edited without the check re-running.",
      notes:
        "Walk each row: lower bound on angle uses the smallest first angle, upper bound uses the largest first angle plus the largest step at the last detent. For stowed length the worst case is the longest half. For fold, the largest fold angle. The numbers are invented. 39° versus 40° is a good teaching example for how a thin margin shows up.",
    },
    {
      layout: "flow",
      title: "The as-built theorem: a conformant individual inherits both mode requirements from the type-level design",
      ref: "AsBuilt.lean L104-132",
      nodes: [
        { t: "tolerance box", s: ["`TolConvertible`"], fill: C.goldBg, line: C.gold },
        { t: "worst-case checks", s: ["slide and hinge,", "by arithmetic"], fill: C.orangeBg, line: C.orange },
        { t: "any individual", s: ["`MeasuredLadder`", "that conforms"], fill: C.card, line: C.gold },
        { t: "satisfies both modes", s: ["fine-level", "assembly"], fill: C.greenBg, line: C.green },
      ],
      edges: ["", "", ""],
      points: [
        "`asBuilt_satisfies` is the theorem. `MeasuredLadder.toDesign` turns an individual's measurements into an ordinary `ConvertibleDesign`.",
        "Then `Slide.fine_satisfies` and `Hinge.fine_satisfies` apply **unchanged**.",
        "So the type-level proof is reused for every individual: the tolerance check is the only extra work.",
      ],
      analogy:
        "A certificate of conformance: the design is proved once; every serial number inside tolerance inherits the proof without a new analysis.",
      notes:
        "This closes the traceability loop on the production side: requirement, design, tolerance box, as-built individual. The only assumption added is that the measurement lies in the tolerance interval, which is a physical fact supplied from outside the model (inspection).",
    },
  ].concat(asbuiltDepth),
};

module.exports = { modules: [design, slide, hinge, convertible, asbuilt] };
