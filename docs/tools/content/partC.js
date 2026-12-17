// Part C: Operation (Operation, Reach) -- 8 slides.
const { C, F, T } = require("../lib");
const { rosetta, leanTour, exercises, theoremCards, proofSketch, counterexample } = require("./deepCommon");

// ------------------------------------------------------------------- Operation
const operation = {
  id: "Operation", file: "Operation.lean", lines: 59, part: "C",
  question: "How does an individual ladder move between configurations, and which are unsafe?",
  slides: [
    {
      layout: "split", pw: 4.9,
      title: "Operation: a ladder in use is a small state machine with guarded transitions",
      ref: "Operation.lean L15-27",
      points: [
        "**Question:** what can a user do, and what must never happen?",
        "A configuration `Cfg` has three fields: `mode` (stowed, A-frame, extended), `pins` (locks engaged) and `loaded`.",
        "Seven actions: change mode, engage or release a pin, load, unload.",
        "`Move c a c'` is the **transition relation**: it holds only if the action is allowed in `c`.",
      ],
      visual: (s, vb, D) => {
        const bw = 1.7, bh = 0.75;
        const st = D.box.bind(D);
        const stowed = { x: vb.x + vb.w / 2 - bw / 2, y: vb.y + 0.1 }, af = { x: vb.x + 0.1, y: vb.y + 2.3 }, ex = { x: vb.x + vb.w - bw - 0.1, y: vb.y + 2.3 };
        st(s, stowed.x, stowed.y, bw, bh, "stowed", "pins 0, unloaded", { fill: C.slateBg, line: C.slate, size: 12, lineW: 2, round: true });
        st(s, af.x, af.y, bw, bh, "A-frame", "pins 0..2, load?", { fill: C.purpleBg, line: C.purple, size: 12, lineW: 2, round: true });
        st(s, ex.x, ex.y, bw, bh, "extended", "pins 0..2, load?", { fill: C.orangeBg, line: C.orange, size: 12, lineW: 2, round: true });
        D.arrow(s, stowed.x + 0.35, stowed.y + bh + 0.05, af.x + bw - 0.4, af.y - 0.05, { color: C.purple, width: 2, label: "toAFrame", labelW: 1.1 });
        D.arrow(s, stowed.x + bw - 0.35, stowed.y + bh + 0.05, ex.x + 0.4, ex.y - 0.05, { color: C.orange, width: 2, label: "extend", labelW: 1.0 });
        T(s, "stow (only when unloaded) returns to stowed from either", { x: vb.x, y: vb.y + 3.5, w: vb.w, h: 0.5, size: 12, italic: true, color: C.muted, align: "center", margin: 0, space: 0 });
        T(s, "engagePin / releasePin / load / unload are self-loops that change `pins` or `loaded`", { x: vb.x, y: vb.y + 3.95, w: vb.w, h: 0.5, size: 12, italic: true, color: C.muted, align: "center", margin: 0, space: 0 });
      },
      analogy:
        "A UML state machine, or a protocol specification: states, events, and guards that decide which transitions are legal.",
      notes:
        "Walk through the three modes and the seven actions. The state is a record, not a free-standing enum: mode plus a lock count plus a loaded flag. The model is deliberately tiny, but it has exactly the shape of a real operating-procedure model. Later, IES.lean interprets each configuration as a State of the individual ladder.",
    },
    {
      layout: "code", codeW: 7.0, codeTitle: "Operation.lean: the transition relation (abbreviated)",
      title: "Each transition is a constructor with its guard as a hypothesis, so illegal moves are unrepresentable",
      ref: "Operation.lean L29-38",
      code: [
        "inductive Move : Cfg → Act → Cfg → Prop",
        "  | toAFrame (p) :",
        "      Move ⟨.stowed, p, false⟩ .toAFrame",
        "           ⟨.aFrame, p, false⟩",
        "  | engagePin (m p l) :",
        "      m ≠ .stowed → p < 2 →",
        "      Move ⟨m, p, l⟩ .engagePin ⟨m, p+1, l⟩",
        "  | load (m p) : m ≠ .stowed →",
        "      (m = .extended → 2 ≤ p) →",
        "      (m = .aFrame  → 1 ≤ p) →",
        "      Move ⟨m, p, false⟩ .load ⟨m, p, true⟩",
        "  | stow (m p) : m ≠ .stowed →",
        "      Move ⟨m, p, false⟩ .stow ⟨.stowed, 0, false⟩",
      ],
      readTitle: "READ IT AS",
      points: [
        "Each line is one rule of the operating manual: **before-state, action, after-state**, plus any conditions.",
        "`load` is guarded: extended needs two pins, A-frame needs one. The rule encodes the safety policy.",
        "`stow` empties the lock count and requires the ladder to be unloaded.",
        "A guard that is missing means a move that should be forbidden is allowed. Next slides: how we check that.",
      ],
      psize: 13.5,
      analogy:
        "A transition table in a firmware state machine: `(state, event, guard) → new state`. Anything not in the table cannot happen.",
      notes:
        "In Lean an `inductive` predicate is exactly a rule system: the only ways to establish `Move c a c'` are the listed constructors. The guards are arguments, so using a constructor obliges the caller to prove the guard. The model does not say when a user chooses an action; only what the legal moves are.",
    },
    {
      layout: "cards", cols: 2,
      title: "`Safe` is the rule we care about, stated on a single configuration",
      ref: "Operation.lean L40-42",
      cards: [
        { tag: "RULE 1", h: "Extended and loaded: at least two pins", b: "`loaded → mode = extended → 2 ≤ pins`. The two halves must be pinned together before anyone climbs.", color: C.orange },
        { tag: "RULE 2", h: "A-frame and loaded: at least one lock", b: "`loaded → mode = aFrame → 1 ≤ pins`. The spreader must be engaged before the A-frame is loaded.", color: C.purple },
      ],
      bsize: 16,
      analogy:
        "An `assert` in the code, or a safety interlock: a condition that must hold in every state. The numbers are invented and shaped like EN 131.",
      notes:
        "Safe is a property of one configuration, not of a run. Note it says nothing about the stowed mode because the ladder cannot be loaded there (guards). The next slide asks the interesting question: do the moves ever get us into a configuration that violates Safe?",
    },
    {
      layout: "split", pw: 5.6, visualSide: "right",
      title: "`safe_preserved`: every one of the seven moves keeps `Safe` true, and the proof once found a model bug",
      ref: "Operation.lean L44-57",
      points: [
        "**Theorem:** if `Safe c` and `Move c a c'`, then `Safe c'`. An **inductive invariant**: one step at a time.",
        "The proof is a case analysis over the seven constructors: one small obligation per rule.",
        "`engagePin` needs a little arithmetic (`omega`); `load` is discharged by its own guards; the other five end with `loaded = false`, so both rules hold trivially.",
        "**The bug:** the first version let `engagePin` fire while stowed. The proof failed, which showed a real hole in the model. Adding `m ≠ .stowed` guards fixed it.",
      ],
      visual: (s, vb, D) => {
        D.rect(s, vb.x, vb.y, vb.w, 3.9, C.card, C.line);
        T(s, "proof by cases", { x: vb.x + 0.2, y: vb.y + 0.1, w: vb.w - 0.4, h: 0.35, size: 13, bold: true, color: C.orange, margin: 0, space: 0 });
        const rows = [["toAFrame", "ok"], ["extend", "ok"], ["stow", "ok"], ["engagePin", "omega"], ["releasePin", "ok"], ["load", "uses guards"], ["unload", "ok"]];
        rows.forEach((r, i) => {
          const y = vb.y + 0.55 + i * 0.4;
          D.pill(s, vb.x + 0.25, y, 1.7, 0.32, r[0], C.slate, C.white, 11);
          T(s, r[1], { x: vb.x + 2.1, y, w: vb.w - 2.3, h: 0.32, size: 12, color: r[1] === "ok" ? C.green : C.orange, bold: true, valign: "middle", margin: 0, space: 0 });
        });
      },
      analogy:
        "A property-based test with a symbolic state: instead of sampling runs, check that each transition rule keeps the assertion true. A failure points at the rule to fix.",
      notes:
        "Tell the story honestly: this is a real example of formal proof finding a modelling error. The first draft allowed engaging locks on a stowed ladder, which breaks the structural expectation that stowed means no locks. The theorem failed at engagePin; the fix was to add the guard to engagePin, releasePin and load. Reach.lean then proves that this really gives the right reachable set.",
    },
    theoremCards(
      "Depth: Move, Safe, safe_preserved (full statements)",
      [
        {
          tag: "LTS",
          h: "Move",
          b:
            "`inductive Move : Cfg → Act → Cfg → Prop` — seven constructors; guards in arguments " +
            "(`m ≠ .stowed`, `p < 2`, load pin thresholds, `stow` clears pins).",
        },
        {
          tag: "SAFE",
          h: "Safe c",
          b:
            "`(loaded → extended → 2 ≤ pins) ∧ (loaded → aFrame → 1 ≤ pins)` — stated on a configuration, not a run.",
        },
        {
          tag: "INVARIANT",
          h: "Move.safe_preserved",
          b:
            "`theorem Move.safe_preserved (h : Move c a c') (hs : Safe c) : Safe c'` — case split on the seven rules.",
          color: C.green,
        },
      ],
      "Operation.lean L31-57",
      "Transition system + inductive invariant — firmware review shape.",
      "Bug story belongs on overview slide; depth card states the obligation engagePin must discharge.",
    ),
    proofSketch({
      title: "Depth: safe_preserved case analysis",
      ref: "Operation.lean L45-57",
      steps: [
        "Unfold `Safe c` into two implications (extended-loaded and aframe-loaded).",
        "Moves that keep `loaded = false` trivialize both — antecedent false.",
        "`load` uses constructor hypotheses `2 ≤ p` / `1 ≤ p` exactly when loading in extended / aframe.",
        "`engagePin`: when loaded, need `omega` to push inequalities through `p+1` — needs `p < 2` guard and `m ≠ stowed`.",
      ],
      analogy:
        "Symbolic exhaustive switch on an enum action: each arm is a micro-proof obligation.",
      notes:
        "Walk engagePin failure with stowed: without `m ≠ .stowed`, ladder could accumulate pins while folded — proof breaks first.",
    }),
    counterexample({
      title: "Depth: the engagePin-while-stowed bug (negative test)",
      ref: "Operation.lean L35; project history",
      cards: [
        {
          tag: "BUG",
          h: "Missing stowed guard",
          b: "Allow `engagePin` at `⟨.stowed, 0, false⟩` → `pins = 1` while stowed. Contradicts Shape in Reach and real ops manuals.",
        },
        {
          tag: "PROOF",
          h: "safe_preserved fails",
          b: "Case `engagePin` cannot show Safe after transition — Lean points here before Reach is updated.",
        },
        {
          tag: "FIX",
          h: "Guard on three rules",
          b: "`engagePin`, `releasePin`, `load` require `m ≠ .stowed` — matches 'no servicing locks when packed'.",
        },
      ],
      analogy:
        "Mutation testing on a state machine: remove an interlock, invariant test fails, patch the guard not the theorem.",
      notes:
        "Honest engineering story — theorem acted as CI for the model, not post-hoc rationalization.",
    }),
    rosetta(
      [
        ["`inductive Move`", "Rule system / transition relation", "Firmware table: only listed moves exist"],
        ["Constructor guards", "Preconditions on events", "Interlocks before state change"],
        ["`Safe`", "Invariant predicate", "assert on configuration snapshot"],
        ["`safe_preserved`", "Inductive step lemma", "Each transition rule preserves the assert"],
      ],
      "Operation.lean L31-45",
      "State-machine vocabulary only — no category theory.",
    ),
    leanTour({
      file: "Operation.lean",
      check: "Move.safe_preserved",
      edit: "-- remove `m ≠ .stowed` from engagePin and try to prove safe_preserved",
      breakMsg: "engagePin case / omega fails",
      ref: "Operation.lean L35-57",
    }),
    exercises({
      paper: [
        "Tabulate each action: does it change mode, pins, or loaded? Which combinations are impossible by construction?",
        "Write Safe as two user-facing rules (EN 131 shaped). Which constructor enforces each?",
      ],
      lean: [
        "Case-split exercise: for `load`, read off the hypotheses needed for extended vs aframe.",
        "Optional: `#check Move.engagePin` — print guard types.",
      ],
      ref: "Operation.lean",
    }),
  ],
  openEdge: "Defines moves and step invariants only — initial state, Reach, and exact reachable set are Reach.lean; IES State mapping is Part G.",
};

// ------------------------------------------------------------------- Reach
const reach = {
  id: "Reach", file: "Reach.lean", lines: 114, part: "C",
  question: "Starting from a stowed ladder, which configurations can ever occur, and are all of them safe?",
  slides: [
    {
      layout: "split", pw: 5.2,
      title: "Reach: safety needs to hold on the configurations a real ladder can actually get into",
      ref: "Reach.lean L17-32",
      points: [
        "**Question:** `safe_preserved` assumes we start safe. Do we? And which states can occur at all?",
        "`Cfg.init` is stowed, no pins, unloaded. `Reach c` means \"some finite sequence of moves leads from `init` to `c`\".",
        "`Reach.safe`: **every reachable configuration is safe**, by induction on the run.",
        "Two corollaries state the operating rules in the user's words.",
      ],
      visual: (s, vb, D) => {
        D.oval(s, vb.x, vb.y, vb.w, 3.9, C.card, C.slate, 2);
        T(s, "all configurations", { x: vb.x + 0.3, y: vb.y + 0.15, w: vb.w - 0.6, h: 0.3, size: 11.5, color: C.slate, bold: true, align: "center", margin: 0, space: 0 });
        D.oval(s, vb.x + 0.9, vb.y + 0.75, vb.w - 1.8, 2.7, C.greenBg, C.green, 2);
        T(s, "Safe", { x: vb.x + 1.2, y: vb.y + 0.85, w: vb.w - 2.4, h: 0.3, size: 12, bold: true, color: C.green, align: "center", margin: 0, space: 0 });
        D.oval(s, vb.x + 1.7, vb.y + 1.4, vb.w - 3.4, 1.5, C.blueBg, C.blue, 2);
        T(s, "Reach (from init)", { x: vb.x + 1.8, y: vb.y + 1.5, w: vb.w - 3.6, h: 0.5, size: 12, bold: true, color: C.blue, align: "center", margin: 0, space: 0 });
        D.pill(s, vb.x + vb.w / 2 - 0.55, vb.y + 2.05, 1.1, 0.35, "init", C.blue, C.white, 11);
        D.oval(s, vb.x + 0.3, vb.y + 1.75, 0.25, 0.25, C.red, C.red);
        T(s, "unsafe, e.g. extended, loaded, 1 pin", { x: vb.x + 0.05, y: vb.y + 3.55, w: vb.w - 0.1, h: 0.3, size: 11, italic: true, color: C.red, align: "center", margin: 0, space: 0 });
      },
      analogy:
        "Model checking of a protocol: explore from the initial state and prove the assertion holds everywhere you can get to.",
      notes:
        "Without an initial state the safety theorem is conditional: if you are in a safe state you stay safe. With the initial state, the theorem becomes unconditional for any ladder that starts stowed. The picture shows the nesting: Reach is inside Safe. The next slide shows that Reach is not trivially tiny.",
    },
    {
      layout: "code", codeW: 6.6, codeTitle: "Reach.lean: reachability and its safety",
      title: "Reachability is an inductive definition, and safety is a one-line induction",
      ref: "Reach.lean L21-37",
      code: [
        "inductive Reach : Cfg → Prop",
        "  | init : Reach Cfg.init",
        "  | step : Reach c → Move c a c'",
        "           → Reach c'",
        "",
        "theorem Reach.safe (h : Reach c) :",
        "    Safe c := by",
        "  induction h with",
        "  | init => exact Cfg.init_safe",
        "  | step _ hm ih =>",
        "      exact hm.safe_preserved ih",
      ],
      readTitle: "READ IT AS",
      points: [
        "A reachable configuration is either `init` or the result of one more move from a reachable one.",
        "To prove a property of all reachable states, prove it for `init` and prove each move preserves it. That is exactly what `Operation.lean` did.",
        "So the induction step is **already a proved theorem**, just reused.",
      ],
      psize: 14,
      analogy:
        "Loop-invariant reasoning: establish the invariant before the loop (init), show each iteration keeps it (a move), and conclude it at every exit.",
      notes:
        "This is textbook inductive-invariant verification. The step case is a single call to Move.safe_preserved. The base case Cfg.init_safe: stowed implies not loaded, so both premises of Safe are vacuously false.",
    },
    {
      layout: "compare",
      title: "`reach_iff` pins the reachable set down exactly, so the safety claim is not vacuous",
      ref: "Reach.lean L43-100",
      left: {
        h: "Soundness (easy direction)",
        color: C.blue,
        pts: [
          "Reachable implies `Safe` and `Shape`.",
          "`Shape`: at most two pins, and stowed means no pins and unloaded.",
          "Both are inductive invariants, proved like `Safe`.",
        ],
      },
      right: {
        h: "Completeness (the new work)",
        color: C.green,
        pts: [
          "Every configuration that is `Safe` and has the right `Shape` **is** reachable.",
          "Proof: go to the mode, engage pins one at a time (`reach_pins`), then load if the guards allow.",
          "So no safe, sensible configuration is secretly unreachable.",
        ],
      },
      mid: "⇔",
      analogy:
        "A test oracle with both directions: the checker rejects exactly the bad runs and accepts all the good ones. A property that is trivially true because nothing is reachable is useless.",
      notes:
        "Without the completeness direction, a model in which the ladder cannot move at all would also satisfy 'every reachable configuration is safe'. reach_iff rules that out: the reachable set is exactly Safe ∧ Shape.",
    },
    {
      layout: "code", codeW: 6.4, codeTitle: "Reach.lean: decidable, so `decide` can check examples",
      title: "Because the reachable set has a decidable description, Lean can check examples by computing",
      ref: "Reach.lean L102-112",
      code: [
        "instance (c : Cfg) : Decidable (Reach c) :=",
        "  decidable_of_iff (Safe c ∧ Shape c)",
        "    (reach_iff c).symm",
        "",
        "-- reachable: two pins, loaded, extended",
        "example : Reach ⟨.extended, 2, true⟩  := by decide",
        "-- not reachable: only one pin",
        "example : ¬ Reach ⟨.extended, 1, true⟩ := by decide",
        "-- not reachable: A-frame loaded, no lock",
        "example : ¬ Reach ⟨.aFrame, 0, true⟩   := by decide",
      ],
      readTitle: "READ IT AS",
      points: [
        "`Reach` quantifies over all runs, which cannot be enumerated. `reach_iff` replaces it by two boolean checks, so Lean can **compute** the answer.",
        "The three examples are the unit tests of the safety rules: one allowed, two forbidden.",
        "If a later edit weakens a guard, these lines stop compiling.",
      ],
      psize: 14,
      analogy:
        "Replacing an expensive reachability search by a closed-form predicate, then adding regression tests for the corner cases.",
      notes:
        "`decide` runs the decision procedure inside the kernel. This is not a sampled test; it is a proof, because the equivalence reach_iff is proved. The same pattern, a decidable characterisation plus examples, appears again in Modes.lean.",
    },
    theoremCards(
      "Depth: Reach, reach_iff, decidable (full statements)",
      [
        {
          tag: "REACH",
          h: "inductive Reach",
          b: "`Reach.init` · `Reach.step : Reach c → Move c a c' → Reach c'` — finite runs from `Cfg.init`.",
        },
        {
          tag: "SAFETY",
          h: "Reach.safe",
          b: "`theorem Reach.safe (h : Reach c) : Safe c` — induction; step calls `Move.safe_preserved`.",
        },
        {
          tag: "EXACT",
          h: "reach_iff",
          b: "`theorem reach_iff (c : Cfg) : Reach c ↔ Safe c ∧ Shape c` with `Shape` (pin bound + stowed discipline).",
          color: C.orange,
        },
        {
          tag: "DECIDE",
          h: "Decidable Reach",
          b:
            "`instance : Decidable (Reach c) := decidable_of_iff (Safe c ∧ Shape c) (reach_iff c).symm` — " +
            "kernel reduces to boolean checks.",
        },
      ],
      "Reach.lean L21-106",
      "Soundness + completeness closes the vacuity hole — model checking with a certificate.",
      "reach_iff is the heavy proof; safe is the consumer for auditors.",
    ),
    proofSketch({
      title: "Depth: reach_iff — soundness and completeness",
      ref: "Reach.lean L79-100",
      steps: [
        "Forward (Reach → Safe ∧ Shape): induction on run; invariants from Operation + local Shape proof on Move.",
        "Backward: case-split `mode`. Stowed: Shape forces `init`. A-frame / extended: reach Pins from init via `toAFrame` / `extend`, then `reach_pins`.",
        "Load step uses `Move.load` with Safe hypotheses to discharge pin guards.",
        "Completeness is what rejects trivial models where the ladder cannot move at all.",
      ],
      analogy:
        "Bisimulation with a concrete invariant: reachable states are exactly Safe ∧ Shape, not a subset mysteriously missing configs.",
      notes:
        "Skipping backward direction — 'every safe config is reachable' — is how vacuous safety slips through review.",
    }),
    counterexample({
      title: "Depth: decidable negative examples (regression tests)",
      ref: "Reach.lean L110-112",
      cards: [
        {
          tag: "OK",
          h: "extended / 2 pins / loaded",
          b: "`example : Reach ⟨.extended, 2, true⟩ := by decide` — allowed configuration.",
        },
        {
          tag: "NO",
          h: "extended / 1 pin / loaded",
          b: "`example : ¬ Reach ⟨.extended, 1, true⟩ := by decide` — violates extended-loaded Safe rule.",
        },
        {
          tag: "NO",
          h: "aFrame / 0 pins / loaded",
          b: "`example : ¬ Reach ⟨.aFrame, 0, true⟩ := by decide` — violates aFrame-loaded lock rule.",
        },
      ],
      analogy:
        "Golden tests on a reachability API: permitted triples green, forbidden triples must fail `decide`.",
      notes:
        "If someone weakens `load` guards, first broken example is usually extended/1/loaded.",
    }),
    proofSketch({
      title: "Depth: Reach.safe induction (one screen)",
      ref: "Reach.lean L28-32",
      code: [
        "theorem Reach.safe (h : Reach c) : Safe c := by",
        "  induction h with",
        "  | init => exact Cfg.init_safe",
        "  | step _ hm ih =>",
        "      exact hm.safe_preserved ih",
      ],
      steps: [
        "Base: stowed, unpinned, unloaded — both Safe implications impossible on loaded=true.",
        "Step: `hm` is a proved `Move`; `ih` is Safe on predecessor; `safe_preserved` is the modular lemma.",
        "No enumeration of paths — exactly the induction principle for inductive Reach.",
      ],
      analogy:
        "Loop invariant proof: init establishes, step preserves, therefore all reachable states satisfy Safe.",
      notes:
        "Pair with Operation depth: if safe_preserved breaks, this theorem fails in the step case only.",
    }),
    leanTour({
      file: "Reach.lean",
      check: "reach_iff",
      edit: "-- weaken load guard in Operation; recheck ¬ Reach ⟨extended,1,true⟩",
      breakMsg: "decide proves Reach (false positive) or example fails",
      ref: "Reach.lean L110-112; Operation.lean L37",
    }),
    exercises({
      paper: [
        "Explain why `Reach.safe` alone without `reach_iff` allows a model where no state is reachable.",
        "List three configurations with mode/pins/loaded that are Safe but fail Shape, or vice versa.",
      ],
      lean: [
        "Run / `#eval` the three `example` lines if your editor supports `decide`.",
        "Read `reach_pins` — how many `engagePin` steps from 0 to 2?",
      ],
      ref: "Reach.lean L68-75, L110-112",
    }),
  ],
  openEdge: "Closes reachable ⊂ Safe for this LTS; linking configurations to IES `State` individuals is OperationRealisation in Part G.",
};

module.exports = { modules: [operation, reach] };
