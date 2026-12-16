// Part C: Operation (Operation, Reach) -- 8 slides.
const { C, F, T } = require("../lib");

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
  ],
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
  ],
};

module.exports = { modules: [operation, reach] };
