// Part F: Deeper requirements (Galois, Hidden, Capability, TappedExpand, Modes) -- 22 slides.
const { C, F, T } = require("../lib");

const lbl = (s, str, x, y, w, h, o = {}) =>
  T(s, str, { x, y, w, h, size: o.size || 11.5, color: o.color || C.muted, bold: !!o.bold, italic: !!o.italic, align: o.align || "center", valign: o.valign || "top", margin: 0, space: 0 });

// ------------------------------------------------------------------- Galois
const galois = {
  id: "Galois", file: "Galois.lean", lines: 234, part: "F",
  question: "Given a requirement on the whole, what is the weakest thing we may demand of one part?",
  slides: [
    {
      layout: "compare",
      title: "Galois: a Galois connection is the best possible approximate inverse, like integer division",
      ref: "Galois.lean L1-31",
      left: {
        h: "A familiar example: division",
        color: C.blue,
        pts: [
          "For whole numbers, `a · n ≤ b` holds exactly when `a ≤ ⌊b / n⌋`.",
          "Multiplication by `n` and floor division are **adjoint**: each is the best approximation to undoing the other.",
          "The floor is the *largest* `a` that still fits: a **weakest/greatest** solution.",
        ],
      },
      right: {
        h: "In this model: the residual",
        color: C.orange,
        pts: [
          "Fix the whole assembly, the requirement `R`, and the other parts. Vary one part's spec `S`.",
          "`whole meets R` holds exactly when `S ≤ residual`.",
          "The residual is the **weakest contract** for that part that still lets the whole meet `R`.",
        ],
      },
      mid: "≅",
      analogy:
        "A latency budget: if the end-to-end limit is 100 ms and the other stages use 70 ms, the last stage may take at most 30 ms. That 30 ms is the residual.",
      notes:
        "Define a Galois connection as a pair of order-preserving maps f, g with f(a) ≤ b iff a ≤ g(b). The two examples in this slide are instances. Galois.lean has two connections: a polarity that always exists (slides 2-3) and the residual that exists only when the component is used once (slides 4-5). Setting expectations: this module is where the model is most honest about what does not exist.",
    },
    {
      layout: "code", codeW: 6.9, codeTitle: "Galois.lean: the satisfaction polarity (abbreviated)",
      title: "A polarity always exists: requirements met by a set of designs, and designs meeting a set of requirements",
      ref: "Galois.lean L35-55",
      code: [
        "def reqsOf (D : Set Assign) : Set (Spec i) :=",
        "  {R | ∀ d ∈ D, Satisfies d t R}",
        "",
        "def designsOf (Rs : Set (Spec i)) : Set Assign :=",
        "  {d | ∀ R ∈ Rs, Satisfies d t R}",
        "",
        "theorem polarity :",
        "  Rs ⊆ reqsOf t D  ↔  D ⊆ designsOf t Rs",
        "",
        "theorem polarity_gc :",
        "  GaloisConnection (reqsOf t) (designsOf t)",
        "  -- antitone: more designs, fewer",
        "  --           requirements met by all",
      ],
      readTitle: "READ IT AS",
      points: [
        "Satisfaction is just a yes/no relation between designs and requirements, for a fixed assembly.",
        "**Any** relation yields two maps, one each way, linked by `polarity`.",
        "The maps are order-reversing: adding designs can only shrink the common requirements.",
      ],
      psize: 14,
      analogy:
        "A browser-compatibility matrix: features supported by *all* browsers in a set, versus browsers supporting *all* features in a set. Growing one side shrinks the other.",
      notes:
        "This is formal concept analysis in disguise. The relation is Satisfies d t R. The theorem is general nonsense: it holds for any relation, so there is no choice and no risk. Its value is the vocabulary: a 'closed set' of designs is one that is exactly the set meeting some set of requirements.",
    },
    {
      layout: "split", pw: 5.2,
      title: "The strongest requirement a design meets is its own behaviour: nothing tighter, nothing is missing",
      ref: "Galois.lean L57-76",
      points: [
        "`mem_reqsOf_singleton`: `R` is met by design `d` **iff** `eval t d ≤ R`.",
        "So the requirements `d` meets are exactly the up-set of its behaviour. The tightest is `eval t d` itself.",
        "`mem_designsOf_reqsOf_singleton`: the closure of `d` is every design whose behaviour is inside `d`'s.",
        "`designsOf_leafwise_down`: improving a part leafwise never loses a requirement.",
      ],
      visual: (s, vb, D) => {
        D.oval(s, vb.x, vb.y, vb.w, 3.8, C.blueBg, C.blue, 2);
        lbl(s, "weaker requirements (bigger sets)", vb.x + 0.5, vb.y + 0.12, vb.w - 1, 0.3, { bold: true, color: C.blue });
        D.oval(s, vb.x + 0.8, vb.y + 0.7, vb.w - 1.6, 2.7, C.card, C.blue, 1.5);
        D.oval(s, vb.x + 1.6, vb.y + 1.3, vb.w - 3.2, 1.5, C.orangeBg, C.orange, 2);
        T(s, "`eval t d`", { x: vb.x + 1.7, y: vb.y + 1.6, w: vb.w - 3.4, h: 0.9, size: 14, bold: true, color: C.orange, align: "center", valign: "middle", margin: 0, space: 0 });
        lbl(s, "every R containing eval t d is met by d", vb.x, vb.y + 3.9, vb.w, 0.3, { italic: true });
      },
      analogy:
        "The most specific type: the tightest interface a class implements is the class's own public surface. Any wider interface it also conforms to.",
      notes:
        "The statement is the formal version of 'a design's behaviour is its strongest specification'. It supports the Design-to-Spec arrow in a precise way. Closure of a design is the equivalence class of behaviourally comparable designs. This is the part that is always available; the harder question is going the other way: given R, find the best part.",
    },
    {
      layout: "code", codeW: 6.9, codeTitle: "Galois.lean: the residual and its adjunction",
      title: "Residuation: the weakest contract for one part is the union of every spec that still works",
      ref: "Galois.lean L176-196",
      code: [
        "def residual d c t R : Spec c.ports :=",
        "  ⋃ S with  t.eval (d[c := S]) ≤ R,  S",
        "",
        "theorem residual_gc (h : t.occ c = 1) :",
        "  GaloisConnection",
        "    (fun S => t.eval (d[c := S]))",
        "    (fun R => residual d c t R)",
        "",
        "theorem satisfies_update_iff_le_residual :",
        "  Satisfies (d[c := S]) t R  ↔",
        "    S ≤ residual d c t R",
      ],
      readTitle: "READ IT AS",
      points: [
        "`d[c := S]` means \"the design with only component `c` replaced by spec `S`\".",
        "`residual` is the union of all specs `S` that keep the whole inside `R`: the **largest** acceptable contract.",
        "`residual_gc`: a contract is sound **exactly when** it lies below the residual. No guesswork.",
        "Needs `occ c = 1`: the component is used exactly once.",
      ],
      psize: 13.5,
      analogy:
        "Dijkstra's weakest precondition: the most general input condition that still guarantees the postcondition. Any stronger precondition is also fine.",
      notes:
        "This answers 'what may I require of this part?' exactly. Any allocated contract below the residual is sound; any above it is not. The residual is built as a big union, and the Galois connection needs the map S ↦ eval to preserve unions, which is the linearity result on the next slide.",
    },
    {
      layout: "cards", cols: 3,
      title: "Residuals need a part that is used once, and the model says plainly where it does not claim one",
      ref: "Galois.lean L84-92, L141-164, L206-230",
      cards: [
        { tag: "WHEN IT EXISTS", h: "`occ c = 1`: used exactly once", b: "`eval_update_iUnion`: if `c` appears once, the whole's behaviour preserves unions of `c`'s spec. `par`, `connect`, `swap`, `rot` each distribute over unions.", color: C.green },
        { tag: "WHEN IT DOES NOT", h: "Used twice: no adjoint", b: "A product of unions is not a union of products. The two rails of a half are the same component twice, so we **do not claim** a residual for them.", color: C.red },
        { tag: "APPLIED", h: "Slide contract is sound", b: "`halves_occ_innerHalf`: the inner half occurs once. `contract_le_residual` shows the allocated contract lies below its residual, as does the real inner half.", color: C.blue },
      ],
      analogy:
        "Linear types: a value used exactly once can be reasoned about locally. Use it twice and a simple local rule no longer applies.",
      notes:
        "`occ` counts the uses of a component in an assembly. When `occ` is 1, the evaluation map is a left adjoint in that component. When it is 2, S × S is not monotone-union-preserving: (A ∪ B) × (A ∪ B) contains A × B which is not in A × A ∪ B × B. This is a real limit of the approach, and the README records it as an honest 'not done'. For the ladder it means residual reasoning is available for the halves but not for the shared rail definition.",
    },
  ],
};

// ------------------------------------------------------------------- Hidden
const hidden = {
  id: "Hidden", file: "Hidden.lean", lines: 189, part: "F",
  question: "How can a requirement talk about a value that the wiring hides, such as the shared overlap?",
  slides: [
    {
      layout: "split", pw: 5.1,
      title: "Hidden: once two ports are mated, their shared value vanishes, so we add a tap to see it",
      ref: "Hidden.lean L1-22",
      points: [
        "**Problem:** `connect` hides the value shared by the mated pair (it is existentially quantified). A requirement on a *closed* assembly cannot mention it.",
        "Until now we stated requirements on the **open** assembly, before mating. That is a convention, not a theorem.",
        "`Asm.evalT` gives the same behaviours, each with a **trace**: the list of hidden values, one per `connect`.",
        "Then a requirement may say \"every hidden value is ...\".",
      ],
      visual: (s, vb, D) => {
        D.box(s, vb.x, vb.y + 0.6, vb.w, 2.4, "closed assembly", null, { fill: C.card, line: C.slate, size: 12, valign: "top", round: true });
        D.box(s, vb.x + 0.3, vb.y + 1.2, 1.5, 1.0, "inner half", null, { fill: C.blueBg, line: C.blue, size: 12, round: true });
        D.box(s, vb.x + vb.w - 1.8, vb.y + 1.2, 1.5, 1.0, "outer half", null, { fill: C.tealBg, line: C.teal, size: 12, round: true });
        D.arrow(s, vb.x + 1.8, vb.y + 1.7, vb.x + vb.w - 1.8, vb.y + 1.7, { color: C.orange, width: 3, noHead: true });
        D.pill(s, vb.x + vb.w / 2 - 0.6, vb.y + 2.35, 1.2, 0.36, "tap: 1800", C.orange, C.white, 11.5);
        lbl(s, "hidden joint value, now visible to the requirement", vb.x, vb.y + 3.2, vb.w, 0.3, { italic: true });
      },
      analogy:
        "Encapsulation with a debug probe: private state stays private, but a monitor tap can read a value on the wire without changing behaviour.",
      notes:
        "The stowed length (a hidden overlap) is exactly the sort of thing a requirement wants to mention. The earlier convention worked by always stating on the open assembly, but that does not let you say anything about the closed one. Hidden.lean makes the hidden values first-class.",
    },
    {
      layout: "code", codeW: 7.0, codeTitle: "Hidden.lean: tapped relations (abbreviated)",
      title: "The tap records one hidden value per `connect`, and provably changes nothing observable",
      ref: "Hidden.lean L26-78",
      code: [
        "abbrev TSpec i := Set (Vals i × List HVal)",
        "",
        "def TSpec.connect S : TSpec r :=",
        "  {p | ∃ x y w, Agree a b x y ∧",
        "       ((x, y, p.1), w) ∈ S ∧",
        "       p.2 = ⟨a, x⟩ :: w}   -- record x",
        "",
        "def Asm.evalT A : Asm i → TSpec i",
        "  | .leaf c  => {p | p.1 ∈ A c ∧ p.2 = []}",
        "  | .par s t => TSpec.par ..",
        "  | .connect _ s => TSpec.connect ..",
        "",
        "theorem eval_iff_evalT :",
        "  v ∈ t.eval A ↔ ∃ w, (v, w) ∈ t.evalT A",
      ],
      readTitle: "READ IT AS",
      points: [
        "Same recursion as `eval`, but each behaviour carries a **list of the values `connect` hid**.",
        "Leaves start with an empty trace; `par` concatenates; `connect` prepends the shared value.",
        "`eval_iff_evalT` (**adequacy**): a tuple is a behaviour of the plain semantics exactly when some trace goes with it.",
      ],
      psize: 14,
      analogy:
        "Adding structured logging to a function: the return value is unchanged, but every call now emits a trace of intermediate values.",
      notes:
        "Adequacy is the check that the instrumented semantics is a conservative extension. Without it the tap could silently change the set of behaviours. The proof is a structural induction with one case per generator.",
    },
    {
      layout: "code", codeW: 6.8, codeTitle: "Hidden.lean: propagating a per-port invariant",
      title: "If every used part respects a per-port rule, every behaviour and every hidden value does too",
      ref: "Hidden.lean L82-160",
      code: [
        "def AllPorts P : (i : Iface) → Vals i → Prop",
        "  | [],     _ => True",
        "  | a :: r, v => P a v.1 ∧ AllPorts P r v.2",
        "",
        "theorem Asm.evalT_inv A P t",
        "  (h : ∀ c, t.usesB c → ∀ v ∈ A c,",
        "         AllPorts P c.ports v) :",
        "  ∀ p ∈ t.evalT A,",
        "    AllPorts P i p.1  ∧",
        "    ∀ k ∈ p.2, P k.1 k.2",
      ],
      readTitle: "READ IT AS",
      points: [
        "`P a x`: a rule for a port of colour `a` carrying value `x`. `AllPorts` demands it of every port in a tuple.",
        "If every **component actually used** keeps `P` on all its ports, the whole assembly's open ports **and** every hidden value keep it.",
        "Wiring never invents a value: a value on a hidden wire came out of some port of some leaf.",
      ],
      psize: 13.5,
      analogy:
        "Range analysis: if every input to a circuit is within its limit and no stage generates new values, every internal signal is within the limit.",
      notes:
        "`usesB` limits the hypotheses to the leaves that occur in the assembly; unused components need no contract. The theorem is by structural induction. The `connect` case uses that the mated ports agree, so the hidden value equals the value on one of the leaf ports.",
    },
    {
      layout: "cards", cols: 3,
      title: "`HiddenOK` states a requirement on hidden values, and per-port contracts on the leaves discharge it",
      ref: "Hidden.lean L162-187",
      cards: [
        { tag: "DEFINITION", h: "`HiddenOK A t P`", b: "Every hidden value in every behaviour of `t` satisfies `P`: a requirement about joints, not only about the interface.", color: C.crimson },
        { tag: "PROOF RULE", h: "`HiddenOK.of_leaves`", b: "Check the used leaves' per-port contracts and the hidden requirement follows. **Compositional**, like `Satisfies.of_leaves`, with no open-interface convention.", color: C.green },
        { tag: "HOUSEKEEPING", h: "Monotone and portwise", b: "`HiddenOK.mono`: weaker `P`, weaker claim. `AllPorts_and`: a conjunction of per-port rules is checked port by port.", color: C.blue },
      ],
      analogy:
        "Assertions on internal nets in a hardware design: you do not simulate the whole board; you check each chip's datasheet limits, and the board-level assertion follows.",
      notes:
        "This closes the loop with Modes.lean, where the requirements for each mode are `HiddenOK` statements on the closed assembly. It also sets up the capability dual in the next module, where we ask whether some hidden value reads a given number.",
    },
  ],
};

// ------------------------------------------------------------------- Capability
const capability = {
  id: "Capability", file: "Capability.lean", lines: 143, part: "F",
  question: "How do we require that the ladder can do something, rather than that it never does something wrong?",
  slides: [
    {
      layout: "compare",
      title: "A constraint says every behaviour is fine; a capability says some behaviour exists",
      ref: "Capability.lean L1-23",
      left: {
        h: "Constraint: ∀ (safety)",
        color: C.blue,
        pts: [
          "`Satisfies`: every behaviour of the design lies in `R`. \"The overlap is **never** below 500 mm.\"",
          "A smaller behaviour set is safer. More behaviours can only break it.",
          "Breaks by **one** counterexample.",
        ],
      },
      right: {
        h: "Capability: ∃ (liveness)",
        color: C.orange,
        pts: [
          "`Capable`: some behaviour lies in `C`. \"The ladder **can** be set to an A-frame angle of 28° to 34°.\"",
          "A larger behaviour set is more capable. Removing behaviours can only break it.",
          "Is witnessed by **one** example.",
        ],
      },
      mid: "vs",
      analogy:
        "Safety versus liveness in a protocol: \"nothing bad ever happens\" versus \"something good can happen\". An empty design satisfies every safety property and none of the capabilities.",
      notes:
        "A design that does nothing satisfies every constraint vacuously (that is why Realisable exists). A capability is the opposite guard: it demands that something actually be possible. The two need different compositional logic, which is the next slide.",
    },
    {
      layout: "mapping", head: ["", "Constraint (`eval ≤ R`)", "Capability (`eval ∩ C ≠ ∅`)"],
      colW: [2.6, 4.8, 4.73], size: 14,
      title: "The logic flips: monotonicity reverses, and leaf contracts become lower bounds instead of upper bounds",
      ref: "Capability.lean L7-15",
      rows: [
        ["**In the design**", "Antitone: a **smaller** behaviour is safer", "Monotone: a **larger** behaviour is more capable"],
        ["**Leaf contract**", "*Upper* bound: `design c ≤ spec c`", "*Lower* bound: `spec c ≤ design c`"],
        ["**Composing rule**", "`Satisfies.of_leaves`", "`Capable.of_leaves`"],
        ["**Non-vacuity**", "needs `Realisable`", "`Realisable` **is** capable of everything"],
      ],
      analogy:
        "A maximum-latency SLA is met by fewer behaviours; a minimum-throughput guarantee is met by more. You specify a ceiling for one and a floor for the other.",
      notes:
        "This is the key conceptual point of the module. A supplier's datasheet for a constraint gives a ceiling (never more than X). A supplier's datasheet for a capability gives a floor (can at least do Y). The same assembly has both, and the logic of composition is dual.",
    },
    {
      layout: "code", codeW: 6.9, codeTitle: "Capability.lean: the dual rule and the bridge between them",
      title: "`Capable.of_leaves` is the mirror image of satisfaction, and complement turns one into the other",
      ref: "Capability.lean L29-67",
      code: [
        "def Capable A t C := ∃ v, v ∈ t.eval A ∧ v ∈ C",
        "",
        "theorem Capable.of_leaves",
        "    (hparts : ∀ c, spec c ≤ design c)",
        "    (hwhole : Capable spec t C) :",
        "  Capable design t C",
        "",
        "theorem capable_iff_not_satisfies_compl :",
        "  Capable A t C  ↔  ¬ Satisfies A t Cᶜ",
        "",
        "-- hidden version",
        "theorem canHide_iff_not_hiddenOK :",
        "  t.CanHide A Q  ↔",
        "    ¬ t.HiddenOK A (fun a x => ¬ Q a x)",
      ],
      readTitle: "READ IT AS",
      points: [
        "The parts only need to do **at least** what their contracts promise; then any capability of the contracts carries over.",
        "**Duality:** \"can reach C\" is the same as \"does not always avoid C\". It is De Morgan's law: ∃ = ¬∀¬.",
        "So every exactness theorem about constraints gives one about capabilities **for free**.",
      ],
      psize: 13.5,
      analogy:
        "Model-checking: `EF p` (can reach p) is `¬ AG ¬p` (not always avoiding p). Check one, derive the other.",
      notes:
        "The duality is used heavily in Modes.lean: `extension_canHide_iff` is derived from `extension_hidden_iff` by negating the predicate and applying this theorem. No new arithmetic is needed.",
    },
    {
      layout: "cards", cols: 3,
      title: "Capabilities also transfer across hierarchy, hide behind the wiring, and stay within the constraints",
      ref: "Capability.lean L33-142",
      cards: [
        { tag: "TRANSFER", h: "`Capable.expand_iff`", b: "A fine assembly is capable of `C` **iff** its coarse view is. Both directions, one `rw` using `eval_expand` from Hierarchy.", color: C.teal },
        { tag: "TAPPED", h: "`CanHide`: capability on hidden joints", b: "\"Some behaviour hides a joint reading `Q`\", e.g. \"some pin hole gives overlap ≤ 1000\". Has its own `of_leaves` and monotonicity.", color: C.crimson },
        { tag: "COMBINED", h: "`Capable.inter_of_satisfies`", b: "A design that meets constraint `R` and is capable of `C` is capable of `C` **within** `R`: capability is not bought by breaking a constraint.", color: C.green },
      ],
      analogy:
        "Feature tests that must pass under the same safety envelope as normal operation: the feature is not allowed to work only by bypassing the interlock.",
      notes:
        "These are the supporting lemmas. `CanHide` is the existential counterpart of `HiddenOK` and the one used in Modes: 'the ladder can be extended until an overlap of at most 1000 mm' and 'it can be locked at an angle between 28 and 34 degrees'. These capabilities are properties of the whole that no collection of upper-bound contracts would prove.",
    },
  ],
};

// ------------------------------------------------------------------- TappedExpand
const tapped = {
  id: "TappedExpand", file: "TappedExpand.lean", lines: 195, part: "F",
  question: "When a part is refined into a sub-assembly, what happens to the hidden values?",
  slides: [
    {
      layout: "split", pw: 5.1,
      title: "TappedExpand: refining a part adds new hidden values inside it, and the tap must account for them",
      ref: "TappedExpand.lean L1-24",
      points: [
        "**Question:** `eval_expand` says refining a part preserves behaviour. Does the tap behave likewise?",
        "Now there is real content. Expanding `innerHalf` into rails and a rung introduces **new `connect` nodes**, so new hidden values appear.",
        "The fine trace = the **coarse trace** plus the **traces inside each used decomposition**.",
      ],
      visual: (s, vb, D) => {
        D.box(s, vb.x, vb.y, vb.w, 1.3, "coarse trace", ["[ joint₁ = overlap 1800 ]"], { fill: C.tealBg, line: C.teal, size: 13, round: true });
        D.arrow(s, vb.x + vb.w / 2, vb.y + 1.4, vb.x + vb.w / 2, vb.y + 2.2, { color: C.teal, width: 3, label: "expand", labelW: 1.0 });
        D.box(s, vb.x, vb.y + 2.3, vb.w, 1.6, "fine trace", ["[ joint₁ = overlap 1800,", "rung end₁, rung end₂, ... ]"], { fill: C.card, line: C.slate, size: 13, round: true });
        lbl(s, "the original entries are still present", vb.x, vb.y + 4.0, vb.w, 0.3, { italic: true });
      },
      analogy:
        "Distributed tracing: the top-level request has its spans; when a service call is replaced by several internal calls, the new trace has the original spans plus each callee's own spans.",
      notes:
        "Hidden values are only introduced by `connect`. Expansion replaces leaves (which have empty traces) by assemblies (which have connects). The module is about making the relationship precise so that exactness results proved at the coarse level, where the arithmetic is simplest, carry to the fine level.",
    },
    {
      layout: "code", codeW: 6.9, codeTitle: "TappedExpand.lean: composition law for traces",
      title: "Tapped evaluation obeys the same composition law, once leaves are allowed to carry their own traces",
      ref: "TappedExpand.lean L26-66",
      code: [
        "-- each leaf comes with its own trace",
        "abbrev TAssign := (c : Comp) → TSpec c.ports",
        "",
        "def Asm.evalTL (L : TAssign) : Asm i → TSpec i",
        "  | .leaf c  => L c",
        "  | .par s t => TSpec.par ..   -- etc.",
        "",
        "theorem Asm.evalTL_expand σ L t :",
        "  (t.expand σ).evalTL L",
        "    = t.evalTL (fun c => (σ c).evalTL L)",
        "",
        "-- ordinary evalT is the case with",
        "-- empty leaf traces (evalT_eq_evalTL)",
      ],
      readTitle: "READ IT AS",
      points: [
        "To state the law we need leaves that already **carry traces**: a `TAssign`.",
        "`evalTL_expand` is `eval_expand` again, now for traces: evaluate each leaf's decomposition (with its own trace), then plug in.",
        "The ordinary tapped semantics is the special case where primitives hide nothing.",
      ],
      psize: 14,
      analogy:
        "Generalising a function's signature so the caller can pass context: one more parameter, and the old function is the special case with an empty value.",
      notes:
        "This is one of those 'make the statement strong enough to prove by induction' moves. The law for plain evalT would not be provable by direct induction, because after substitution the leaves have non-empty traces. Generalising the leaves to carry traces fixes it.",
    },
    {
      layout: "code", codeW: 6.9, codeTitle: "TappedExpand.lean: lift and decompose",
      title: "Lift and decompose: every coarse trace lifts to a fine one, and every fine value is accounted for",
      ref: "TappedExpand.lean L68-163",
      code: [
        "-- Sim S T: every behaviour in S appears in T",
        "-- with a trace that contains the original",
        "",
        "theorem evalT_lift :",
        "  (t.evalT (coarsen σ A)).Sim",
        "     ((t.expand σ).evalT A)",
        "",
        "theorem evalT_decompose :",
        "  ∀ p ∈ (t.expand σ).evalT A, ∃ w0,",
        "    (p.1, w0) ∈ t.evalT (coarsen σ A) ∧",
        "    ∀ h ∈ p.2,  h ∈ w0  ∨",
        "      (∃ c used, ∃ q ∈ (σ c).evalT A,",
        "                    h ∈ q.2)",
      ],
      readTitle: "READ IT AS",
      points: [
        "**Lift:** each coarse behaviour with its trace is present in the fine assembly, with a trace that contains it.",
        "**Decompose:** each hidden value in a fine behaviour is a coarse hidden value **or** one hidden inside a used decomposition.",
        "Together: fine hidden values = coarse ones plus the inner ones. Nothing extra, nothing lost.",
      ],
      psize: 13.5,
      analogy:
        "A span in a trace either belongs to the parent request or to a child service's internal work. There is no third kind.",
      notes:
        "`Sim` is a one-sided simulation relation. Lift is a simulation from coarse to fine; decompose is the converse, an account of where each fine entry came from. They are inductions over the assembly, with `par` concatenating traces and `connect` prepending one entry.",
    },
    {
      layout: "cards", cols: 3,
      title: "Consequences: hidden constraints and capabilities transfer, but one converse needs care",
      ref: "TappedExpand.lean L163-193",
      cards: [
        { tag: "FINE ⇒ COARSE", h: "`HiddenOK.of_expand`", b: "If a joint constraint holds at the fine level, it holds for the coarse assembly. By **lift**, a coarse trace sits inside a fine one.", color: C.teal },
        { tag: "COARSE ⇒ FINE", h: "`HiddenOK.expand_of`", b: "Fine holds if the coarse level holds **and** every used decomposition meets the constraint on its own. By **decompose**.", color: C.blue },
        { tag: "CAPABILITY", h: "`CanHide.expand_of_coarse`", b: "A coarse capability gives a fine one: the witness lifts. The existential direction needs no extra hypotheses.", color: C.crimson },
      ],
      analogy:
        "Delegation: a guarantee holds for the big service if the top-level handler is fine and every subroutine it calls is fine on its own. The reverse can fail: a subroutine may misbehave on inputs the handler never sends.",
      notes:
        "`expand_of` has no converse because 'each decomposition meets the constraint on its own' is stronger than needed: the decomposition (for example a rail) may have behaviours that never occur in any behaviour of the whole assembly (dead behaviours), and a constraint that fails there does not fail the whole. This is the only direction of the pair that is not an iff, and the README records it as a known limit.",
    },
  ],
};

// ------------------------------------------------------------------- Modes
const modes = {
  id: "Modes", file: "Modes.lean", lines: 431, part: "F",
  question: "For each operating mode, what must be true of the hidden joints, what must be possible, and is it exact?",
  slides: [
    {
      layout: "mapping", head: ["Mode", "Closed assembly", "Configurations", "Constraint on hidden joints", "Capability"],
      colW: [1.5, 2.1, 2.4, 3.6, 2.53], size: 13,
      title: "Each mode: its assembly, configurations, a joint constraint, and a capability",
      ref: "Modes.lean L1-24, L352-375",
      rows: [
        ["**extended**", "`extensionClosed`", "any pin hole, hinge folded", "every slide overlap ≥ `minOverlap`", "can extend to an overlap ≤ `reachOverlap` (1000)"],
        ["**A-frame**", "`aframeClosed`", "nested, any lock detent", "every hinge angle in [`minAngle`, `maxAngle`]", "can lock at an angle in [28°, 34°]"],
        ["**stowed**", "`stowedClosed`", "nested and folded", "slide overlap ≤ `maxStowed` **and** hinge ≤ `maxFold`", "none (the stowed ladder just exists)"],
      ],
      note: "The stowed requirement could not be stated before the folded hinge position and mode-dependent configurations existed.",
      analogy:
        "Per-profile acceptance criteria in a build matrix: each profile has the checks that matter for it, instead of one global check list.",
      notes:
        "This table is the specification of the module. The extended and A-frame rows also keep the open-interface requirements from Slide and Hinge. The stowed row has no capability. The `Mode.Holds` predicate packages exactly these rows (slide 4).",
    },
    {
      layout: "code", codeW: 7.0, codeTitle: "Modes.lean: the requirement is exactly the arithmetic",
      title: "Exactness: a requirement on the hidden overlaps holds if and only if it holds at every pin hole",
      ref: "Modes.lean L163-200",
      code: [
        "-- the tap sees every pin hole's overlap",
        "theorem extension_tapped_witness (hk : k < holes) :",
        "  ∃ p ∈ extensionClosed.evalT (behaviour D .extended),",
        "    ⟨.slideIn, overlapAt k⟩ ∈ p.2",
        "",
        "theorem extension_hidden_iff :",
        "  extensionClosed.HiddenOK",
        "      (behaviour D .extended) (slideP f)",
        "    ↔  ∀ k < holes, f (overlapAt k)",
      ],
      readTitle: "READ IT AS",
      points: [
        "**Witness:** for each pin hole there really is a behaviour whose hidden overlap is that hole's value.",
        "**Iff:** so the model's requirement is not just *sufficient* (checked with `of_leaves`) but **necessary**: if the arithmetic fails at one hole, the model detects it.",
        "Same pattern for A-frame angles and the stowed length and fold angle, at both coarse and fine levels.",
      ],
      psize: 14,
      analogy:
        "A test that is both sound and complete: it passes exactly when the property holds, not merely when it is easy to reason about.",
      notes:
        "The 'if' direction is HiddenOK.of_leaves; the 'only if' direction needs the witness. Without exactness a verified design could be safe for the wrong reason, or a failing design could pass because the check is too weak. Exactness is what justifies the negative tests on slide 5.",
    },
    {
      layout: "split", pw: 5.3,
      title: "Capabilities come for free: negate the predicate, apply the exact constraint theorem, flip the result",
      ref: "Modes.lean L319-348",
      points: [
        "`extension_canHide_iff`: the ladder can be set so that some slide joint reads `f` **iff** some pin hole's overlap satisfies `f`.",
        "The proof: rewrite with the duality `canHide_iff_not_hiddenOK`, use `extension_hidden_iff_fine`, `push_neg`. **No new arithmetic.**",
        "A-frame is the same: lockable at some detent whose angle satisfies `f`.",
        "Instantiated: `f := (· ≤ reachOverlap)` and `f := Ok workLo workHi`.",
      ],
      visual: (s, vb, D) => {
        D.box(s, vb.x, vb.y, vb.w, 0.9, "exact constraint theorem", ["`HiddenOK ... ↔ ∀ k, f (overlapAt k)`"], { fill: C.blueBg, line: C.blue, size: 12.5, round: true });
        D.arrow(s, vb.x + vb.w / 2, vb.y + 1.0, vb.x + vb.w / 2, vb.y + 1.7, { color: C.muted, width: 2.5, label: "negate: ¬(∀ ¬) = ∃", labelW: 2.4 });
        D.box(s, vb.x, vb.y + 1.8, vb.w, 0.9, "exact capability theorem", ["`CanHide ... ↔ ∃ k, f (overlapAt k)`"], { fill: C.orangeBg, line: C.orange, size: 12.5, round: true });
        lbl(s, "one proof of the arithmetic serves both", vb.x, vb.y + 2.9, vb.w, 0.3, { italic: true });
      },
      analogy:
        "De Morgan reuse: a function `all(p)` gives `any(p)` as `not all(not p)`. Implement one, get the other.",
      notes:
        "This is the payoff of the Capability duality. The constraint theorem was hard (it needed the tapped witness); the capability theorem is a four-line rewrite. The same trick works at the fine and the coarse level since `extension_hidden_iff_fine` is available.",
    },
    {
      layout: "code", codeW: 7.0, codeTitle: "Modes.lean: Mode.Holds and the three-mode theorem",
      title: "`Mode.Holds` bundles each mode's claims, and one theorem proves all three from numeric facts",
      ref: "Modes.lean L350-397",
      code: [
        "def Mode.Holds D R : Mode → Prop",
        "  | .stowed =>  Realisable .. ∧",
        "      HiddenOK .. (stowP maxStowed maxFold)",
        "  | .extended => Satisfies .. (Slide.req ..) ∧",
        "      Realisable .. ∧ HiddenOK .. ∧",
        "      CanHide .. (slideQ (· ≤ reachOverlap))",
        "  | .aFrame => Satisfies .. (Hinge.req ..) ∧",
        "      Realisable .. ∧ HiddenOK .. ∧",
        "      CanHide .. (hingeQ (Ok workLo workHi))",
        "",
        "theorem modes_hold D R (hk hj hs hst hf hh hr hw)",
        "    (m : Mode) : Mode.Holds D R m",
        "",
        "theorem modes_hold_D0 (m) : Mode.Holds D0 R0 m",
      ],
      readTitle: "READ IT AS",
      points: [
        "Each mode's requirement is a conjunction: **non-vacuity**, the **constraints** (open and hidden) and, where applicable, a **capability**.",
        "`modes_hold` takes eight small arithmetic hypotheses (counts positive, overlaps ≥ min, stowed ≤ max, ...).",
        "`modes_hold_D0`: for the concrete design `D0` every one is discharged by `decide`/`omega`. **The headline theorem of the model.**",
      ],
      psize: 13.5,
      analogy:
        "A release gate: a single check run per profile that aggregates smoke test, safety assertions and feature tests, and passes only if all do.",
      notes:
        "This theorem is the top of the type-level pyramid. Every requirement a mode has, safety and capability, hidden and open, is covered. The eight hypotheses are all simple numeric statements about the design parameters. This is what 'fully traceable' means for this model: a change to any number either keeps all of these true, or one of them (and therefore the build) fails.",
    },
    {
      layout: "cards", cols: 3,
      title: "Three designs that should fail do fail, so the checks have teeth",
      ref: "Modes.lean L399-431",
      cards: [
        { tag: "NEGATIVE TEST 1", h: "`Dlong`: halves 3000 mm", b: "The stowed length would be 3000 > 2500. `Dlong_not_stowable` is proved, by `decide`, via the exact stowed iff.", color: C.red },
        { tag: "NEGATIVE TEST 2", h: "`Dstiff`: hinge folds only to 24°", b: "The fold angle 24 > 5 means the ladder will not fold flat. `Dstiff_not_stowable` is proved the same way.", color: C.red },
        { tag: "NEGATIVE TEST 3", h: "`Dshort`: pin pitch 100 mm", b: "Every overlap is between 1900 and 2400, so the **constraint passes** (≥ 500). But it cannot extend to ≤ 1000, so the **capability fails**: `Dshort_not_extendable`.", color: C.orange },
      ],
      analogy:
        "Mutation testing: deliberately break the design and confirm the checks catch it. `Dshort` is the best example, because no constraint-only check could have noticed it.",
      notes:
        "`Dshort` is the justification for capabilities. It passes every safety-style requirement (overlap is always large) and yet is useless as an extension ladder: it hardly extends. Only the existential requirement 'can reach an overlap of at most 1000' finds that. These negative tests exist only because the iff theorems make the checks exact in both directions.",
    },
  ],
};

module.exports = { modules: [galois, hidden, capability, tapped, modes] };
