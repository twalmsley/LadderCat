// Part B: Hierarchy (Hierarchy, Joint) -- 7 slides.
const { C, F, T } = require("../lib");
const { rosetta, leanTour, exercises, theoremCards, proofSketch, counterexample } = require("./deepCommon");

// ------------------------------------------------------------------- Hierarchy
const hierarchy = {
  id: "Hierarchy", file: "Hierarchy.lean", lines: 56, part: "B",
  question: "How do we refine a part into a sub-assembly and keep the verification argument intact?",
  slides: [
    {
      layout: "split", pw: 5.0,
      title: "Hierarchy: refine a part by replacing it with a sub-assembly, then prove nothing was lost",
      ref: "Hierarchy.lean L17-20",
      points: [
        "**Question:** a coarse design says \"inner half\"; a fine design says \"two rails and a rung\". How are they related?",
        "`Asm.expand σ` replaces **every leaf** of an assembly by an assembly: operadic composition.",
        "Here `σ` says which sub-assembly stands in for each coarse leaf.",
        "Wiring above the replaced leaf is untouched.",
      ],
      visual: (s, vb, D) => {
        D.box(s, vb.x, vb.y + 0.1, vb.w, 1.2, "coarse assembly", ["`connect (par innerHalf outerHalf)`"], { fill: C.tealBg, line: C.teal, size: 13, round: true });
        D.arrow(s, vb.x + vb.w / 2, vb.y + 1.4, vb.x + vb.w / 2, vb.y + 2.1, { color: C.teal, width: 3, label: "expand σ", labelW: 1.2 });
        const w = (vb.w - 0.4) / 2;
        [0, 1].forEach((k) => {
          const x = vb.x + k * (w + 0.4);
          D.rect(s, x, vb.y + 2.2, w, 1.75, C.card, C.teal, 1.5);
          T(s, k ? "outer half" : "inner half", { x, y: vb.y + 2.25, w, h: 0.3, size: 11.5, bold: true, color: C.teal, align: "center", margin: 0, space: 0 });
          D.pill(s, x + 0.1, vb.y + 2.65, 0.72, 0.5, "rail", C.blue, C.white, 11);
          D.pill(s, x + 0.1 + 0.72 + 0.1, vb.y + 2.9, 0.55, 0.28, "rung", C.orange, C.white, 10);
          D.pill(s, x + w - 0.82, vb.y + 2.65, 0.72, 0.5, "rail", C.blue, C.white, 11);
          T(s, "fine assembly", { x, y: vb.y + 3.4, w, h: 0.3, size: 11, italic: true, color: C.muted, align: "center", margin: 0, space: 0 });
        });
      },
      analogy:
        "Inlining a function or elaborating a block diagram: a box in the top-level diagram is replaced by the sub-diagram that implements it.",
      notes:
        "`expand` is the substitution operation of an operad: plug a term into each leaf. The type forces the substitute for leaf `c` to have exactly the interface `c.ports`, so the surrounding wiring still type-checks. No behaviour is mentioned yet; this is syntax only.",
    },
    {
      layout: "code", codeW: 6.6, codeTitle: "Hierarchy.lean: the composition law",
      title: "The composition law: evaluating the expansion equals evaluating the coarse term with refined leaves",
      ref: "Hierarchy.lean L19-26",
      code: [
        "theorem Asm.eval_expand",
        "    (σ : (c : Comp) → Asm c.ports)",
        "    (A : Assign) (t : Asm i) :",
        "  (t.expand σ).eval A",
        "    = t.eval (fun c => (σ c).eval A)",
        "",
        "-- five cases, one per generator:",
        "--   leaf   => rfl",
        "--   par / connect / swap / rot",
        "--      => simp + induction hypothesis",
      ],
      readTitle: "READ IT AS",
      points: [
        "Left: build the fine assembly, then evaluate it all the way down.",
        "Right: evaluate each leaf's sub-assembly **first**, then evaluate the coarse wiring with those results.",
        "The two routes agree. So hierarchy is **sound by construction**: nothing is lost by evaluating level by level.",
        "The proof is structural induction; every case but `leaf` is a rewrite.",
      ],
      analogy:
        "Compiler correctness for inlining: inlining a function and then running gives the same answer as calling it and using the result.",
      notes:
        "This is the key law of the module. It lets the model state the coarse design in terms of fine parts without postulating the coarse behaviour. In operad language: `eval` is an algebra homomorphism out of the free operad, and substitution is composition, so evaluation respects composition.",
    },
    {
      layout: "flow",
      title: "A coarse behaviour is defined as what the fine assembly does, not assumed",
      ref: "Hierarchy.lean L28-30",
      nodes: [
        { t: "fine design", s: ["`Assign` on fine leaves", "rail, rung"], fill: C.tealBg, line: C.teal },
        { t: "`coarsen σ`", s: ["evaluate each", "leaf's `σ c`"], fill: C.card, line: C.orange },
        { t: "coarse view", s: ["`Assign` on coarse leaves", "innerHalf, outerHalf"], fill: C.tealBg, line: C.teal },
        { t: "coarse contracts", s: ["`Satisfies` the", "requirement?"], fill: C.card, line: C.blue },
      ],
      edges: ["", "", "eval"],
      points: [
        "`Asm.coarsen σ fine` is one line: `fun c => (σ c).eval fine`. The half-ladder's behaviour is **derived** from its rails and rung.",
        "That is how this model avoids the classic gap where a subsystem model is written by hand and silently disagrees with its implementation.",
        "Both levels remain available. Arithmetic obligations live at the lowest level; contracts compose at the coarse level.",
      ],
      analogy:
        "A facade or abstraction function: the public behaviour of a module is computed from its implementation, never written separately.",
      notes:
        "Refinement mapping in the sense of Abadi and Lamport: a function from the concrete state or behaviour to the abstract one. Here it is actually a function between Assign values, so the coarse view of any fine design is automatic.",
    },
    {
      layout: "code", codeW: 6.8, codeTitle: "Hierarchy.lean: satisfaction transfers down",
      title: "Satisfaction transfers down a level: prove it coarse, and it holds for the fine assembly",
      ref: "Hierarchy.lean L32-52",
      code: [
        "theorem Satisfies.of_expansion",
        "  (h : Satisfies (Asm.coarsen σ fine) t R) :",
        "  Satisfies fine (t.expand σ) R",
        "",
        "theorem Realisable.expand_iff :",
        "  Realisable fine (t.expand σ) ↔",
        "  Realisable (Asm.coarsen σ fine) t",
        "",
        "theorem Asm.eval_expand_mono",
        "  (h : ∀ c, (σ c).eval A ≤ B c) :",
        "  (t.expand σ).eval A ≤ t.eval B",
      ],
      readTitle: "THREE CONSEQUENCES",
      points: [
        "**Transfer:** a proof on the coarse assembly gives the fine one, for free (rewrite by `eval_expand`, done).",
        "**Realisability both ways:** a coarse design is non-vacuous exactly when the fine one is.",
        "**Mono:** if each fine sub-assembly is inside its coarse contract, the expansion is inside the coarse requirement. This is how `Slide.lean` closes its proof.",
      ],
      analogy:
        "Refinement preserves properties: if the interface contract holds and the implementation meets the contract, every client's guarantee holds for the real code.",
      notes:
        "The three theorems are each two or three lines because all work is done by `eval_expand`. `eval_expand_mono` is the useful one in practice: it is how a coarse contract (an upper bound for the half-ladder) is discharged by the fine rails and rung.",
    },
    theoremCards(
      "Depth: hierarchy theorems (full statements)",
      [
        {
          tag: "LAW",
          h: "Asm.eval_expand",
          b:
            "`theorem Asm.eval_expand (σ : (c : Comp) → Asm c.ports) (A : Assign) (t : Asm i) : " +
            "(t.expand σ).eval A = t.eval (fun c => (σ c).eval A)` — five cases on `t`.",
        },
        {
          tag: "COARSEN",
          h: "Asm.coarsen",
          b: "`def Asm.coarsen σ fine := fun c => (σ c).eval fine` — coarse leaf behaviour is **defined**, not axiomatised.",
        },
        {
          tag: "TRANSFER",
          h: "Satisfies.of_expansion",
          b:
            "`(h : Satisfies (coarsen σ fine) t R) → Satisfies fine (t.expand σ) R` — rewrite with `eval_expand`.",
        },
        {
          tag: "REAL + MONO",
          h: "expand_iff & eval_expand_mono",
          b:
            "`Realisable.expand_iff` (iff of nonempty behaviours). " +
            "`eval_expand_mono : (∀ c, (σ c).eval A ≤ B c) → (t.expand σ).eval A ≤ t.eval B`.",
          color: C.green,
        },
      ],
      "Hierarchy.lean L18-54",
      "Inlining commutes with evaluation — the refinement proof obligation collapses to one lemma.",
      "eval_expand is the hinge; other three are short corollaries — say that loudly.",
    ),
    proofSketch({
      title: "Depth: eval_expand — what induction checks",
      ref: "Hierarchy.lean L19-26",
      code: [
        "theorem Asm.eval_expand ... (t : Asm i) :",
        "  (t.expand σ).eval A",
        "    = t.eval (fun c => (σ c).eval A) := by",
        "  induction t with",
        "  | leaf c => rfl",
        "  | par ... => simp [expand, eval, ih]",
        "  | connect ... => simp [expand, eval, ih]",
      ],
      steps: [
        "Leaf: expanding substitutes `σ c`; eval applies `A` — both sides reduce to `(σ c).eval A`.",
        "par/connect/swap/rot: `expand` and `eval` recurse in parallel; IH is exactly the needed equality on subtrees.",
        "No new behaviour axioms — purely syntax-driven rewriting.",
        "Satisfies.of_expansion is `unfold + rw [eval_expand] + exact h` — proof maintenance stays local.",
      ],
      analogy:
        "Compiler correctness for inlining: big-step semantics commute with unfolding function bodies.",
      notes:
        "Mention operad only on Rosetta slide; here stay with 'substitution on AST'.",
    }),
    counterexample({
      title: "Depth: when hierarchy arguments fail",
      ref: "Hierarchy.lean L34-39; Wiring expand typing",
      cards: [
        {
          tag: "SIG",
          h: "Wrong σ interface",
          b: "`σ c` must have ports `c.ports`. Substituting a rail assembly for a rung leaf is a **type error** on `expand`.",
        },
        {
          tag: "MANUAL",
          h: "Hand-written coarse behaviour",
          b: "Skip `coarsen` and guess inner-half table — fine proof may still work, but coarse contracts no longer sound w.r.t. rails.",
        },
        {
          tag: "MONO",
          h: "Missing eval_expand_mono",
          b: "Fine rails meet coarse contracts individually, but eval_mono chain broken — Slide.lean-style discharge fails at expand.",
        },
      ],
      analogy:
        "Facade drift: public API documented separately from implementation until a contract test compares them.",
      notes:
        "First card is the positive story of typing — failed substitution never reaches eval_expand.",
    }),
    rosetta(
      [
        ["`Asm.expand`", "Operadic substitution", "Inline each leaf with a same-interface sub-assembly"],
        ["`eval_expand`", "Algebra homomorphism law", "Evaluate after inline = inline evaluations then eval"],
        ["`coarsen`", "Abstraction / facade", "Coarse Assign derived from fine implementations"],
        ["`of_expansion`", "Refinement preservation", "Proof on abstract graph ⇒ proof on refined graph"],
      ],
      "Hierarchy.lean L3-12",
      "Substitution + homomorphism is the minimum vocabulary; operad is the Mathlib label.",
    ),
    leanTour({
      file: "Hierarchy.lean",
      check: "Asm.eval_expand",
      edit: "-- in leaf case, break goal with `simp only [Asm.eval]` mismatch",
      breakMsg: "induction leaf case does not close",
      ref: "Hierarchy.lean L19-26",
    }),
    exercises({
      paper: [
        "Draw coarse `connect(par inner outer)` and σ mapping halves to `ladderPart` traces. Where is wiring above the leaf unchanged?",
        "Explain in English why `Satisfies.of_expansion` needs no new physics — only `eval_expand`.",
      ],
      lean: [
        "`#check Realisable.expand_iff` — which direction would you use to show fine design is non-vacuous?",
        "Skim `Asm.eval_expand_mono` and relate to Slide.lean coarse contracts.",
      ],
      ref: "Hierarchy.lean; Slide.lean",
    }),
  ],
  openEdge: "`expand` is declared with `Asm` in Wiring; this file only proves eval commutes with substitution and transfers satisfaction — no new ladder numbers.",
};

// ------------------------------------------------------------------- Joint
const joint = {
  id: "Joint", file: "Joint.lean", lines: 25, part: "B",
  question: "What does a rigid rung force on the two rails it joins?",
  slides: [
    {
      layout: "split", pw: 5.2,
      title: "Joint: a rigid rung forces both rails to the same setting, and the model proves it once",
      ref: "Joint.lean L1-10",
      points: [
        "**Question:** a half-ladder is two rails and a rung. What can the pair do?",
        "The rung is rigid: its two ends carry the **same** value (`left = right`).",
        "Each end is mated to a rail socket, so both rails must sit at the **same** socket value `s`.",
        "That socket value is the rail's **configuration**: a pair (pin hole `k`, hinge position `j`).",
      ],
      visual: (s, vb, D) => {
        const x0 = vb.x + 0.3, y0 = vb.y + 0.2;
        D.rect(s, x0, y0, 0.45, 3.4, C.blue);
        D.rect(s, x0 + vb.w - 1.05, y0, 0.45, 3.4, C.blue);
        D.rect(s, x0 + 0.45, y0 + 1.6, vb.w - 1.5, 0.22, C.orange);
        T(s, "rail 1", { x: x0 - 0.2, y: y0 + 3.45, w: 0.85, h: 0.3, size: 12, bold: true, color: C.blue, align: "center", margin: 0, space: 0 });
        T(s, "rail 2", { x: x0 + vb.w - 1.25, y: y0 + 3.45, w: 0.85, h: 0.3, size: 12, bold: true, color: C.blue, align: "center", margin: 0, space: 0 });
        T(s, "rigid rung: left end = right end", { x: x0 + 0.5, y: y0 + 1.15, w: vb.w - 1.6, h: 0.35, size: 12, bold: true, color: C.orange, align: "center", margin: 0, space: 0 });
        T(s, "socket value s", { x: x0 + 0.5, y: y0 + 1.9, w: vb.w - 1.6, h: 0.35, size: 13, bold: true, color: C.ink, align: "center", margin: 0, space: 0 });
        T(s, "same s on both rails", { x: x0 + 0.5, y: y0 + 2.3, w: vb.w - 1.6, h: 0.3, size: 11.5, italic: true, color: C.muted, align: "center", margin: 0, space: 0 });
      },
      analogy:
        "A rigid link in a mechanism, or a shared foreign key: two rows joined on the same column must agree on it, so there is really only one free value.",
      notes:
        "The module's name is about the joint formed at the rung. It is the smallest module (25 lines) but it is used by both slices. The point to make: this constraint is not an assumption; it falls out of the rung's behaviour (`left = right`) plus the wiring.",
    },
    {
      layout: "code", codeW: 6.9, codeTitle: "Joint.lean: ladderPart_iff",
      title: "`ladderPart_iff`: a tuple is a behaviour of the half exactly when one s works for both rails",
      ref: "Joint.lean L14-23",
      code: [
        "theorem ladderPart_iff (x y : PortColor)",
        "    (rail : Asm [.rungSocket, x, y])",
        "    (A : Assign)",
        "    (hr : A .rung =",
        "      {v | v.1 = v.2.1})",
        "    (v : ... x₁ y₁ x₂ y₂ ...) :",
        "  v ∈ (ladderPart x y rail).eval A ↔",
        "    ∃ s, (s, x₁, y₁) ∈ rail.eval A",
        "       ∧ (s, x₂, y₂) ∈ rail.eval A",
      ],
      readTitle: "READ IT AS",
      points: [
        "Input: any rail assembly with a socket and two other ports. Hypothesis: the rung is rigid.",
        "Output: the half's behaviour is **exactly** \"there exists one socket value `s` such that rail 1 and rail 2 each allow their tuple\".",
        "An iff, not an implication: no behaviour is lost and none is invented.",
        "The proof is `simp` over the five relational operations.",
      ],
      analogy:
        "A join on a shared key written as an existential: `SELECT ... FROM rail r1 JOIN rail r2 ON r1.s = r2.s`, then drop `s`.",
      notes:
        "Generic in the two non-socket port colours x and y, so it works for any rail with a socket and two other ports. The socket value in this model is a pair (pin hole, hinge position). `Agree` and `Vals.split` in the simp set are the bookkeeping for mating ports.",
    },
    {
      layout: "cards", cols: 3,
      title: "Proved once and reused: both halves of the ladder get their behaviour from this one theorem",
      ref: "Design.lean L110-134 (`halfIn_iff`, `halfOut_iff`)",
      cards: [
        { tag: "GENERIC", h: "Any rail, any colours", b: "The theorem quantifies over the rail's behaviour and the two port colours. `Design.lean` instantiates it for the inner and outer half; no wiring proof is repeated.", color: C.teal },
        { tag: "DESIGN SUPPLIES", h: "Rail behaviour", b: "The design only states what a single rail can do: sit at one pin hole and one hinge position, and report its overlap and angle.", color: C.blue },
        { tag: "RESULT", h: "Derived half behaviour", b: "`halfIn_iff` and `halfOut_iff` follow in a few lines. The half-ladder is never specified by hand.", color: C.orange },
      ],
      analogy:
        "A shared library function with generics: write it once with a type parameter, call it from two modules, and fix bugs in one place.",
      notes:
        "Show where this is called from Design.lean: `halfIn_iff` and `halfOut_iff` each start with `ladderPart_iff`. The generic formulation means the structural argument is done once, for both slices and all three modes.",
    },
    theoremCards(
      "Depth: ladderPart_iff (exact characterisation)",
      [
        {
          tag: "IFF",
          h: "Full statement",
          b:
            "`theorem ladderPart_iff (x y : PortColor) (rail : Asm [.rungSocket, x, y]) (A : Assign) " +
            "(hr : A .rung = {v | v.1 = v.2.1}) (v : …) : " +
            "`v ∈ (ladderPart x y rail).eval A ↔ ∃ s, (s,…) ∈ rail.eval A ∧ (s,…) ∈ rail.eval A` — same socket value `s` on both rails.",
        },
        {
          tag: "HYP",
          h: "Rigid rung",
          b: "`hr` is the rung leaf as `{v | left end = right end}` on `(ℕ×ℕ)²` — equality constraint, not a loose bound.",
        },
        {
          tag: "PROOF",
          h: "Mechanised",
          b: "Proof is `simp` on `ladderPart`, `eval`, `connect`, `rot`, `swap`, `par`, `Vals.split`, `Agree` — one script, no case splits by mode.",
        },
      ],
      "Joint.lean L16-23",
      "Exact iff: no extra behaviours, no missing ones — the duality slide in the series.",
      "Emphasise **iff** vs one-sided implication — allocation bugs show up as the ∃ side.",
    ),
    proofSketch({
      title: "Depth: what simp is checking",
      ref: "Joint.lean L21-23",
      steps: [
        "Expand `ladderPart` to nested `par` and `connect` — same tree Wiring defines.",
        "`eval` pushes `Assign` through each combinator; connect adds ∃ over agreeing socket values.",
        "Rung hypothesis `hr` identifies the two rung ends — forces a single shared value into both rail sockets.",
        "Result packages the four open port values as ∃ one configuration `s` for both rails.",
      ],
      analogy:
        "JOIN ON key with FOREIGN KEY equality: duplicate key columns collapse to one existential witness.",
      notes:
        "Generic in `x`,`y` — Design instantiates for slide/hinge colours on inner vs outer rails.",
    }),
    counterexample({
      title: "Depth: broken joints the iff exposes",
      ref: "Joint.lean L16-18",
      cards: [
        {
          tag: "SOFT RUNG",
          h: "Drop hr",
          b: "Allow independent rung ends — ∃ s may fail; half behaviour over-approximates what two rails can do together.",
        },
        {
          tag: "ONE RAIL",
          h: "Asymmetric tables",
          b: "Rail 1 allows hole 3, rail 2 hole 4 — no single `s` satisfies both members; tuple ∉ eval.",
        },
        {
          tag: "IMP ONLY",
          h: "Prove ⊂ not =",
          b: "One-sided inclusion invents behaviours or hides impossible configs — exact iff is the regression test.",
        },
      ],
      analogy:
        "Distributed systems: two-phase commit requires the same decision record — asymmetric local states have no global witness.",
      notes:
        "Bridge to Behaviour connect: equality at mate is the same idea at half-ladder scale.",
    }),
    rosetta(
      [
        ["`v ∈ eval`", "Membership in relational semantics", "Row allowed by the wired assembly"],
        ["`↔ ∃ s, …`", "Characterisation / witness", "Expose the hidden shared configuration"],
        ["`hr` on rung", "Guard / precondition", "Schema constraint on leaf assignment"],
        ["Exact iff", "No over-approximation", "Counterexample-driven verification friendly"],
      ],
      "Joint.lean L16-23",
      "No category theory on this slide — just relational characterisation vocabulary.",
    ),
    leanTour({
      file: "Joint.lean",
      check: "ladderPart_iff",
      edit: "-- weaken hr to `True` or break `v.1 = v.2.1`",
      breakMsg: "iff no longer closes; simp leaves wrong goal",
      ref: "Joint.lean L16-23",
      notes: "Joint is tiny — good file for a first `#check` + open buffer workshop.",
    }),
    exercises({
      paper: [
        "Write the half-ladder behaviour as an SQL query: two rail tables, one rigid rung, join on socket s.",
        "Which direction of the iff do you use when **refuting** a design (finding a counterexample row)?",
      ],
      lean: [
        "Read `Design.halfIn_iff` — identify the `ladderPart_iff` invocation and instantiations of `x`,`y`.",
        "Optional: trace which `Agree` cases appear in the simp set.",
      ],
      ref: "Joint.lean; Design.lean L110-134",
    }),
  ],
  openEdge: "Generic structural fact only — rail tables and mode-specific halves are supplied in Design.lean; no pin arithmetic here.",
};

module.exports = { modules: [hierarchy, joint] };
