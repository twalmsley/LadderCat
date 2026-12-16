// Introduction slides (8).
const { C, F, T } = require("../lib");

const modulePills = [
  ["A", "Foundations", ["Kinds", "Wiring", "Behaviour", "Requirement"]],
  ["B", "Hierarchy", ["Hierarchy", "Joint"]],
  ["C", "Operation", ["Operation", "Reach"]],
  ["D", "The ladder design", ["Design", "Slide", "Hinge", "Convertible", "AsBuilt"]],
  ["E", "Process", ["Algebra", "Process", "ProcessCat"]],
  ["F", "Deeper requirements", ["Galois", "Hidden", "Capability", "TappedExpand", "Modes"]],
  ["G", "Semantic target", ["IES", "IESModel"]],
];
const partColor = { A: C.blue, B: C.teal, C: C.orange, D: C.purple, E: C.gold, F: C.crimson, G: C.slate };

module.exports = [
  // 1 ------------------------------------------------------------------ title
  {
    layout: "title",
    kicker: "LADDER-CAT  ·  EXPLAINER DECK",
    title: "Proving a ladder correct, from specification to operation",
    subtitle:
      "A guided tour of the Lean 4 + Mathlib model of a convertible ladder, written for systems and software engineers. No category theory or Lean background assumed.",
    foot: "23 Lean modules  ·  about 3,100 lines  ·  0 `sorry`  ·  overview deck and basis for per-module presentations".replace(/`/g, ""),
    deco: (s, D) => {
      const x0 = 10.5, x1 = 12.1;
      D.rect(s, x0, 1.0, 0.16, 5.4, C.orange);
      D.rect(s, x1, 1.0, 0.16, 5.4, C.orange);
      for (let i = 0; i < 7; i++) D.rect(s, x0 + 0.16, 1.45 + i * 0.75, x1 - x0 - 0.16, 0.1, "C9D1E0");
    },
    notes:
      "Welcome. This deck explains the ladder-cat repository: a machine-checked model of a convertible ladder (A-frame, extended to double length, or folded flat). It is aimed at engineers who have never used Lean or category theory. Each of the 23 Lean modules gets 3 to 5 slides, with an analogy from systems or software engineering. The deck is the skeleton for later, more detailed per-module presentations.",
  },

  // 2 ------------------------------------------------------------------ problem
  {
    layout: "flow",
    title: "Every assurance chain has the same shape: specify, design, build, inspect, operate",
    nodes: [
      { t: "Specification", s: "What must it do?" },
      { t: "Design", s: "Parameters and structure" },
      { t: "Manufacture", s: "Cut and assemble" },
      { t: "As-built", s: "This unit, as measured" },
      { t: "Operation", s: "Used safely in the field" },
    ],
    edges: ["met by", "built by", "inspected", "used in"],
    nodeH: 1.15,
    points: [
      "Normally traceability is **drawn**: arrows in a requirements tool that nobody can run. Here every arrow is a **theorem** that the Lean checker has verified.",
      "The example is deliberately small: a **convertible ladder** that works as A-frame steps, slides out to double length, or folds flat for storage.",
      "Numbers are invented (EN 131-shaped) and physics is not modelled. Only arithmetic over millimetres and degrees is checked, so the trust boundary stays visible.",
    ],
    analogy:
      "CI for the V-model: each link in the chain is a test that runs inside the compiler, and the build fails if any link breaks.",
    notes:
      "Set the scene. The five boxes are the lifecycle of any engineered product. In most organisations the arrows are documents or tool links. In this repository each arrow corresponds to a Lean theorem: design satisfies spec (Requirement, Slide, Hinge, Modes), manufacture covers the BOM (Process), as-built conforms (AsBuilt), operation is safe (Operation, Reach). Emphasise that the physical numbers are invented and physics is out of scope.",
  },

  // 3 ------------------------------------------------------------------ why CT + Lean
  {
    layout: "compare",
    title: "Why category theory and Lean? One is the maths of composition, the other a compiler for proofs",
    left: {
      h: "Category theory: the maths of composition",
      color: C.blue,
      pts: [
        "Systems are built by plugging parts together through typed interfaces. Category theory is the mathematics of exactly that.",
        "It gives names to **what stays true when you compose**: a check on the parts implies a check on the whole.",
        "You do not need the theory to follow this deck: every idea has an engineering twin, introduced one at a time.",
      ],
    },
    right: {
      h: "Lean 4: a compiler for proofs",
      color: C.orange,
      pts: [
        "A proof is a program. The type checker accepts it or rejects it; there is no \"mostly proved\".",
        "`lake build` passing means every theorem holds. Zero `sorry` means there are no gaps.",
        "Mathlib supplies thousands of vetted lemmas and real definitions: preorders, functors, monoidal categories.",
      ],
    },
    mid: "+",
    analogy:
      "Design patterns plus a type system: category theory supplies the patterns for composing systems, Lean enforces that you apply them correctly.",
    notes:
      "Keep this short. The audience should leave knowing: (1) category theory here means 'composition with typed interfaces', not abstract nonsense; (2) Lean is a proof checker whose output is binary. The next two slides give a decoder for the Lean syntax and the category-theory words.",
  },

  // 4 ------------------------------------------------------------------ Lean cheat sheet
  {
    layout: "mapping",
    title: "Lean in one slide: eight constructs are enough to read everything that follows",
    head: ["Lean", "You would write in a normal language", "Example in this repo"],
    colW: [2.6, 5.0, 4.53],
    size: 12.5,
    monoFirst: true,
    rows: [
      ["structure", "A struct / record / config object", "`SlideDesign {halfLen, pitch, holes}`"],
      ["inductive", "An enum, tagged union or AST node type", "`Asm` (leaf, par, connect, ...)"],
      ["def", "A pure function", "`Asm.eval`, `Asm.bom`"],
      ["theorem", "A unit test proved for **all** inputs, not just samples", "`eval_mono`, `reach_iff`"],
      ["∀ x, P x   ∃ x, P x", "\"for every x ...\"  /  \"there is some x ...\"", "`∀ k < holes, 500 ≤ overlapAt k`"],
      ["A ≤ B   A ⊆ B", "\"A is stricter than (refines) B\"; for sets, subset", "`design behaviour ≤ requirement`"],
      ["by decide", "Settle a finite claim by brute-force computation", "`s0_arith`, `Reach ⟨.extended, 2, true⟩`"],
      ["sorry", "A TODO that skips the proof. **Absent** from this repo", "0 occurrences, checked by `grep`"],
    ],
    notes:
      "Walk the table top to bottom. Stress 'theorem = test for all inputs'. `decide` is the checker running the computation itself. `sorry` is how you cheat in Lean; the repo has none. Later slides show real code in dark panels; they are abbreviated for the slide but taken from the real files.",
  },

  // 5 ------------------------------------------------------------------ CT decoder
  {
    layout: "mapping",
    title: "Seven category-theory words, translated into things engineers already use",
    head: ["Word", "Plain meaning", "First seen in"],
    colW: [2.7, 6.5, 2.93],
    size: 12.5,
    rows: [
      ["Category", "Objects plus typed arrows that chain together (a typed graph with composition)", "Kinds"],
      ["Preorder (thin category)", "At most one arrow between two things: a plain \"≤\" order, such as is-a", "Kinds, Requirement"],
      ["Operad", "A grammar for plugging boxes with typed ports into bigger boxes", "Wiring"],
      ["Algebra (over an operad)", "One way to interpret that grammar: an evaluator or visitor", "Behaviour, Algebra"],
      ["Functor", "A structure-preserving translation between two models", "IES, ProcessCat"],
      ["Monoidal", "Things combined side by side (⊗), here with no copying or deleting", "ProcessCat"],
      ["Galois connection", "A pair of maps where one is the best-possible inverse of the other, like ⌊b/n⌋", "Galois"],
    ],
    notes:
      "Do not try to teach the theory. The point is to build a vocabulary bridge. Each word returns later with a concrete example. A fuller 'Rosetta stone' is in the summary section.",
  },

  // 6 ------------------------------------------------------------------ running example
  {
    layout: "stats",
    title: "The running example fits in a few numbers: seven design parameters, three modes",
    stats: [
      { n: "2400 mm", l: "half-ladder length", nsize: 30 },
      { n: "6 holes", l: "lock-pin positions, 300 mm pitch", nsize: 30 },
      { n: "24° 30° 36°", l: "hinge lock detents (fold at 2°)", nsize: 26 },
      { n: "≥ 500 mm", l: "required overlap when extended", nsize: 30 },
    ],
    statH: 1.45,
    points: [
      "A ladder is **two half-ladders**; each half is **two rails and one rung**. The same rails serve every mode.",
      "**Stowed**: halves nested and hinge folded flat (length ≤ 2500 mm, fold ≤ 5°). **Extended**: halves slid out on 6 pin holes. **A-frame**: hinge locked at 24°, 30° or 36° (window 20–40°).",
      "**Process**: a 6000 mm tube and a 450 mm tube are cut into two rails, one rung and offcuts. **Operation**: lock pins and loading follow safety rules.",
    ],
    psize: 14.5,
    analogy:
      "A reference design with a datasheet: every later theorem is a check of this datasheet against this requirements list, never a general statement about all ladders.",
    notes:
      "All numbers are invented and EN 131-shaped (EN 131 is the European standard for ladders). They live in Slide.lean (s0), Hinge.lean (h0), Convertible.lean (D0 and R0). Having concrete numbers makes every abstract statement checkable by eye: for example overlaps at the six holes are 2400, 2100, 1800, 1500, 1200, 900 mm.",
  },

  // 7 ------------------------------------------------------------------ architecture map
  {
    layout: "custom",
    title: "The model is 23 Lean modules in seven parts; this deck follows the order below",
    draw: (s, b, D) => {
      const rowH = 0.6, gap = 0.075;
      modulePills.forEach(([id, name, mods], i) => {
        const y = b.y + 0.02 + i * (rowH + gap);
        const col = partColor[id];
        T(s, `${id}  ${name}`, { x: b.x, y, w: 3.0, h: rowH, fill: col, color: C.white, bold: true, size: 13.5, valign: "middle", margin: 10, space: 0, font: F.head });
        D.rect(s, b.x + 3.0, y, b.w - 3.0, rowH, C.card, C.line);
        mods.forEach((m, j) => {
          D.pill(s, b.x + 3.2 + j * 1.78, y + 0.1, 1.64, rowH - 0.2, m + ".lean", col, C.white, 11);
        });
      });
      T(s, "Parts depend mostly on earlier parts. Part G (IES) ties Operation, Design and Modes together; Part F builds on Foundations and Hierarchy.", { x: b.x, y: b.y + 7 * (rowH + gap) + 0.02, w: b.w, h: 0.4, size: 12.5, color: C.muted, italic: true, margin: 0, space: 0 });
    },
    notes:
      "Read the rows top to bottom. A builds the vocabulary (kinds, wiring, behaviour, requirement). B adds hierarchy. C is the state machine for operation. D is the concrete ladder: design, the two requirement 'slices', the bundle and as-built. E is process: algebra, manufacturing, monoidal category. F is the deeper requirement theory added later: Galois connections, hidden values, capabilities, tapped expansion, per-mode requirements. G ties everything to the IES ontology. Module line counts: Kinds 73, Wiring 189, Behaviour 107, Requirement 38, Hierarchy 56, Joint 25, Operation 59, Reach 114, Design 187, Slide 87, Hinge 92, Convertible 59, AsBuilt 153, Algebra 85, Process 126, ProcessCat 180, Galois 234, Hidden 189, Capability 143, TappedExpand 195, Modes 431, IES 136, IESModel 162.",
  },

  // 8 ------------------------------------------------------------------ how to read
  {
    layout: "flow",
    title: "Every module gets three to five slides: problem, idea, analogy, proof",
    nodes: [
      { t: "Problem", s: "What question does this module answer?" },
      { t: "Idea", s: "The core construction, as a picture" },
      { t: "Analogy", s: "Its twin in software or systems engineering" },
      { t: "Proof", s: "What Lean verifies, with a worked example" },
    ],
    edges: ["", "", ""],
    nodeH: 1.25,
    points: [
      "Slide titles state the takeaway. The orange **ANALOGY** band gives the engineering twin; dark panels show abbreviated real Lean code.",
      "The source line at the bottom names the Lean file so you can open it alongside.",
      "**Speaker notes** hold the longer explanation and are the seed for the detailed per-module presentations.",
    ],
    analogy:
      "Like a design-review pack: for each subsystem, the problem statement, the architecture sketch, the familiar precedent, and the verification evidence.",
    notes:
      "Explain the reading conventions. If presenting live, ask the audience to hold questions about syntax: each module's slides introduce only the Lean it uses. The companion document docs/PLAN-per-module-presentations.md describes how each module will be expanded into its own deck.",
  },
];
