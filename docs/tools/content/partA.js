// Part A: Foundations (Kinds, Wiring, Behaviour, Requirement) -- 17 slides.
const { C, F, T } = require("../lib");
const { rosetta, leanTour, exercises, theoremCards, proofSketch, counterexample } = require("./deepCommon");

// ---- small local drawing helpers
const node = (s, D, x, y, w, text, col, h = 0.5) =>
  D.box(s, x, y, w, h, text, null, { fill: C.card, line: col, lineW: 1.5, size: 11, titleBoost: 0, titleColor: C.ink, font: F.body, round: true });
const up = (s, D, c, p, col = C.muted) => D.arrow(s, c.x + c.w / 2, c.y, p.x + p.w / 2, p.y + p.h, { color: col, width: 1.5 });

const kinds = {
  id: "Kinds", file: "Kinds.lean", lines: 73, part: "A",
  question: "What sorts of thing exist, and which are special cases of which?",
  slides: [
    {
      layout: "split", pw: 4.8,
      title: "Kinds: the type hierarchy of products is a tiny category, just an ordered set",
      ref: "Kinds.lean L14-46",
      points: [
        "**Question:** what sorts of thing exist, and which are special cases of which?",
        "`ProductKind` lists nine kinds, from `artefact` down to `rail`, `rung` and `halfLadder`.",
        "`IsA` is the closure of a short table of immediate **parent** edges.",
        "A convertible ladder is both a step ladder and an extension ladder, so the hierarchy is a **diamond**, not a tree.",
      ],
      visual: (s, vb, D) => {
        const N = (x, y, w) => ({ x: vb.x + x, y: vb.y + y, w, h: 0.5 });
        const art = N(2.485, 0, 1.25), lad = N(0.71, 1.05, 1.25), comp = N(4.26, 1.05, 1.5);
        const step = N(0, 2.1, 1.25), ext = N(1.42, 2.1, 1.25), rail = N(2.84, 2.1, 1.25), rung = N(4.26, 2.1, 1.25), half = N(5.68 - 0.0, 2.1, 1.25);
        const conv = N(0.485, 3.15, 1.7);
        [[step, lad], [ext, lad], [lad, art], [comp, art], [rail, comp], [rung, comp], [half, comp], [conv, step], [conv, ext]].forEach(([c, p]) => up(s, D, c, p));
        [[art, "artefact", C.blue], [lad, "ladder", C.blue], [comp, "component", C.teal], [step, "stepLadder", C.blue], [ext, "extensionLadder", C.blue], [rail, "rail", C.teal], [rung, "rung", C.teal], [half, "halfLadder", C.teal], [conv, "convertibleLadder", C.orange]].forEach(([n, t, col]) => node(s, D, n.x, n.y, n.w, t, col));
        T(s, "arrow = \"is a\"", { x: vb.x + 3.3, y: vb.y + 3.3, w: 2.4, h: 0.3, size: 11, color: C.muted, italic: true, margin: 0, space: 0 });
      },
      analogy:
        "A class diagram with `extends` arrows. Lean plays the compiler: `convertibleLadder ⟶ artefact` is a path of is-a arrows that it can check.",
      notes:
        "Kinds are the type level: classes of thing, as opposed to individual ladders. The immediate-parent table is in `ProductKind.parent`. IsA is its reflexive-transitive closure. The diamond (convertibleLadder under both stepLadder and extensionLadder) is why this is a poset rather than a tree; it is the multiple-inheritance case. Later, IES.lean maps these kinds into ontology classes and requires the map to respect this order.",
    },
    {
      layout: "code", codeW: 6.4, codeTitle: "Kinds.lean (abbreviated)",
      title: "In category terms: a preorder is a category, and Mathlib hands us the category for free",
      ref: "Kinds.lean L17-58",
      code: [
        "inductive ProductKind",
        "  | artefact | ladder | stepLadder",
        "  | extensionLadder | convertibleLadder",
        "  | component | rail | rung | halfLadder",
        "",
        "def IsA (a b : ProductKind) : Prop :=",
        "  Relation.ReflTransGen parent a b",
        "",
        "instance : Preorder ProductKind where",
        "  le := IsA            -- a ≤ b  means  \"a is a b\"",
        "",
        "example : CategoryTheory.Category ProductKind :=",
        "  inferInstance        -- found automatically",
      ],
      readTitle: "READ IT AS",
      points: [
        "A **preorder** (reflexive and transitive ≤) is a category with at most one arrow between any two objects.",
        "Reflexive: every kind is-a itself (the identity arrow). Transitive: is-a chains compose.",
        "`inferInstance` asks Lean to build the `Category` from the `Preorder`. It succeeds, so the line compiles.",
        "Why bother? Later, every translation between models is a **functor** between categories like this one.",
      ],
      psize: 14,
      analogy:
        "Interface inheritance: `A extends B` is an arrow, and the compiler already knows that `extends` composes. If A extends B and B extends C, then A is a C.",
      notes:
        "A thin category has at most one morphism between two objects, so it is the same thing as a preorder. Mathlib already knows this: `Preorder` gives `Category`. We therefore get categorical vocabulary (functors, adjunctions) without defining a category by hand.",
    },
    {
      layout: "cards", cols: 3,
      title: "Two checked facts show the order is the one we intend, and a third use is coming",
      ref: "Kinds.lean L59-71",
      cards: [
        { tag: "EXAMPLE 1", h: "convertible ⟶ stepLadder", b: "A direct edge in the parent table. The proof is `by decide`: Lean looks the pair up in the Boolean `parent` function." },
        { tag: "EXAMPLE 2", h: "convertible ⟶ artefact", b: "A three-step chain: stepLadder, then ladder, then artefact. Arrow composition is just `.trans` on the underlying relation." },
        { tag: "USED LATER", h: "Kinds ↦ IES classes", b: "`IES.lean` maps each kind to an ontology class and **requires** that this order is preserved. If the two hierarchies disagree, the build fails." },
      ],
      analogy:
        "Compile-time unit tests for a type hierarchy: expected is-a relations are proved once, and later mappings must respect them or the build breaks.",
      notes:
        "These are the only two theorems in Kinds.lean (both written as `example`). The substantive use is `KindInterp.mono` in IES.lean, which demands that a ≤ b implies cls a is a subclass of cls b.",
    },
    theoremCards(
      "Depth: full statements in Kinds.lean",
      [
        {
          tag: "ORDER",
          h: "IsA and Preorder",
          b:
            "`def IsA (a b : ProductKind) : Prop := Relation.ReflTransGen (fun x y => parent x y = true) a b`. " +
            "`instance : Preorder ProductKind` with `le := IsA`, `le_refl` by `ReflTransGen.refl`, `le_trans` by `ReflTransGen.trans`.",
        },
        {
          tag: "CATEGORY",
          h: "Thin category (Mathlib)",
          b:
            "`example : CategoryTheory.Category ProductKind := inferInstance`. " +
            "In this category, `a ⟶ b` exists iff `IsA a b`, and there is at most one such arrow.",
        },
        {
          tag: "EXAMPLES",
          h: "convertibleLadder ⟶ …",
          b:
            "`example : convertibleLadder ⟶ stepLadder` via `homOfLE (ReflTransGen.single (by decide))`. " +
            "`example : convertibleLadder ⟶ artefact` chains stepLadder → ladder → artefact with `.trans`.",
        },
        {
          tag: "DOWNSTREAM",
          h: "KindInterp.mono (IES.lean)",
          b:
            "`structure KindInterp` requires `mono : ∀ {a b}, a ≤ b → cls a ≤ cls b` (subclass in the ontology fragment). " +
            "Kinds.lean never mentions IES; it only supplies the preorder the functor must respect.",
          color: C.orange,
        },
      ],
      "Kinds.lean L48-70; IES.lean L74-79",
      "A signed interface contract: Mathlib checks the type hierarchy once; every later translation must be monotone or the build breaks.",
      "Read the DOWNSTREAM card: attendees who skip Part G still get why the diamond matters (multiple paths must agree).",
    ),
    proofSketch({
      title: "Depth: what Lean checks for Preorder → Category",
      ref: "Kinds.lean L51-57; Mathlib Preorder→Category",
      steps: [
        "Mathlib already proves: any `Preorder` yields a `Category` with hom-sets either empty or a singleton.",
        "Objects are kind names; a morphism `a ⟶ b` is packaged as a proof `a ≤ b`, i.e. an `IsA` chain.",
        "Identity is `le_refl`; composition is `le_trans` — the same transitivity you use in a Java `extends` graph.",
        "`inferInstance` searches for that instance; success means our `IsA` really is reflexive and transitive on `parent`.",
      ],
      analogy:
        "Generating boilerplate from an annotated schema: you declare edges once; the framework derives composition laws.",
      notes:
        "No tactic tour — the point is Mathlib discharges category laws from order laws. If someone breaks `parent`, `le_trans` fails first, often before any ontology work.",
    }),
    counterexample({
      title: "Depth: a hierarchy that looks right but fails the checker",
      ref: "Kinds.lean L31-41 (`parent` table)",
      cards: [
        {
          tag: "FAIL",
          h: "Treat convertible as only under extension",
          b: "Drop the `convertibleLadder → stepLadder` edge. Marketing still says \"convertible step ladder\", but `convertibleLadder ⟶ stepLadder` no longer compiles.",
        },
        {
          tag: "FAIL",
          h: "Cycle in parent",
          b: "Add `ladder → stepLadder`. Transitivity would imply kinds equal themselves through a loop; `Preorder` instance breaks.",
        },
        {
          tag: "FAIL",
          h: "KindInterp.mono later",
          b: "Kinds compile, but map `stepLadder` below `extensionLadder` in IES. Monotone map proof fails even though local examples in Kinds.lean still pass.",
        },
      ],
      analogy:
        "Schema migration tests: the ER diagram and the ORM annotations must stay aligned or CI fails on the mapping layer, not on the feature code.",
      notes:
        "Third card is the realistic failure: two teams maintain parallel hierarchies. Kinds is the source of truth for the *type* order; IES must follow.",
    }),
    rosetta(
      [
        ["`IsA a b`", "`a ≤ b` in `Preorder ProductKind`", "`a` is a subtype / specialisation of `b`"],
        ["`a ⟶ b` (thin cat)", "`CategoryTheory.homOfLE`", "A proof-carrying subtyping arrow (at most one)"],
        ["Diamond under convertible", "Poset, not tree", "Multiple inheritance: two parents, one child"],
        ["`KindInterp.mono`", "Functor between thin categories", "Ontology map preserves the `extends` order"],
      ],
      "Kinds.lean L48-62; summary Rosetta",
      "Offer the right-hand column as the working vocabulary; left column is for Mathlib cross-refs only.",
    ),
    leanTour({
      file: "Kinds.lean",
      check: "ProductKind.convertibleLadder ⟶ ProductKind.artefact",
      edit: "-- in `parent`, comment out: convertibleLadder, stepLadder => true",
      breakMsg: "missing `IsA convertibleLadder stepLadder` / hom does not typecheck",
      ref: "Kinds.lean L35-36, L59-70",
      notes:
        "Fast demo: break parent, watch hom examples fail, restore. Good negative test for audiences who doubt formal methods.",
    }),
    exercises({
      paper: [
        "Draw the `parent` edges for convertible, step, extension, ladder, artefact. Mark the diamond. Which `IsA` claims are single-step vs need `.trans`?",
        "Suppose a new kind `platform` sits under `component` only. Which existing `example` lines in Kinds.lean would you add to lock the intent?",
      ],
      lean: [
        "`#check` the two `example` morphisms and one invented impossible edge (expect failure).",
        "Sketch what `KindInterp.mono` would require for `convertibleLadder ≤ ladder` (plain English: subclass names).",
      ],
      ref: "Kinds.lean; IES.lean KindInterp",
      notes: "Paper question 1 is the whole module in one picture. Lean optional: only `#check`, no new proofs required.",
    }),
  ],
  openEdge: "Only fixes the kind preorder and thin-category instance; `KindInterp.mono` and ontology classes live in `IES.lean`.",
};

// ------------------------------------------------------------------- Wiring
const portDiagram = (s, vb, D) => {
  const x0 = vb.x, y0 = vb.y;
  const rail = (x, label) => {
    D.rect(s, x0 + x, y0 + 0.15, 1.3, 3.0, C.card, C.slate, 1.5);
    T(s, label, { x: x0 + x, y: y0 + 0.2, w: 1.3, h: 0.3, size: 11.5, bold: true, align: "center", margin: 0, space: 0 });
  };
  rail(0.95, "rail 1"); rail(4.15, "rail 2");
  D.rect(s, x0 + 2.25, y0 + 1.56, 1.9, 0.14, C.teal);
  T(s, "rung", { x: x0 + 2.25, y: y0 + 1.1, w: 1.9, h: 0.3, size: 11.5, bold: true, color: C.teal, align: "center", margin: 0, space: 0 });
  D.oval(s, x0 + 2.15, y0 + 1.53, 0.2, 0.2, C.teal, C.teal);
  D.oval(s, x0 + 4.05, y0 + 1.53, 0.2, 0.2, C.teal, C.teal);
  T(s, "socket", { x: x0 + 0.95, y: y0 + 1.7, w: 1.3, h: 0.28, size: 10, color: C.teal, align: "right", margin: 0, space: 0 });
  [[0.85, C.orange, "slide"], [2.4, C.purple, "hinge"]].forEach(([yy, col, lab]) => {
    D.oval(s, x0 + 0.85, y0 + yy, 0.2, 0.2, col, col);
    T(s, lab, { x: x0 - 0.05, y: y0 + yy - 0.02, w: 0.85, h: 0.25, size: 10.5, color: col, bold: true, align: "right", margin: 0, space: 0 });
    D.oval(s, x0 + 5.35, y0 + yy, 0.2, 0.2, col, col);
    T(s, lab, { x: x0 + 5.6, y: y0 + yy - 0.02, w: 0.8, h: 0.25, size: 10.5, color: col, bold: true, margin: 0, space: 0 });
  });
  T(s, "Open interface of the half-ladder: [slide, hinge, slide, hinge]. The rung ends are mated to the rail sockets and hidden.", { x: x0, y: y0 + 3.35, w: 6.4, h: 0.6, size: 12, color: C.muted, italic: true, margin: 0, space: 0 });
};

const modeDiagram = (s, b, D) => {
  const gap = 0.3, cw = (b.w - 2 * gap) / 3;
  const cols = [
    { h: "Extension", asm: "extensionClosed", slide: true, hinge: false, open: "4 hinge ports open", col: C.orange },
    { h: "A-frame", asm: "aframeClosed", slide: false, hinge: true, open: "4 slide ports open", col: C.purple },
    { h: "Stowed", asm: "stowedClosed", slide: true, hinge: true, open: "no ports open", col: C.slate },
  ];
  cols.forEach((c, i) => {
    const x = b.x + i * (cw + gap), y = b.y;
    D.rect(s, x, y, cw, b.h - 0.15, C.card, C.line);
    T(s, c.h, { x, y, w: cw, h: 0.55, fill: c.col, color: C.white, bold: true, size: 15, valign: "middle", margin: 10, space: 0, font: F.head });
    D.box(s, x + 0.2, y + 0.85, 1.0, 1.0, "inner half", "4 ports", { fill: C.blueBg, line: C.blue, size: 11 });
    D.box(s, x + cw - 1.2, y + 0.85, 1.0, 1.0, "outer half", "4 ports", { fill: C.tealBg, line: C.teal, size: 11 });
    [[c.slide, 1.15, C.orange, "slide"], [c.hinge, 1.6, C.purple, "hinge"]].forEach(([mated, dy, col, lab]) => {
      D.arrow(s, x + 1.2, y + dy + 0.1, x + cw - 1.2, y + dy + 0.1, { color: col, width: mated ? 3 : 1.5, dash: !mated, noHead: true });
      if (mated) D.oval(s, x + cw / 2 - 0.08, y + dy + 0.02, 0.16, 0.16, col, col);
      T(s, mated ? lab + ": mated" : lab + ": open", { x: x + 1.2, y: y + dy - 0.2, w: cw - 2.4, h: 0.24, size: 10, color: col, bold: true, align: "center", margin: 0, space: 0 });
    });
    T(s, [`\`${c.asm}\``, c.open, "16-step wiring trace"], { x: x + 0.2, y: y + 2.2, w: cw - 0.4, h: 1.3, size: 13, margin: 0, space: 5, align: "left", label: "mode text" });
  });
};

const wiring = {
  id: "Wiring", file: "Wiring.lean", lines: 189, part: "A",
  question: "How do we say, precisely, which parts make up an assembly and how they are joined?",
  slides: [
    {
      layout: "split", pw: 5.3,
      title: "Wiring: an assembly is a small program that plugs typed ports together",
      ref: "Wiring.lean L28-70",
      points: [
        "**Question:** how do we say \"this ladder is made of these parts, joined like this\" so a machine can check it?",
        "Every component has **ports**. Each port has a **colour**, its interface type: slide in/out, hinge front/rear, rung socket/end.",
        "Only compatible colours may mate: slide-in with slide-out, hinge-front with hinge-rear, rung socket with rung end.",
        "The type of an assembly lists its **open** (unconnected) ports.",
      ],
      visual: portDiagram,
      analogy:
        "A hardware netlist or SysML internal block diagram. Port colours are like USB-A versus USB-C: the type system refuses to join mismatched plugs.",
      notes:
        "PortColor has six values. `MatesB` is the symmetric table of legal pairs. A component's ports are an ordered list (Comp.ports): a rail has [rungSocket, slide, hinge]; a rung has [rungEnd, rungEnd]; a half-ladder (coarse) has four ports, (slide, hinge) for each of its two rails. Port order matters because the connect/swap/rot operations work on the front of the list.",
    },
    {
      layout: "cards", cols: 3,
      title: "Five generators build every assembly, like a tiny netlist language",
      ref: "Wiring.lean L10-17, L73-79",
      cards: [
        { tag: "GENERATOR", h: "leaf", b: "A primitive component with its ports: rail, rung, or a coarse half-ladder." },
        { tag: "GENERATOR", h: "par   (⊗)", b: "Place two assemblies side by side. Their port lists are concatenated." },
        { tag: "GENERATOR", h: "connect", b: "Mate the first two ports, which must be a legal pair, and hide them from the interface." },
        { tag: "GENERATOR", h: "swap", b: "Exchange the first two ports of the interface." },
        { tag: "GENERATOR", h: "rot", b: "Rotate: move the first port to the end of the list." },
        { tag: "WHY SWAP AND ROT?", h: "Reach any port", b: "Together they generate every reordering, so any pair of ports can be brought to the front and mated.", color: C.orange },
      ],
      bsize: 13,
      analogy:
        "A stack-machine instruction set for wiring: `connect` consumes the top two ports. Lean's type tracks the stack, so ill-wired programs do not compile.",
      notes:
        "These are exactly the constructors of `Asm`. They are the generators of a free coloured operad. Because `connect` only looks at the first two ports, we need `swap` and `rot` to move ports around; that is the same trick as a stack machine's `swap` and `rot` words.",
    },
    {
      layout: "code", codeW: 6.4, codeTitle: "Wiring.lean: the Asm type (abbreviated)",
      title: "In Lean, an assembly's type records its open ports, so bad wiring is a type error",
      ref: "Wiring.lean L73-79",
      code: [
        "inductive Asm : Iface → Type",
        "  | leaf (c : Comp) : Asm c.ports",
        "  | par : Asm i → Asm j → Asm (i ++ j)",
        "  | connect : Mates a b →",
        "      Asm (a :: b :: r) → Asm r",
        "  | swap : Asm (a :: b :: r)",
        "      → Asm (b :: a :: r)",
        "  | rot : Asm (a :: r) → Asm (r ++ [a])",
      ],
      readTitle: "READ IT AS",
      points: [
        "`Asm i` means \"an assembly whose open ports are `i`\". The interface is part of the type.",
        "`connect` demands a proof `Mates a b`. You cannot plug a slide port into a hinge port.",
        "No equations are imposed, so the assembly is pure **syntax**, an abstract syntax tree. Meaning is added later by folds.",
        "Technically this is the **free coloured operad** on the component signature.",
      ],
      psize: 14,
      analogy:
        "A typed expression tree (a GADT in Haskell or Scala, or generics in TypeScript) where `Expr<number>` can never be added to `Expr<string>`.",
      notes:
        "`Iface` is `List PortColor`. In `connect`, the implicit arguments a, b, r are inferred from the sub-assembly's type. The word 'free' means no laws are quotiented out: two assemblies are equal only if they are the same tree. That makes folds (evaluation, BOM, length) easy to define: one equation per constructor.",
    },
    {
      layout: "code", codeW: 6.9, codeTitle: "Wiring.lean: half-ladder from rails + rung",
      title: "A half-ladder is two rails and a rung, wired by a nine-step trace found by search and checked by Lean",
      ref: "Wiring.lean L82-98",
      code: [
        "def ladderPart (x y : PortColor)",
        "    (rail : Asm [.rungSocket, x, y])",
        "    : Asm [x, y, x, y] :=",
        "  let t0 := par (par (leaf .rung) rail) rail",
        "  let t1 := rot t0",
        "  let t2 := connect (by decide) t1",
        "            -- rung end ↔ rail 1 socket",
        "  let t3 := rot t2   -- ... rot, swap, rot,",
        "  ...                --     swap, rot, swap, rot",
        "  let t9 := connect (by decide) t8",
        "            -- rung end ↔ rail 2 socket",
        "  t9",
      ],
      readTitle: "READ IT AS",
      points: [
        "Put a rung and two rails side by side, then reorder ports and mate each rung end to a rail socket.",
        "Generic in the rail, so the **same** trace builds the inner half and the outer half.",
        "The trace was found by breadth-first search over port orders in Python, pasted in, and re-checked by Lean's type checker.",
        "**Search is untrusted; checking is trusted.**",
      ],
      psize: 14,
      analogy:
        "Place-and-route: an untrusted heuristic produces the netlist, and a small, trusted rule checker validates it. Lean's type checker is the checker.",
      notes:
        "Each `let` line gives the type of the intermediate assembly explicitly in the real source (omitted on the slide), so Lean checks every reordering step. The `by decide` proofs establish that the two ports being mated really are a legal pair. Without the search the trace would be tedious to write by hand; without the checker it would be untrustworthy.",
    },
    {
      layout: "custom",
      title: "Three modes reuse the same two halves; the modes differ only in which joints are closed",
      ref: "Wiring.lean L125-185",
      draw: modeDiagram,
      analogy:
        "One bill of materials, three build profiles: like a firmware image compiled with three feature-flag sets that close different interfaces.",
      notes:
        "`Asm.halves` is the two half-ladders side by side with nothing mated. `extensionClosed` mates the slide ports (inner rail to matching outer rail) and leaves the four hinge ports open. `aframeClosed` mates the hinge ports and leaves the slide ports open. `stowedClosed` mates both, so no ports remain open; everything is hidden, which is why the Hidden/Modes modules were needed. Each trace is 16 steps (stowed adds 2 more connects).",
    },
    theoremCards(
      "Depth: wiring types and mating judgments (full signatures)",
      [
        {
          tag: "MATES",
          h: "Mates a b",
          b:
            "`def Mates (a b : PortColor) : Prop := MatesB a b = true` with decidable instance. " +
            "`theorem Mates.symm : Mates a b → Mates b a` by case-split on colours.",
        },
        {
          tag: "ASM",
          h: "Asm indexed by interface",
          b:
            "`inductive Asm : Iface → Type` with `leaf`, `par`, `connect : Mates a b → …`, `swap`, `rot`. " +
            "Each constructor changes the port list in the type — ill-typed connects are compile errors.",
        },
        {
          tag: "TRACE",
          h: "ladderPart",
          b:
            "`def ladderPart (x y : PortColor) (rail : Asm [.rungSocket, x, y]) : Asm [x, y, x, y]` — " +
            "nine `let` steps, each `connect (by decide)` certifying a legal pair.",
        },
        {
          tag: "MODES",
          h: "extension / aframe / stowed",
          b:
            "`extensionClosed`, `aframeClosed`, `stowedClosed` reuse `halves` and close slide vs hinge ports differently; " +
            "open interface is either four hinges, four slides, or `[]`.",
          color: C.orange,
        },
      ],
      "Wiring.lean L40-79, L86-98, L125-185",
      "A typed netlist IR: the port stack in the type is the same idea as phantom types on a connector API.",
      "Stress `connect` carries `Mates` — without it, you could encode illegal colour pairs if Lean allowed it.",
    ),
    proofSketch({
      title: "Depth: search-then-check for ladderPart",
      ref: "Wiring.lean L86-98; Python BFS (repo scripts)",
      code: [
        "def ladderPart (x y : PortColor)",
        "    (rail : Asm [.rungSocket, x, y])",
        "    : Asm [x, y, x, y] :=",
        "  let t0 := par (par (leaf .rung) rail) rail",
        "  -- t1..t9 : rot / swap / connect",
        "  let t9 := connect (by decide) t8",
        "  t9",
      ],
      steps: [
        "Python BFS enumerates port permutations and connect sequences — heuristic, not part of the trusted proof.",
        "Each pasted step names an intermediate `Asm …` type; Lean recomputes that the stack matches after rot/swap.",
        "Every `connect` needs `by decide` on `MatesB` — a finite lookup, kernel-trusted.",
        "If BFS drifted one rot, the next line fails to typecheck: wrong interface in the index.",
      ],
      analogy:
        "Place-and-route output reviewed by DRC: the P&R tool is untrusted; the rule deck is trusted.",
      notes:
        "Facilitators: emphasize *two* trust boundaries — colour mating, and port order. Both are static checks.",
    }),
    counterexample({
      title: "Depth: wiring mistakes the type checker is meant to catch",
      ref: "Wiring.lean L74-79",
      cards: [
        {
          tag: "TYPE",
          h: "connect without Mates",
          b: "Try `connect` on slide vs hinge — goal expects `Mates slideIn hingeFront`, which is not provable. The program does not compile.",
        },
        {
          tag: "ORDER",
          h: "connect wrong front ports",
          b: "Mate two slide-outs first — types may still unify, but behaviour later joins on hidden values that do not exist. Hierarchy/Joint expose the mismatch.",
        },
        {
          tag: "MODE",
          h: "Mate hinges in extension mode",
          b: "Physically wrong profile. Syntax might exist if you wrote a different trace; the *named* mode defs are the reviewed traces.",
        },
      ],
      analogy:
        "USB-C vs Lightning: the plug shape (colour) is the first gate; pin order is the second gate for automated harness tests.",
      notes:
        "Second card is subtle — types do not catch all semantic errors alone; Behaviour + tests on eval do.",
    }),
    rosetta(
      [
        ["Free coloured operad", "`Asm` + no quotients", "AST of a netlist language; equality is syntactic"],
        ["`Iface` index", "Object of port lists", "Phantom type of the open connector list"],
        ["`Mates` proof", "Colour legality", "Typed coupling constraint (DbC at connect time)"],
        ["`par` / `connect`", "⊗ / composition", "Side-by-side placement vs hiding a mated pair"],
      ],
      "Wiring.lean module doc L3-10",
      "Operad vocabulary is optional; 'typed AST' is enough to read the rest of the stack.",
    ),
    leanTour({
      file: "Wiring.lean",
      check: "Asm.extensionClosed",
      edit: "-- delete one connect in ladderPart, or swap two ports in t4",
      breakMsg: "type mismatch on intermediate Asm interface",
      ref: "Wiring.lean L86-98; L135+",
      notes: "Also try `#check Asm.stowedClosed` — shows empty interface when all ports closed.",
    }),
    exercises({
      paper: [
        "For extension mode, list which port colours are mated and which four remain open. Repeat for A-frame and stowed.",
        "Why are `swap` and `rot` generators instead of extra primitives? (Hint: how many permutations of n ports?)",
      ],
      lean: [
        "Change one `by decide` in `ladderPart` to mate the wrong colour; capture the error message.",
        "`#print Asm.extensionClosed` or hover its type — read off the open interface list.",
      ],
      ref: "Wiring.lean",
    }),
  ],
  openEdge: "Syntax only — no behavioural meaning here; `Asm.eval` and mode-specific requirements arrive in Behaviour and later parts. BFS trace is external; only Lean types are trusted.",
};

// ------------------------------------------------------------------- Behaviour
const behaviour = {
  id: "Behaviour", file: "Behaviour.lean", lines: 107, part: "A",
  question: "What does an assembly do, and how do requirements and designs share one algebra?",
  slides: [
    {
      layout: "split", pw: 5.3,
      title: "Behaviour: a spec is the set of port-value tuples a box allows",
      ref: "Behaviour.lean L26-55",
      points: [
        "**Question:** what does an assembly *do*, and what does a requirement on it *mean*?",
        "Ports carry numbers: millimetres on slide ports, degrees on hinge ports. Rung ports carry a pair (pin hole, hinge position).",
        "A **Spec** is a `Set` of value tuples: the readings the box may show.",
        "The same type is a **requirement** (what is allowed) or a **design behaviour** (what the box really does). An `Assign` gives every leaf its spec.",
      ],
      visual: (s, vb, D) =>
        D.code(s, [
          "(slide₁, hinge₁, slide₂, hinge₂)",
          "─────────────────────────────────",
          "(2400,    2,    2400,    2)   hole 0",
          "(2100,    2,    2100,    2)   hole 1",
          "(1800,    2,    1800,    2)   hole 2",
          "(1500,    2,    1500,    2)   hole 3",
          "(1200,    2,    1200,    2)   hole 4",
          "( 900,    2,    900,     2)   hole 5",
        ], vb.x, vb.y + 0.1, vb.w, 2.85, { title: "innerHalf behaviour, extended mode (design D0)", size: 12.5 }),
      analogy:
        "A spec is a table of allowed rows, a constraint set. A design's behaviour is the table of rows it can actually produce.",
      notes:
        "This is the key modelling choice: a 'spec' and a 'design behaviour' are the same kind of object, a relation on port values. A requirement is a big (permissive) set; a design is a small (specific) set; satisfaction is inclusion (next module). The table is the inner half in extended mode for the concrete design D0: both rails sit at the same pin hole k, so both slide ports read 2400 - 300k, and the hinge reads the folded angle 2.",
    },
    {
      layout: "mapping",
      title: "Wiring acts on specs like SQL: par is a cross join, connect is a join that drops the column",
      ref: "Behaviour.lean L52-66",
      head: ["Wiring operation", "What it does to a table of allowed rows", "SQL twin"],
      colW: [2.4, 5.8, 3.93],
      size: 13.5,
      monoFirst: true,
      rows: [
        ["leaf", "The table you assigned to the component", "A base table"],
        ["par", "All pairs: one row from each table, side by side", "`CROSS JOIN`"],
        ["connect", "Keep rows where the two mated columns agree, then **forget** that shared column", "`JOIN ... ON a = b`, then `SELECT` without the column"],
        ["swap / rot", "Reorder the columns; rows are unchanged", "Column permutation"],
      ],
      note: "The dropped column is exactly the value shared by a mated joint. It is hidden from the interface, which is why `Hidden.lean` needs a tap (Part F).",
      notes:
        "`Spec.par S T` is {v | first half in S and second half in T}. `Spec.connect S` is {v | exists x y, Agree a b x y and (x, y, v) in S}: the existential is the 'forget the column' step. `Agree` means equality for each legal colour pair. swap and rot are pure re-indexing, so they are monotone trivially.",
    },
    {
      layout: "code", codeW: 6.5, codeTitle: "Behaviour.lean: the unique fold",
      title: "`Asm.eval` is a fold: replace each wiring node by its relational counterpart",
      ref: "Behaviour.lean L88-95",
      code: [
        "def Asm.eval (A : Assign) : Asm i → Spec i",
        "  | .leaf c      => A c",
        "  | .par s t     =>",
        "      Spec.par (s.eval A) (t.eval A)",
        "  | .connect _ s => Spec.connect (s.eval A)",
        "  | .swap s      => Spec.swap (s.eval A)",
        "  | .rot s       => Spec.rot (s.eval A)",
        "",
        "-- Agree: what \"mated\" means",
        "-- (equal values) for each legal pair",
      ],
      readTitle: "READ IT AS",
      points: [
        "Recursion over the syntax tree: one equation per generator. A textbook **fold** (catamorphism).",
        "`Assign` supplies the leaf behaviours. Change the `Assign` and you evaluate a **requirement** instead of a **design**.",
        "Because `Asm` is free, this is the *only* sensible way to interpret it (made precise in `Algebra.lean`).",
      ],
      psize: 14,
      analogy:
        "A tree-walking interpreter: the AST is `Asm`, the environment is `Assign`, the result type is `Spec`. One interpreter, two environments: spec and implementation.",
      notes:
        "Show the five equations and map each to a SQL operation from the previous slide. The point to stress: the evaluator is not special code; it is forced by the shape of the syntax. Swapping the leaf assignment from requirement-leaves to design-leaves is how the whole model can talk about both with the same machinery.",
    },
    {
      layout: "split", pw: 5.4,
      title: "Monotonicity: tighten any part and the whole can only get tighter",
      ref: "Behaviour.lean L67-104",
      points: [
        "`par_mono`, `connect_mono`, `swap_mono`, `rot_mono`: each wiring operation preserves \"≤\" (set inclusion).",
        "`eval_mono` lifts them by induction over the assembly: leafwise refinement implies refinement of the whole.",
        "This single lemma makes verification **compositional**: check each part against a contract, then check the contracts against the requirement.",
      ],
      visual: (s, vb, D) => {
        D.nested(s, vb.x, vb.y + 0.0, 2.6, 1.9, "inner-half contract", "inner design", C.blue, { size: 11 });
        D.nested(s, vb.x, vb.y + 2.1, 2.6, 1.9, "outer-half contract", "outer design", C.teal, { size: 11 });
        D.nested(s, vb.x + 3.25, vb.y + 0.7, 3.15, 2.6, "whole requirement", "whole design", C.orange, { size: 12 });
        D.arrow(s, vb.x + 2.7, vb.y + 2.0, vb.x + 3.2, vb.y + 2.0, { color: C.muted, width: 2.5 });
        T(s, "wire them", { x: vb.x + 2.55, y: vb.y + 1.55, w: 0.8, h: 0.3, size: 10.5, italic: true, color: C.muted, align: "center", margin: 0, space: 0 });
      },
      analogy:
        "Liskov substitution for systems: swap in any component at least as strict as its contract and the system-level guarantee still holds.",
      notes:
        "Smaller set means a stricter (more constrained) behaviour. The picture: if each design is inside its contract, then the wired-up design is inside the wired-up contract. 'Contracts compose to the requirement' is the next module. The proof of eval_mono is five lines by structural induction.",
    },
    {
      layout: "split", pw: 4.9,
      title: "Worked example: `connect` on the two halves keeps 6 of 36 pairs, those whose overlaps agree",
      ref: "Behaviour.lean L56-60; Wiring.lean L135-153",
      points: [
        "In extension mode, each half offers six behaviours, one per pin hole (overlap 2400 ... 900 mm).",
        "`par` pairs them up: 6 × 6 = **36** combinations.",
        "`connect` mates inner-slide to outer-slide, so only equal overlaps survive: **6** pairs remain.",
        "The shared overlap is then hidden. The closed assembly shows only the open hinge ports.",
      ],
      visual: (s, vb, D) => {
        const vals = [2400, 2100, 1800, 1500, 1200, 900];
        T(s, "inner half", { x: vb.x + 0.2, y: vb.y, w: 1.6, h: 0.3, size: 12, bold: true, color: C.blue, align: "center", margin: 0, space: 0 });
        T(s, "outer half", { x: vb.x + vb.w - 1.8, y: vb.y, w: 1.6, h: 0.3, size: 12, bold: true, color: C.teal, align: "center", margin: 0, space: 0 });
        vals.forEach((v, i) => {
          const y = vb.y + 0.45 + i * 0.55;
          D.pill(s, vb.x + 0.2, y, 1.6, 0.4, v + " mm", C.blue, C.white, 12);
          D.pill(s, vb.x + vb.w - 1.8, y, 1.6, 0.4, v + " mm", C.teal, C.white, 12);
          D.arrow(s, vb.x + 1.85, y + 0.2, vb.x + vb.w - 1.85, y + 0.2, { color: C.green, width: 2, noHead: true });
        });
        D.arrow(s, vb.x + 1.85, vb.y + 0.65, vb.x + vb.w - 1.85, vb.y + 1.2 + 0.2, { color: C.red, width: 1.5, dash: true, noHead: true });
        T(s, "mismatch (2400 vs 2100): rejected", { x: vb.x + 1.95, y: vb.y + 3.8, w: vb.w - 3.9, h: 0.3, size: 11, italic: true, color: C.red, align: "center", margin: 0, space: 0 });
      },
      analogy:
        "A join on a foreign key: of all pairs of rows only the ones with matching keys survive, and the key column is then projected away.",
      notes:
        "Pedagogical simplification: in reality each half has two slide ports (one per rail) and the rung already forces both rails of a half to agree, so a half's behaviour has one free overlap value. The 36 versus 6 count assumes the six distinct overlap values of D0. The `Hidden` module makes the hidden shared overlap observable.",
    },
    theoremCards(
      "Depth: Spec algebra and eval_mono (full statements)",
      [
        {
          tag: "SPEC",
          h: "Spec i",
          b: "`abbrev Spec (i : Iface) := Set (Vals i)` — a requirement and a design behaviour use the same carrier.",
        },
        {
          tag: "OPS",
          h: "par / connect / swap / rot",
          b:
            "`Spec.par`, `Spec.connect` (existential over agreeing mates), `Spec.swap`, `Spec.rot` — " +
            "each defined set-theoretically on `Vals`.",
        },
        {
          tag: "FOLD",
          h: "Asm.eval",
          b:
            "`def Asm.eval (A : Assign) : {i} → Asm i → Spec i` — one clause per wiring constructor; `Assign` supplies leaf tables.",
        },
        {
          tag: "MONO",
          h: "Asm.eval_mono",
          b:
            "`theorem Asm.eval_mono (h : ∀ c, A c ≤ B c) (t : Asm i) : t.eval A ≤ t.eval B` — " +
            "induction on `t` using `par_mono`, `connect_mono`, `swap_mono`, `rot_mono`.",
          color: C.green,
        },
      ],
      "Behaviour.lean L52-105",
      "Relational algebra + catamorphism: change leaf tables, same interpreter.",
      "Call out MONO: this is the engine for compositional verification in Requirement.",
    ),
    proofSketch({
      title: "Depth: what Lean checks in eval_mono",
      ref: "Behaviour.lean L98-105",
      code: [
        "theorem Asm.eval_mono ... (t : Asm i) :",
        "    t.eval A ≤ t.eval B := by",
        "  induction t with",
        "  | leaf c => exact h c",
        "  | par s t ihs iht =>",
        "      exact Spec.par_mono ihs iht",
        "  | connect _ s ih =>",
        "      exact Spec.connect_mono ih",
        "  | swap s ih => exact Spec.swap_mono ih",
        "  | rot s ih => exact Spec.rot_mono ih",
      ],
      steps: [
        "Goal: set inclusion on behaviours — every tuple the looser assignment allows, the tighter still allows.",
        "Leaf: hypothesis `h c`. Each combinator: induction hypothesis passed to the matching Spec.*_mono lemma.",
        "connect case: shrinking the table before forgetting a column can only shrink the projection.",
        "No case for illegal syntax — `Asm` induction covers exactly the five generators.",
      ],
      analogy:
        "Structural recursion on an AST with one lemma per node kind — the proof script mirrors the interpreter.",
      notes:
        "Audience does not need to read `induction` — say 'Lean walks the same tree eval walks'.",
    }),
    counterexample({
      title: "Depth: monotone operations still permit empty traps",
      ref: "Behaviour.lean L59-60 (connect existential)",
      cards: [
        {
          tag: "EMPTY",
          h: "Contradictory connect",
          b: "Inner allows only 2400 mm, outer only 2100 mm. `par` has 36 pairs; `connect` yields **empty** set — not an error, a refined spec.",
        },
        {
          tag: "NON-MONO?",
          h: "Widening a leaf",
          b: "If you broke `connect_mono`, a stricter part could enlarge the assembly — eval_mono would fail to prove Requirement.of_leaves.",
        },
        {
          tag: "REQUIREMENT",
          h: "Empty ⊆ anything",
          b: "Satisfaction is still vacuous for empty design — Realisable guard in Requirement.lean is the CI gate.",
        },
      ],
      analogy:
        "SQL INNER JOIN on mismatched keys: empty result set is valid data, not a type error — downstream must handle vacuity.",
      notes:
        "Link to Requirement depth: eval_mono is necessary but not sufficient for meaningful verification.",
    }),
    rosetta(
      [
        ["`Spec`", "Set of rows", "Allowed I/O relation / contract table"],
        ["`Asm.eval`", "Catamorphism / fold", "Interpreter: syntax → semantics"],
        ["`≤` on Spec", "Set inclusion", "Stricter contract = fewer allowed rows"],
        ["`connect`", "Join + project", "Mate columns, drop from interface"],
      ],
      "Behaviour.lean L88-95; Algebra.lean (later)",
      "Catamorphism is the Rosetta label; 'fold over the wiring AST' is enough.",
    ),
    leanTour({
      file: "Behaviour.lean",
      check: "Asm.eval_mono",
      edit: "-- in Spec.connect_mono, weaken hypothesis direction (deliberate typo)",
      breakMsg: "eval_mono case connect fails",
      ref: "Behaviour.lean L72-74, L98-105",
    }),
    exercises({
      paper: [
        "Six inner overlaps × six outer — draw how many survive `connect` on slide. Where does Agree appear?",
        "Give a leafwise refinement example: shrink one rail's table. Which theorem promises the assembly shrinks?",
      ],
      lean: [
        "Read `Spec.connect_mono` statement and match it to the SQL analogy on the overview slide.",
        "Optional: trace `eval` on a tiny hand-built `par` of two leaf terms.",
      ],
      ref: "Behaviour.lean",
    }),
  ],
  openEdge: "Defines meaning of wiring via `eval` and monotonicity; satisfaction, allocation, and Realisable are Requirement.lean; hidden observables are Part F.",
};

// ------------------------------------------------------------------- Requirement
const requirement = {
  id: "Requirement", file: "Requirement.lean", lines: 38, part: "A",
  question: "When does a design meet a requirement, and how does that compose?",
  slides: [
    {
      layout: "split", pw: 5.4,
      title: "Satisfaction: a design meets a requirement when everything it can do is allowed",
      ref: "Requirement.lean L17-34",
      points: [
        "`Satisfies design t R` is defined as `eval design t ≤ R`: the design's behaviours are a subset of the requirement.",
        "This is the primary arrow of the whole model: **design → spec**.",
        "Requirements are ordered by implication (stronger ≤ weaker). Sets form a Heyting algebra, so \"and\", \"or\", \"implies\" come for free.",
        "`Satisfies.mono`: weakening a requirement preserves satisfaction.",
      ],
      visual: (s, vb, D) => {
        D.nested(s, vb.x, vb.y, vb.w, 3.3, "requirement R: every allowed behaviour", "design behaviours", C.blue, { size: 13 });
        D.oval(s, vb.x + vb.w - 1.6, vb.y + 3.55, 0.28, 0.28, C.red, C.red);
        T(s, "a behaviour outside R is a counterexample", { x: vb.x + 0.2, y: vb.y + 3.5, w: vb.w - 2.0, h: 0.4, size: 12, italic: true, color: C.red, align: "right", margin: 0, space: 0, valign: "middle" });
      },
      analogy:
        "An acceptance envelope: the test asserts that every observed behaviour falls inside it. A stricter spec is a smaller envelope.",
      notes:
        "Satisfaction is universal: for all behaviours of the design, the behaviour is allowed. That is why a counterexample (one behaviour outside R) refutes it. The definition is one line; the power comes from monotonicity of eval, which gives compositional satisfaction on the third slide.",
    },
    {
      layout: "compare",
      title: "`Realisable` guards against the empty design, which would satisfy every requirement",
      ref: "Requirement.lean L19-21",
      left: {
        h: "The trap: vacuous truth",
        color: C.red,
        pts: [
          "A design with **no** behaviours is a subset of every requirement, so it \"passes\" trivially.",
          "An over-constrained design that nobody could ever build looks perfect.",
          "The same bug is a test suite that runs zero tests and reports green.",
        ],
      },
      right: {
        h: "The guard: non-vacuity",
        color: C.green,
        pts: [
          "`Realisable design t` says `(eval design t).Nonempty`: at least one behaviour exists.",
          "`D0_realisable` proves this for the concrete ladder in all three modes.",
          "Later it turns out to be the capability of \"anything\" (`Capability.lean`).",
        ],
      },
      mid: "→",
      analogy:
        "A CI coverage gate that fails the build when zero tests executed: green is only meaningful if something actually ran.",
      notes:
        "This is a classic formal-methods pitfall. Whenever we prove satisfaction we usually also prove realisability for the same assembly (see `Conv.realisable_*`). Mention the empty spec of a contradictory requirement list as a real-world example.",
    },
    {
      layout: "code", codeW: 6.5, codeTitle: "Requirement.lean: compositional satisfaction",
      title: "Compositional satisfaction: allocate a contract to each part, then check parts and sum separately",
      ref: "Requirement.lean L23-30",
      code: [
        "theorem Satisfies.of_leaves",
        "    {design spec : Assign}",
        "    (hparts : ∀ c, design c ≤ spec c)",
        "    (hwhole : Satisfies spec t R) :",
        "    Satisfies design t R :=",
        "  le_trans (Asm.eval_mono hparts t) hwhole",
      ],
      readTitle: "READ IT AS",
      points: [
        "Two small obligations replace one big one.",
        "`hparts`: each real part meets its contract. Checked per component, by its supplier.",
        "`hwhole`: the contracts, wired together, meet the requirement. Checked once, before any part exists.",
        "The proof is one line: `eval_mono`, then transitivity of ≤.",
      ],
      psize: 14,
      analogy:
        "System-level flow-down: allocate subsystem specs from the system requirement, let each supplier verify theirs, and the system verification follows.",
      notes:
        "This is assume-guarantee / design-by-contract at the level of whole assemblies. In Slide.lean `hwhole` is `contracts_meet_req` and `hparts` is `parts_meet_contracts`. Make the point that allocation (choosing `spec`) is a design decision, not forced; the Galois module explains when a best choice exists.",
    },
    {
      layout: "cards", cols: 3,
      title: "Which arrows are structure and which are choices? The model records the decisions",
      ref: "Requirement.lean L8-11; README decisions 9-10",
      cards: [
        { tag: "STRUCTURE", h: "Design → Spec", b: "A genuine arrow: `Satisfies` says whether a design meets a requirement, and it composes. Checked by proof.", color: C.green },
        { tag: "CHOICE", h: "Spec → Design", b: "Allocation of requirements to parts is a **many-to-many relation**, not a function. Many designs meet a spec; one design meets many specs.", color: C.orange },
        { tag: "ONLY WHERE THEY EXIST", h: "Adjoints", b: "A best design for a spec (a left adjoint) is used only where one provably exists. `Galois.lean` shows where, and where not.", color: C.blue },
      ],
      analogy:
        "A requirements traceability matrix: allocation is a human, many-to-many decision. Verification, the test result, is the part that behaves like a function.",
      notes:
        "This slide records the settled design decisions from the project's design interview. Category theorists will ask why allocation is not a functor: because there is no canonical way to pick a design for a requirement. The 'primary arrow' framing keeps the model honest.",
    },
    theoremCards(
      "Depth: satisfaction lemmas (full statements)",
      [
        {
          tag: "DEF",
          h: "Satisfies",
          b:
            "`def Satisfies (design : Assign) (t : Asm i) (R : Spec i) : Prop := t.eval design ≤ R` — " +
            "universal over rows: every realised behaviour is allowed.",
        },
        {
          tag: "COMPOSE",
          h: "Satisfies.of_leaves",
          b:
            "`theorem Satisfies.of_leaves (hparts : ∀ c, design c ≤ spec c) (hwhole : Satisfies spec t R) : " +
            "Satisfies design t R := le_trans (Asm.eval_mono hparts t) hwhole`.",
        },
        {
          tag: "WEAKEN",
          h: "Satisfies.mono",
          b:
            "`theorem Satisfies.mono (h : Satisfies design t R) (hR : R ≤ R') : Satisfies design t R' := " +
            "le_trans h hR` — stronger requirement (smaller set) is harder; weakening R' helps.",
        },
        {
          tag: "GUARD",
          h: "Realisable",
          b:
            "`def Realisable (design : Assign) (t : Asm i) := (t.eval design).Nonempty` — " +
            "excludes empty-behaviour designs that satisfy every R.",
          color: C.orange,
        },
      ],
      "Requirement.lean L17-36",
      "Design-by-contract at assembly level: parts + whole obligations.",
      "Read of_leaves as assume-guarantee: suppliers prove hparts, integrator proves hwhole.",
    ),
    proofSketch({
      title: "Depth: of_leaves — one line Lean checks",
      ref: "Requirement.lean L28-31",
      code: [
        "theorem Satisfies.of_leaves ... :",
        "    Satisfies design t R :=",
        "  le_trans (Asm.eval_mono hparts t) hwhole",
      ],
      steps: [
        "Unfold `Satisfies`: need `t.eval design ≤ R`.",
        "`eval_mono hparts t` gives `t.eval design ≤ t.eval spec` from leafwise refinements.",
        "`hwhole` is exactly `t.eval spec ≤ R`.",
        "`le_trans` chains inclusions — the same transitivity as subtyping chains in Kinds.",
      ],
      analogy:
        "Subsystem tests + system test: local pass + contract pass implies end-to-end pass.",
      notes:
        "Allocation of `spec` is not in this theorem — choosing contracts is engineering work; Galois module discusses optimality.",
    }),
    counterexample({
      title: "Depth: vacuous satisfaction and weakening traps",
      ref: "Requirement.lean L19-23",
      cards: [
        {
          tag: "VACUOUS",
          h: "Empty eval",
          b: "`t.eval design = ∅` ⇒ `Satisfies design t R` for any R. Realisable is false — the right negative test.",
        },
        {
          tag: "MONO",
          h: "Strengthen requirement",
          b: "If `R' ≤ R` (stricter), satisfaction against `R` does **not** imply `R'`. You need a new proof or smaller design.",
        },
        {
          tag: "PARTS",
          h: "Bad hparts",
          b: "One leaf violates its contract — `eval_mono` still fires but the chain breaks at that leaf's inclusion. Counterexample row lives in that component's table.",
        },
      ],
      analogy:
        "Green CI with zero tests; or passing smoke tests while unit tests were skipped — guards exist for a reason.",
      notes:
        "Pair with Behaviour depth empty-connect example: physics can make eval empty before Requirement is even stated.",
    }),
    proofSketch({
      title: "Depth: Satisfies.mono (weakening requirements)",
      ref: "Requirement.lean L34-36",
      steps: [
        "`Satisfies design t R` means `eval design t ⊆ R`.",
        "`R ≤ R'` means `R ⊆ R'` in the set order (R is stronger, hence smaller).",
        "Chain: `eval ⊆ R ⊆ R'` ⇒ `eval ⊆ R'`.",
        "Used when requirements are loosened for a milestone while reusing the same design proof.",
      ],
      analogy:
        "Accepting a wider SLA envelope without re-running every subsystem test — monotonicity of the spec order.",
      notes:
        "Contrast with strengthening: there is no free `Satisfies.mono` in the opposite direction.",
    }),
    leanTour({
      file: "Requirement.lean",
      check: "Satisfies.of_leaves",
      edit: "-- replace `le_trans` with `hwhole` alone (comment out eval_mono step)",
      breakMsg: "goal not solved; composition missing",
      ref: "Requirement.lean L28-36",
    }),
    exercises({
      paper: [
        "Write hparts / hwhole obligations for a two-leaf `par` assembly. Where would you allocate spec?",
        "Give an example design that satisfies R but is not Realisable. Why is that a failure mode?",
      ],
      lean: [
        "`#check Satisfies.mono` — instantiate `R` and `R'` verbally.",
        "Find `D0_realisable` (Conv or Design) and state which guard it discharges.",
      ],
      ref: "Requirement.lean; Conv.lean realisable examples",
    }),
  ],
  openEdge: "Fixes satisfaction and compositional proof; contract allocation and adjoints stay open in Galois/README — not unique functor from spec to design.",
};

module.exports = { modules: [kinds, wiring, behaviour, requirement] };
