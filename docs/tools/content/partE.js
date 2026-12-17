// Part E: Process (Algebra, Process, ProcessCat) -- 12 slides.
const { F, T } = require("../lib");
const { rosetta, leanTour, exercises, theoremCards, proofSketch, counterexample, C } = require("./deepCommon");

const lbl = (s, str, x, y, w, h, o = {}) =>
  T(s, str, { x, y, w, h, size: o.size || 11.5, color: o.color || C.muted, bold: !!o.bold, italic: !!o.italic, align: o.align || "center", valign: o.valign || "top", margin: 0, space: 0 });

const algebraDepth = [
  theoremCards(
    "Headline theorems: one interpreter interface and the universal property",
    [
      { tag: "INTERFACE", h: "`WAlg`", b: "Carrier indexed by interface; `leaf`, `par`, `connect`, `swap`, `rot` — the contract every fold must implement.", color: C.gold },
      { tag: "FOLD", h: "`Asm.fold`", b: "Catamorphism: one clause per syntax constructor, types force wiring discipline.", color: C.blue },
      { tag: "UNIQUE", h: "`WAlg.Hom.eq_fold`", b: "Any homomorphism out of `freeAlg` equals `fold A` on every tree — interpretation is unique.", color: C.green },
      { tag: "COMMUTE", h: "`map_fold`", b: "Post-compose with homomorphism `f` commutes with folding: refactor-safe conversion between algebras.", color: C.purple },
    ],
    "Algebra.lean L15-83",
    "Visitor interface + single `accept` traversal; refactor proofs once, reuse on spec/BOM/length.",
    "`eq_fold` / `map_fold` are the lemmas ProcessCat uses for `bom_eq_fold` and `totalLen_bom`."
  ),
  proofSketch({
    title: "Proof sketch: `eq_fold` — homomorphism equations induct on the tree",
    ref: "Algebra.lean L65-83",
    steps: [
      "Goal: homomorphism `h : freeAlg ⟶ A` agrees with `fold A` on all assemblies.",
      "Induct on `Asm`: each case rewrites using `map_leaf`, `map_par`, etc. — the homomorphism laws.",
      "Base `leaf`: both sides apply `h` to the generator; definitionally `fold A (.leaf c)`.",
      "Inductive steps: IH for children, then one `map_*` equation pushes `h` through the constructor.",
    ],
    analogy: "Proving two JSON serializers agree by structural recursion — same cases, same field laws.",
    notes: "Do not read tactics; the audience only needs 'induction on syntax, one law per node'.",
  }),
  rosetta(
    [
      ["`WAlg`", "Algebra over coloured operad", "Visitor / tagless-final: one method per node, result type indexed by ports"],
      ["`freeAlg`", "Initial / free algebra", "AST stored as itself — `fold freeAlg` is identity"],
      ["`WAlg.Hom`", "Algebra homomorphism", "Structure-preserving map between interpreters; `map_par` etc."],
      ["`eq_fold`", "Universal property of initial algebra", "Any interpretation is uniquely `fold`"],
    ],
    "Algebra.lean L24-83",
    "CT column is optional; the right column is how working engineers should read the file."
  ),
  counterexample({
    title: "Failed interpreter: `par` that drops a branch breaks `map_fold`",
    ref: "Algebra.lean L76-83; ProcessCat bomAlg",
    cards: [
      { tag: "BUG", h: "Lazy `par`", b: "If `par` returned only the left BOM, `map_fold` would fail on `.par` nodes — homomorphism law violated.", color: C.red },
      { tag: "CORRECT", h: "`bomAlg.par`", b: "Multiset sum `s + t` keeps all leaves; wiring nodes leave BOM unchanged.", color: C.green },
      { tag: "TEST", h: "Compile-time", b: "Wrong `map_par` proof obligation does not close — you cannot silently ship a broken visitor.", color: C.blue },
    ],
    analogy: "Aggregate reducer that forgot to merge one child branch — property tests on `par` catch it immediately.",
    notes: "Link to Process.bom_expand: expansion is functorial because BOM is a homomorphism.",
  }),
  leanTour({
    file: "Algebra.lean",
    check: "WAlg.Hom.map_fold",
    edit: "-- break a map_par case in totalLenHom (ProcessCat) to see map_fold fail",
    breakMsg: "map_par proof does not unify",
    ref: "Algebra.lean L76-83",
  }),
  exercises({
    paper: [
      "Draw the commuting square for `map_fold` with `bomAlg` and `lenAlg` (labels only, no Lean).",
      "Why must `Carrier` be indexed by `Iface` instead of a single type?",
    ],
    lean: [
      "`#check WAlg.Hom.eq_fold` — what is `freeAlg`?",
      "Fold a tiny hand-built `Asm` with `bomAlg` and with `lenAlg`; compare results.",
    ],
    ref: "Algebra.lean",
  }),
];

// ------------------------------------------------------------------- Algebra
const algebra = {
  id: "Algebra", file: "Algebra.lean", lines: 85, part: "E",
  openEdge: "`WAlg`/`fold` for Behaviour.eval, Process.bom, ProcessCat `lenAlg`",
  question: "What do evaluation, bill of parts and total length have in common, and why is the assembly syntax special?",
  slides: [
    {
      layout: "split", pw: 5.0, visualSide: "right",
      title: "Algebra: one assembly can be read many ways, as a spec, a bill of parts or a length",
      ref: "Algebra.lean L1-22",
      points: [
        "**Question:** we have evaluated assemblies into specs. We are about to evaluate them into parts lists. Is that the same trick?",
        "Yes. Any way of **interpreting** the five generators is an *algebra over the wiring operad* (`WAlg`).",
        "Spec, bill of parts and total length are three instances. Each is a few lines.",
        "The assembly syntax itself is the *free* instance: it interprets every generator as \"build that node\".",
      ],
      visual: (s, vb, D) => {
        D.box(s, vb.x + 1.6, vb.y, 2.6, 0.75, "assembly tree", "`Asm`", { fill: C.goldBg, line: C.gold, size: 13, round: true });
        const cols = [["specAlg", "Spec", C.blue], ["bomAlg", "Stock (parts)", C.teal], ["lenAlg", "ℕ (mm)", C.orange]];
        const w = (vb.w - 0.5) / 3;
        cols.forEach((c, i) => {
          const x = vb.x + i * (w + 0.25);
          D.arrow(s, vb.x + 2.9, vb.y + 0.8, x + w / 2, vb.y + 2.0, { color: c[2], width: 2.2 });
          D.box(s, x, vb.y + 2.05, w, 0.95, c[0], c[1], { fill: C.card, line: c[2], lineW: 2, size: 12, round: true });
        });
        lbl(s, "fold: one interpreter per algebra", vb.x, vb.y + 1.15, 1.9, 0.5, { italic: true, align: "left" });
        lbl(s, "Same tree, three readings. The tree is never changed.", vb.x, vb.y + 3.3, vb.w, 0.3, { italic: true });
      },
      analogy:
        "The Visitor pattern, or a tagless-final interface: one syntax tree, many interpreters (pretty-printer, evaluator, cost estimator).",
      notes:
        "Behaviour.eval is one fold. Process.bom is another. ProcessCat will show that total length is a third. They all have the same shape because they all interpret the same five generators. The algebra module makes this precise.",
    },
    {
      layout: "code", codeW: 6.9, codeTitle: "Algebra.lean: what an interpretation must supply",
      title: "A `WAlg` is a carrier plus one function per generator, the 'interface' every interpreter implements",
      ref: "Algebra.lean L15-22",
      code: [
        "structure WAlg where",
        "  Carrier : Iface → Type",
        "  leaf    : (c : Comp) → Carrier c.ports",
        "  par     : Carrier i → Carrier j",
        "              → Carrier (i ++ j)",
        "  connect : Mates a b",
        "              → Carrier (a :: b :: r)",
        "              → Carrier r",
        "  swap    : Carrier (a :: b :: r)",
        "              → Carrier (b :: a :: r)",
        "  rot     : Carrier (a :: r)",
        "              → Carrier (r ++ [a])",
      ],
      readTitle: "READ IT AS",
      points: [
        "**Carrier**: the type of results, indexed by the interface (the open ports).",
        "**leaf**: say what each primitive component is worth.",
        "**par, connect, swap, rot**: say how results combine. The types force them to respect the wiring.",
        "Examples: `par` is Cartesian product for specs, `+` for parts, `+` for lengths.",
      ],
      analogy:
        "A visitor interface with one method per node type (`visitLeaf`, `visitPar`, ...), where the generic parameter is the result type.",
      notes:
        "Because the carrier is indexed by interfaces, an algebra cannot, for instance, return a length where a spec for the connected assembly was expected. In category terms this is an algebra over a coloured operad; the colours are the port types.",
    },
    {
      layout: "code", codeW: 6.8, codeTitle: "Algebra.lean: fold and the free algebra",
      title: "`Asm.fold` interprets any tree in any algebra, and the free algebra is the tree itself",
      ref: "Algebra.lean L24-39",
      code: [
        "def Asm.fold (A : WAlg) :",
        "    Asm i → A.Carrier i",
        "  | .leaf c      => A.leaf c",
        "  | .par s t     =>",
        "      A.par (s.fold A) (t.fold A)",
        "  | .connect h s => A.connect h (s.fold A)",
        "  | .swap s      => A.swap (s.fold A)",
        "  | .rot s       => A.rot (s.fold A)",
        "",
        "def freeAlg : WAlg where",
        "  Carrier := Asm",
        "  leaf := .leaf   par := .par",
        "  connect := .connect  -- etc.",
      ],
      readTitle: "READ IT AS",
      points: [
        "`fold` is the same shape as `Asm.eval`: recursion over the tree, one equation per node.",
        "In `freeAlg` every generator just **rebuilds the node**. So folding into `freeAlg` returns the original tree.",
        "That is why the syntax is *free*: it has no equations beyond the grammar.",
      ],
      psize: 14,
      analogy:
        "`reduce` (fold) on a list, with the list constructors as the identity interpretation: folding with `cons` and `nil` gives the original list back.",
      notes:
        "Everything is concrete: this is not a general theory of operads, but the statement for the specific syntax in Wiring.lean. Mathlib does not yet have operads in this style, so this is hand-rolled but follows the standard definitions.",
    },
    {
      layout: "split", pw: 5.1,
      title: "Universal property: any structure-preserving map out of the tree is the fold, so conversions commute",
      ref: "Algebra.lean L41-83",
      points: [
        "A **homomorphism** `A → B` is a map that commutes with each generator (`map_par`, `map_connect`, ...).",
        "`eq_fold`: any homomorphism out of the free algebra equals the fold. The interpretation is **unique**.",
        "`map_fold`: for any homomorphism `f : A → B`, converting the result of folding in `A` equals folding in `B`.",
        "Use: compute total length **from the parts list**, or directly with lengths, and get the same answer.",
      ],
      visual: (s, vb, D) => {
        D.box(s, vb.x + 1.9, vb.y + 0.2, 1.8, 0.7, "assembly", "`Asm i`", { fill: C.goldBg, line: C.gold, size: 12, round: true });
        D.box(s, vb.x, vb.y + 2.3, 1.9, 0.7, "result in A", "`fold A`", { fill: C.card, line: C.teal, size: 12, round: true });
        D.box(s, vb.x + vb.w - 1.9, vb.y + 2.3, 1.9, 0.7, "result in B", "`fold B`", { fill: C.card, line: C.orange, size: 12, round: true });
        D.arrow(s, vb.x + 2.2, vb.y + 0.95, vb.x + 1.1, vb.y + 2.25, { color: C.teal, width: 2 });
        D.arrow(s, vb.x + 3.4, vb.y + 0.95, vb.x + vb.w - 1.0, vb.y + 2.25, { color: C.orange, width: 2 });
        D.arrow(s, vb.x + 1.95, vb.y + 2.65, vb.x + vb.w - 1.95, vb.y + 2.65, { color: C.purple, width: 2.5, label: "f (hom)", labelW: 1.2 });
        lbl(s, "Both routes agree: the diagram commutes.", vb.x, vb.y + 3.3, vb.w, 0.3, { italic: true });
      },
      analogy:
        "Refactoring safety: if a conversion respects the structure (map after fold = fold after map), you may convert at either end. `sum(map(len, parts)) = sum(lens)`.",
      notes:
        "This is the universal property of an initial algebra, stated for this syntax. The commuting square is the practical consequence: `totalLenHom.map_fold` in ProcessCat is used to turn a bill-of-parts computation into a length computation without reconstructing the parts.",
    },
  ].concat(algebraDepth),
};

const processDepth = [
  theoremCards(
    "Headline theorems: linear stock, BOM stability, plan covers manifest",
    [
      { tag: "LINEAR", h: "`step_conserves` / `plan_conserves`", b: "Every cut preserves `Stock.totalLen` — multiset accounting, no creation/destruction.", color: C.gold },
      { tag: "BOM", h: "`Asm.bom_expand`", b: "Decomposing leaves does not change the parts multiset if each leaf's `bom` is stable.", color: C.teal },
      { tag: "MANIFEST", h: "`half_bom`", b: "Concrete half-ladder bill: two rails 2400, one rung 400.", color: C.blue },
      { tag: "COVER", h: "`plan_covers_bom`", b: "`Asm.halfIn.bom ≤ finalStock` after `plan_for_half` — manifest ⊆ factory output.", color: C.green },
    ],
    "Process.lean L51-124",
    "Build log must multiset-contain the artefact manifest; total mm conserved like a ledger.",
    "`decomp_bom` / `halves_bom_stable` tie hierarchy to the same manifest."
  ),
  proofSketch({
    title: "Proof sketch: `plan_conserves` — induction on the reflexive-transitive closure",
    ref: "Process.lean L51-62",
    steps: [
      "Each `Step` removes one item, inserts produced part + offcut, lengths sum to the original item length.",
      "`rest` in the multiset is unchanged — tensor with the rest of the factory floor.",
      "`ReflTransGen` chains equalities; total length is invariant along any `Plan`.",
      "Separate lemma: `plan_covers_bom` is position check on multisets after exhibiting `plan_for_half`.",
    ],
    analogy: "Double-entry bookkeeping: every transaction moves value between accounts; the ledger total is constant.",
    notes: "Kerf ignored by design — say it aloud so fabricators do not over-interpret conservation.",
  }),
  proofSketch({
    title: "Proof sketch: `bom_expand` — BOM is unchanged under leaf expansion",
    ref: "Process.lean L84-99",
    steps: [
      "Induct on assembly shape; `par` adds BOMs because `bomAlg.par` is multiset `+`.",
      "`connect`, `swap`, `rot` leave BOM unchanged — wiring does not mint parts.",
      "Hypothesis `∀ c, (σ c).bom = c.bom` for expanded leaves; `decomp_bom` instantiates σ = `Comp.decomp`.",
      "`halves_bom_stable`: coarse half and fine expanded half share the same manifest.",
    ],
    analogy: "Refactoring that splits one class into two files without changing the packaged JAR contents.",
    notes: "This is why `halfIn.bom` matches the fine expansion used in design proofs.",
  }),
  counterexample({
    title: "Failed plan: final stock missing a rail — `plan_covers_bom` does not apply",
    ref: "Process.lean L111-124",
    cards: [
      { tag: "CHEAT", h: "Invent a rail", b: "If the last stock multiset had only one `rail 2400` plus rung, you cannot prove `halfIn.bom ≤ finalStock`.", color: C.red },
      { tag: "CHECK", h: "`plan_covers_bom`", b: "Needs a real `Plan` ending at `finalStock` with both rails and the rung present — `by decide` on multiset inclusion.", color: C.crimson },
      { tag: "CONSERVE", h: "Still linear", b: "A bogus plan might conserve length but fail cover — conservation ≠ correct BOM.", color: C.orange },
    ],
    analogy: "CI produces artefacts with correct byte size hash but wrong filenames — checksum ≠ manifest match.",
    notes: "Contrast `plan_conserves` (necessary) with `plan_covers_bom` (what the design actually needs).",
  }),
  leanTour({
    file: "Process.lean",
    check: "plan_covers_bom",
    edit: "-- change finalStock to drop one rail 2400",
    breakMsg: "decide fails on multiset ≤",
    ref: "Process.lean L111-124",
  }),
  exercises({
    paper: [
      "Walk the three cuts in `plan_for_half` and verify length balance 6450 = 5200 + 1250.",
      "Why is stock a multiset rather than a list?",
    ],
    lean: [
      "`#check half_bom` — compare to `Asm.halfIn.bom`.",
      "State the type of `Plan` in one English sentence.",
    ],
    ref: "Process.lean",
  }),
];

// ------------------------------------------------------------------- Process
const stockBar = (s, D, x, y, scale, parts) => {
  let cx = x;
  parts.forEach(([len, text, col]) => {
    const w = len * scale;
    D.rect(s, cx, y, w - 0.03, 0.55, col, null);
    T(s, text, { x: cx, y, w: w - 0.03, h: 0.55, size: 11, bold: true, color: C.white, align: "center", valign: "middle", margin: 0, space: 0 });
    cx += w;
  });
};

const proc = {
  id: "Process", file: "Process.lean", lines: 126, part: "E",
  openEdge: "`Stock`/`Step`/`Plan`; `half_bom`+`plan_covers_bom` — packaged in ProcessCat `Res`",
  question: "How do we describe turning raw tube into the parts the design needs, and prove nothing is invented?",
  slides: [
    {
      layout: "split", pw: 5.0,
      title: "Process: manufacturing as rewriting a stock of items, where cutting conserves total length",
      ref: "Process.lean L19-33",
      points: [
        "**Question:** what does a plan have to look like for the factory to produce one half-ladder?",
        "An `Item` is a `tube`, `rail`, `rung` or `offcut`, each with a length in mm.",
        "A `Stock` is a **multiset** of items: a bag where duplicates count, order does not.",
        "No item appears from nowhere or disappears. That is what \"non-cartesian\" will mean.",
      ],
      visual: (s, vb, D) => {
        const items = [["tube", 6000, C.slate], ["tube", 450, C.slate], ["rail", 2400, C.blue], ["rung", 400, C.teal], ["offcut", 50, C.gold]];
        lbl(s, "A stock is a bag of items", vb.x, vb.y, vb.w, 0.3, { bold: true, color: C.ink, size: 12.5 });
        const xs = [[0.2, 0.2], [2.3, 0.2], [0.2, 1.7], [2.3, 1.7], [4.3, 1.7]];
        items.forEach((it, i) => {
          const [dx, dy] = xs[i];
          D.box(s, vb.x + dx, vb.y + 0.5 + dy, 1.9, 1.0, it[0], it[1] + " mm", { fill: C.card, line: it[2], lineW: 2, size: 12, round: true });
        });
        lbl(s, "{ tube 6000, tube 450, rail 2400, rung 400, offcut 50 }", vb.x, vb.y + 3.6, vb.w, 0.3, { size: 11, italic: true });
      },
      analogy:
        "Inventory or a Kubernetes resource pool: a bag of counted things. Operations consume items and produce items, never conjuring them.",
      notes:
        "Totals: `Stock.totalLen` sums the lengths. Kerf (the material lost by the saw blade) is ignored: this is a stated simplification. The offcut item is how leftover material remains accountable.",
    },
    {
      layout: "code", codeW: 7.0, codeTitle: "Process.lean: a cut, and a step (abbreviated)",
      title: "A step cuts one piece from one item and returns the rest to stock as an offcut",
      ref: "Process.lean L35-65",
      code: [
        "inductive Cut : Item → ℕ → Item → Prop",
        "  | tubeRail (l a) : a ≤ l →",
        "      Cut (.tube l) a (.rail a)",
        "  | tubeRung (l a) : a ≤ l →",
        "      Cut (.tube l) a (.rung a)",
        "  | offcutRail ... | offcutRung ...",
        "",
        "inductive Step : Stock → Stock → Prop",
        "  | cut (rest : Stock) : Cut x a y →",
        "      s = x ::ₘ rest →",
        "      t = y ::ₘ offcut (x.len - a) ::ₘ rest →",
        "      Step s t",
        "",
        "abbrev Plan := ReflTransGen Step  -- many steps",
      ],
      readTitle: "READ IT AS",
      points: [
        "`Cut x a y`: from item `x` we may take a piece of length `a ≤ x.len`, producing part `y`.",
        "`Step`: the rest of the stock (`rest`) is carried along untouched.",
        "A `Plan` is any finite sequence of steps (the free category on the step graph).",
        "`step_conserves` and `plan_conserves` prove the total length never changes.",
      ],
      psize: 14,
      analogy:
        "A Petri net transition, or a database transaction on a table of rows: remove the input row, insert output rows, leave everything else.",
      notes:
        "`rest` is how a local rewrite (one cut) acts inside the whole stock: the 'tensor with the rest' closure. In ProcessCat this is the whiskering of the monoidal category. Note that offcuts can themselves be cut: `offcutRail`, `offcutRung`.",
    },
    {
      layout: "custom",
      title: "A concrete plan: three cuts turn two tubes into a half-ladder's parts, with 1,250 mm of waste",
      ref: "Process.lean L101-120",
      draw: (s, b, D) => {
        const left = b.x + 0.1, bx0 = left + 1.8, sc = 6.9 / 6000, sc2 = 0.005;
        const row = (y, label, parts, k) => {
          lbl(s, label, left, y, 1.7, 0.55, { align: "left", valign: "middle", bold: true, color: C.ink, size: 12.5 });
          stockBar(s, D, bx0, y, k || sc, parts);
        };
        row(b.y + 0.05, "raw stock", [[6000, "tube 6000", C.slate]]);
        row(b.y + 0.8, "cut 1", [[2400, "rail 2400", C.blue], [3600, "offcut 3600", C.gold]]);
        row(b.y + 1.55, "cut 2", [[2400, "rail 2400", C.blue], [2400, "rail 2400", C.blue], [1200, "offcut 1200", C.gold]]);
        row(b.y + 2.55, "second tube", [[450, "tube 450", C.slate]], sc2);
        row(b.y + 3.3, "cut 3", [[400, "rung 400", C.teal], [50, "", C.gold]], sc2);
        lbl(s, "offcut 50", bx0 + 450 * sc2 + 0.15, b.y + 3.3, 1.2, 0.55, { align: "left", valign: "middle", size: 12 });
        lbl(s, "(second tube drawn at larger scale)", bx0 + 450 * sc2 + 0.2, b.y + 2.55, 3.5, 0.55, { align: "left", valign: "middle", italic: true, size: 11 });
        const bx = b.x + 9.1, by = b.y + 0.05;
        D.rect(s, bx, by, 3.0, 2.9, C.card, C.line);
        T(s, "Length balance", { x: bx + 0.15, y: by + 0.1, w: 2.7, h: 0.35, size: 13, bold: true, color: C.gold, margin: 0, space: 0 });
        T(s, ["raw stock: **6450** mm", "parts: 2400 + 2400 + 400 = **5200**", "waste: 1200 + 50 = **1250**", "5200 + 1250 = 6450 ✓"], { x: bx + 0.15, y: by + 0.55, w: 2.75, h: 2.4, size: 13, margin: 0, space: 8, label: "balance" });
        T(s, ["`plan_for_half` proves the three steps are legal.", "`plan_covers_bom`: the parts list is contained in the final stock (`decide`)."], { x: bx + 0.0, y: by + 3.0, w: 3.0, h: 1.8, size: 12.5, bullet: true, space: 6, label: "plan.points" });
      },
      analogy:
        "A cutting list for a sawmill: every board is accounted for, and the leftover is recorded rather than ignored.",
      notes:
        "The three steps: (1) from the 6000 mm tube cut a 2400 mm rail, leaving a 3600 mm offcut; (2) cut a second 2400 mm rail from that offcut, leaving 1200 mm; (3) from the 450 mm tube cut a 400 mm rung, leaving a 50 mm offcut. The final stock is rung 400, offcut 50, two rails 2400, offcut 1200. Each Step is built with `by decide` side conditions.",
    },
    {
      layout: "cards", cols: 3,
      title: "Three results link the design to the factory: conservation, parts list, and cover",
      ref: "Process.lean L62-124",
      cards: [
        { tag: "CONSERVATION", h: "Plans never change total length", b: "`plan_conserves`: by induction on the plan, each step's pieces add up to the item it came from. Linear-resource accounting.", color: C.gold },
        { tag: "BILL OF PARTS", h: "`Asm.bom` is a fold over the assembly", b: "A leaf has a parts list; `par` adds lists; `connect`, `swap`, `rot` do not change it. `bom_expand` says decomposition keeps it the same.", color: C.gold },
        { tag: "PLAN COVERS BOM", h: "`plan_covers_bom`", b: "The plan's final stock contains every part of the half's bill. Whatever else is there is offcut: `halfIn.bom ≤ finalStock`.", color: C.green },
      ],
      analogy:
        "Build-system traceability: the artefact manifest (BOM) is derived from the source tree, and the build log must produce a superset of it.",
      notes:
        "This is design to process: the design side fixes what parts are needed (BOM, a fold of the assembly); the process side must produce at least that. 'At least' because there are also offcuts. The `decomp_bom` lemma shows the half's fine decomposition has the same parts list as the coarse half, so the BOM is stable across hierarchy levels.",
    },
  ].concat(processDepth),
};

const processcatDepth = [
  theoremCards(
    "Headline theorems: folds coincide; length is functorial; half-ladder plan is a morphism",
    [
      { tag: "FOLD", h: "`Asm.bom_eq_fold`", b: "Hand-written `Asm.bom` equals `fold bomAlg` — same trick as `eval_eq_fold`.", color: C.gold },
      { tag: "HOM", h: "`Asm.totalLen_bom`", b: "`t.bom.totalLen = t.fold lenAlg` via `totalLenHom.map_fold`.", color: C.orange },
      { tag: "FUNCTOR", h: "`lenFunctor`", b: "Maps `Res` to lengths; morphisms are equalities from `plan_conserves`; monoidal on `⊗`.", color: C.blue },
      { tag: "FACTORY", h: "`half_plan_morphism`", b: "`∃` arrow `rawStock → halfIn.bom ⊗ waste`; `half_length_balance` reads totals.", color: C.green },
    ],
    "ProcessCat.lean L59-179",
    "Same AST, three interpreters; conservation packaged as functoriality to a one-object numeric category.",
    "Names line up with the overview ProcessCat slide — this is the formal backup."
  ),
  proofSketch({
    title: "Proof sketch: `lenFunctor` — in discrete ℕ, functoriality **is** conservation",
    ref: "ProcessCat.lean L149-165",
    steps: [
      "Objects: stocks; morphisms: existence of a `Plan` (preorder `Res`).",
      "Target category has only `eqToHom` between equal naturals — no fake arrows.",
      "Map each plan to `eqToHom (plan_conserves f)`; proof obligation is exactly length preservation.",
      "Monoidal instance: `⊗` on stocks maps to `+` on lengths (`Stock.totalLen_add`).",
    ],
    analogy: "Prometheus metric that must be invariant along allowed transitions — if it changes, the edge was not a valid plan.",
    notes: "Non-cartesian: no diagonal copy — tie to overview 'cannot use a tube twice'.",
  }),
  rosetta(
    [
      ["`Res`", "Monoidal preorder / resource theory", "Stock multiset with `s ≤ t` iff some plan turns `s` into `t`"],
      ["`⊗`", "Monoidal product", "Disjoint union of inventory bags"],
      ["`lenFunctor`", "Monoidal functor", "Ledger homomorphism to `(ℕ, +)`"],
      ["No copy/delete", "Non-cartesian monoidal", "No duplicate-tube or trash morphisms — linear resources"],
    ],
    "ProcessCat.lean L102-165",
    "Resource-theory vocabulary is optional; Rust ownership / chemical stoichiometry is enough."
  ),
  counterexample({
    title: "Failed accounting: if `totalLen_add` were wrong, `lenFunctor` would not compile",
    ref: "ProcessCat.lean L76-95",
    cards: [
      { tag: "LAW", h: "`Stock.totalLen_add`", b: "The only non-`rfl` homomorphism law for `totalLenHom` — union length is sum.", color: C.blue },
      { tag: "BREAK", h: "Fake `map_par`", b: "Returning `s.totalLen` instead of `s+t` breaks `map_fold` for `par` nodes.", color: C.red },
      { tag: "PAYOFF", h: "Functor", b: "Once laws hold, `half_length_balance` is bookkeeping on numbers, not a new factory argument.", color: C.green },
    ],
    analogy: "Metric label cardinality rules: sum over partitions must equal the whole — mis-implemented `+` breaks the exporter.",
    notes: "Connect back to Algebra `map_fold` exercise.",
  }),
  leanTour({
    file: "ProcessCat.lean",
    check: "half_length_balance",
    edit: "-- break rawStock or waste definition",
    breakMsg: "half_plan_morphism or decide on finalStock_eq fails",
    ref: "ProcessCat.lean L167-179",
  }),
  exercises({
    paper: [
      "Explain why `lenFunctor` targets a category with only identity arrows between equal objects.",
      "Write `half_length_balance` as one arithmetic line with the session's 6450/5200/1250 numbers.",
    ],
    lean: [
      "`#check Asm.bom_eq_fold` on a small assembly.",
      "Find the `Monoidal` instance for `lenFunctor` — which lemmas are `rfl`?",
    ],
    ref: "ProcessCat.lean",
  }),
];

// ------------------------------------------------------------------- ProcessCat
const processcat = {
  id: "ProcessCat", file: "ProcessCat.lean", lines: 180, part: "E",
  openEdge: "`bom_eq_fold`/`lenFunctor`; `Res` monoidal preorder — ties Process plans to numeric ledger",
  question: "Can the process side be seen as the same kind of algebra, and as a proper category with conservation laws?",
  slides: [
    {
      layout: "mapping", head: ["Generator", "Spec algebra (Behaviour)", "BOM algebra (`bomAlg`)", "Length algebra (`lenAlg`)"],
      colW: [1.9, 3.5, 3.4, 3.33], size: 13, monoFirst: true,
      title: "Spec, bill of parts and total length are three algebras over the same five generators",
      ref: "ProcessCat.lean L27-100",
      rows: [
        ["leaf", "behaviour set assigned to the component", "the component's parts list", "total length of those parts"],
        ["par", "all pairs (cross product)", "multiset sum `s + t`", "number sum `s + t`"],
        ["connect", "keep matching values, hide shared", "unchanged", "unchanged"],
        ["swap / rot", "reorder ports", "unchanged", "unchanged"],
      ],
      note: "`Asm.eval_eq_fold` and `Asm.bom_eq_fold` prove the earlier hand-written definitions equal the folds.",
      analogy:
        "The same traversal with three accumulators: constraint set, parts manifest, running cost. Only the `par` case changes the result for the last two.",
      notes:
        "This is the payoff of Algebra: Behaviour.eval and Process.bom, which were written separately, are shown to be instances of fold. The bill of parts ignores wiring completely, only leaves and par contribute, which matches the intuition that wiring does not create or consume material.",
    },
    {
      layout: "code", codeW: 6.9, codeTitle: "ProcessCat.lean: length is a homomorphism",
      title: "Total length commutes with the algebra structure, so lengths can be computed from the tree directly",
      ref: "ProcessCat.lean L72-95",
      code: [
        "theorem Stock.totalLen_add (s t : Stock) :",
        "  (s + t).totalLen",
        "    = s.totalLen + t.totalLen",
        "",
        "def totalLenHom : WAlg.Hom bomAlg lenAlg where",
        "  map _ s := s.totalLen",
        "  map_leaf _    := rfl",
        "  map_par s t   := Stock.totalLen_add s t",
        "  map_connect _ _ := rfl   -- swap, rot too",
        "",
        "theorem Asm.totalLen_bom (t : Asm i) :",
        "  t.bom.totalLen = t.fold lenAlg :=",
        "    totalLenHom.map_fold t",
      ],
      readTitle: "READ IT AS",
      points: [
        "A homomorphism needs one equation per generator. Only `par` is not by `rfl`: the length of a union is the sum of the lengths.",
        "Algebra's `map_fold` then gives the theorem for **any assembly**, for free.",
        "So the total mass of material in a design is a one-pass fold, with no parts list needed.",
      ],
      psize: 14,
      analogy:
        "A checksum or aggregate that distributes over merge: `len(a ∪ b) = len(a) + len(b)`. Prove it once, and any tree traversal can use it.",
      notes:
        "The proof effort is a single lemma (`totalLen_add`) because Algebra did the induction. This pattern, a lemma for each generator and a general theorem for all trees, is the reason the algebra abstraction exists.",
    },
    {
      layout: "split", pw: 5.0,
      title: "Stock with 'can be turned into' as the order is a resource theory, a monoidal preorder",
      ref: "ProcessCat.lean L102-147",
      points: [
        "`Res` is stock, with `s ≤ t` meaning **some plan turns `s` into `t`**. This is a preorder, hence a category.",
        "The tensor `⊗` is stock union: put two bags side by side. The unit is the empty stock.",
        "`Plan.add_right`, `Plan.add_left` say plans extend to bigger stock; this is the **tensor structure** on arrows.",
        "**Non-cartesian:** there is no copy `s → s ⊗ s` and no delete `s → ∅`. Resources are used, not duplicated.",
      ],
      visual: (s, vb, D) => {
        D.box(s, vb.x, vb.y + 0.2, 1.8, 1.0, "stock A", "tube 6000", { fill: C.goldBg, line: C.gold, size: 12, round: true });
        T(s, "⊗", { x: vb.x + 1.85, y: vb.y + 0.2, w: 0.6, h: 1.0, size: 26, bold: true, color: C.muted, align: "center", valign: "middle", margin: 0, space: 0 });
        D.box(s, vb.x + 2.5, vb.y + 0.2, 1.8, 1.0, "stock B", "tube 450", { fill: C.goldBg, line: C.gold, size: 12, round: true });
        D.arrow(s, vb.x + 2.2, vb.y + 1.3, vb.x + 2.2, vb.y + 2.3, { color: C.orange, width: 3, label: "plan", labelW: 0.8 });
        D.box(s, vb.x, vb.y + 2.35, 4.3, 1.1, "rails ⊗ rung ⊗ offcuts", "the factory's output", { fill: C.greenBg, line: C.green, size: 12, round: true });
        lbl(s, "no arrow duplicates a tube; none makes one vanish", vb.x, vb.y + 3.65, 4.4, 0.3, { italic: true, color: C.red });
      },
      analogy:
        "A chemical reaction or Rust ownership: `2 H + O → H₂O` consumes inputs. You cannot use a tube twice, any more than you can use a moved value.",
      notes:
        "Resource theories (Coecke, Fritz, Spekkens) model exactly this: a monoidal preorder whose order says 'can be converted into'. Mathlib's MonoidalCategory instance is provided with the associator and unitors being equalities of multisets. This is a preorder, so the coherence conditions are free. The claim 'non-cartesian' is about the absence of diagonal and terminal maps.",
    },
    {
      layout: "code", codeW: 6.9, codeTitle: "ProcessCat.lean: conservation as a monoidal functor",
      title: "Conservation of length is a monoidal functor, and the half-ladder plan balances the books",
      ref: "ProcessCat.lean L149-179",
      code: [
        "def lenFunctor :",
        "    Res ⥤ Discrete (Multiplicative ℕ) where",
        "  obj s := ⟨ofAdd s.totalLen⟩",
        "  map f := eqToHom (plan_conserves f)",
        "instance : lenFunctor.Monoidal := ...",
        "  -- ⊗ goes to +,  ∅ goes to 0",
        "",
        "theorem half_plan_morphism :",
        "  Nonempty (rawStock ⟶ halfIn.bom ⊗ waste)",
        "",
        "theorem half_length_balance :",
        "  rawStock.totalLen =",
        "    halfIn.bom.totalLen + waste.totalLen",
      ],
      readTitle: "READ IT AS",
      points: [
        "`lenFunctor` maps each stock to its length. A *functor* must send every plan to an arrow. In `ℕ` the only arrows are equalities, so every plan must **conserve** length. Conservation **is** functoriality.",
        "It is also **monoidal**: union maps to addition.",
        "`half_plan_morphism`: raw stock converts into (bill of parts ⊗ waste).",
        "`half_length_balance`: 6450 = 5200 + 1250, read off for free.",
      ],
      psize: 13.5,
      analogy:
        "A ledger invariant: any valid transaction keeps the total unchanged, and totals of combined ledgers add. That is exactly what a monoidal functor to `(ℕ, +)` says.",
      notes:
        "Key explanation for non-category theorists: the target category has only identity arrows between equal numbers, so to be a functor, the map must send every plan between stocks to an equality of totals. That is conservation. The 'monoidal' part says the total of a union is the sum of the totals. Together they package the two accounting laws into one structure.",
    },
  ].concat(processcatDepth),
};

module.exports = { modules: [algebra, proc, processcat] };
