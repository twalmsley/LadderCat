// Part G: Semantic target (IES, IESModel) -- 8 slides.
const { C, F, T } = require("../lib");
const { rosetta, leanTour, exercises, theoremCards, proofSketch, counterexample } = require("./deepCommon");

const lbl = (s, str, x, y, w, h, o = {}) =>
  T(s, str, { x, y, w, h, size: o.size || 11.5, color: o.color || C.muted, bold: !!o.bold, italic: !!o.italic, align: o.align || "center", valign: o.valign || "top", margin: 0, space: 0 });

// ------------------------------------------------------------------- IES
const ies = {
  id: "IES", file: "IES.lean", lines: 136, part: "G",
  openEdge: "Fragment only: no events, powertypes, periods, or 4D bounding states; `OperationRealisation` is defined but full BIM export is not claimed.",
  question: "What ontology shape must any semantic target satisfy, so that kinds, parts and operating states land in the right places?",
  slides: [
    {
      layout: "compare",
      title: "IES: the UK Information Exchange Standard is the semantic target this model aims at",
      ref: "IES.lean L8-27; IES Common 5.0.x",
      left: {
        h: "Why a semantic target?",
        color: C.blue,
        pts: [
          "Kinds, parts and operating configurations are not free-floating Lean types. They should mean something in a shared ontology.",
          "IES Common is that ontology: entities, states, assets, part-of and state-of, with RDFS subclass typing.",
          "Only the fragment the ladder uses is encoded. No events, powertypes, periods or 4D bounding states yet.",
        ],
      },
      right: {
        h: "What the fragment demands",
        color: C.orange,
        pts: [
          "`Asset` sits under `Entity`; every product kind sits under `Asset`.",
          "`isStateOf` has domain `State` and is a sub-property of `isPartOf`.",
          "Every `State` must be related to a whole-life `Element` (the individual ladder).",
        ],
      },
      mid: "→",
      analogy:
        "A shared schema contract: your domain model must type-check against the enterprise ontology, not invent parallel names for the same ideas.",
      notes:
        "IES is the UK Information Exchange Standard (IES-Org/ont-ies, Common 5.0.x). The Lean fragment is checked against ies-common.ttl and the extension guide: local subclasses via rdfs:subClassOf, instances typed by the local class and the nearest IES class. State is a subclass of Element, not of Entity. Emphasise honesty: this is a minimal fragment, not IES-complete.",
    },
    {
      layout: "code", codeW: 7.0, codeTitle: "IES.lean: the fragment signature (abbreviated)",
      title: "An `IESFragment` packages the classes, relations and axioms any interpretation must obey",
      ref: "IES.lean L33-52",
      code: [
        "structure IESFragment where",
        "  Element ClassOfElement : Type",
        "  entityClass stateClass assetClass",
        "  subClassOf memberOf",
        "  isPartOf isStateOf",
        "  -- axioms (fields):",
        "  subClass_refl / subClass_trans",
        "  member_up          -- RDFS: type upward",
        "  asset_sub_entity",
        "  stateOf_domain     -- domain = State",
        "  stateOf_isPartOf   -- sub-property",
        "  state_has_whole    -- every State → Element",
      ],
      readTitle: "READ IT AS",
      points: [
        "This is an **interface**, not a model. Anything that fills the fields and axioms is a valid IES-shaped target.",
        "`member_up` is the RDFS entailment: typed as a kind ⇒ typed as Asset ⇒ typed as Entity.",
        "`state_has_whole` is the IES rule that a state is never free-floating: it is always a state *of* something.",
      ],
      psize: 14,
      analogy:
        "A TypeScript interface that both a mock and a production store must implement: the axioms are the contract tests.",
      notes:
        "Walk the fields. Classes form a preorder under subClassOf (classPreorder). The later KindInterp and OperationRealisation structures are clients of this interface. IESModel will supply one finite inhabitant to show the axioms are consistent.",
    },
    {
      layout: "split", pw: 5.2,
      title: "Kinds map to classes by a functor; assemblies map to typed part individuals",
      ref: "IES.lean L74-118",
      points: [
        "`KindInterp`: each `ProductKind` gets a class; the map is **monotone** (respects `IsA`) and every kind sits under `Asset`.",
        "`toFunctor` turns that into a thin-category functor. `member_entity`: typed by a kind ⇒ is an Entity.",
        "`kindAlg`: fold the wiring assembly into a multiset of part kinds (another `WAlg`).",
        "`PartsFidelity`: a list of (individual, kind) pairs whose kinds equal that fold, each typed and `isPartOf` the whole.",
      ],
      visual: (s, vb, D) => {
        D.box(s, vb.x, vb.y, vb.w, 0.85, "ProductKind (IsA)", ["thin category of kinds"], { fill: C.blueBg, line: C.blue, size: 12.5, round: true });
        D.arrow(s, vb.x + vb.w / 2, vb.y + 0.95, vb.x + vb.w / 2, vb.y + 1.55, { color: C.muted, width: 2.5, label: "KindInterp.toFunctor", labelW: 2.6 });
        D.box(s, vb.x, vb.y + 1.65, vb.w, 0.85, "ClassOfElement (subClassOf)", ["Asset under Entity; kinds under Asset"], { fill: C.orangeBg, line: C.orange, size: 12.5, round: true });
        D.box(s, vb.x, vb.y + 2.75, vb.w, 0.75, "PartsFidelity", ["parts list = fold kindAlg; each isPartOf whole"], { fill: C.tealBg, line: C.teal, size: 12, round: true });
      },
      analogy:
        "ORM mapping with an integrity check: class hierarchy preserved, and the row-level parts list matches what the assembly tree says it should contain.",
      notes:
        "This is where Kinds.lean pays off: KindInterp.mono demands that a ≤ b in ProductKind implies subclass in IES. PartsFidelity is the individual-level twin of the type-level kindAlg fold: the concrete parts you name must be exactly the multiset the assembly predicts.",
    },
    {
      layout: "cards", cols: 3,
      title: "Operating configurations become IES States of the one ladder individual",
      ref: "IES.lean L124-134",
      cards: [
        { tag: "LADDER", h: "`ladder` Entity", b: "One whole-life individual. Everything else (parts, states) hangs off it via `isPartOf` / `isStateOf`.", color: C.blue },
        { tag: "STATES", h: "`stateOfCfg : Cfg → Element`", b: "Each operating configuration is an Element that is a `State` and `isStateOf` the ladder.", color: C.orange },
        { tag: "AXIOM", h: "`state_isPartOf`", b: "Because `isStateOf` is a sub-property of `isPartOf`, every state is automatically a temporal part of the ladder.", color: C.teal },
      ],
      analogy:
        "Distributed tracing spans of one service instance: each span is a temporal part of the long-lived process, not a separate entity.",
      notes:
        "OperationRealisation is the bridge from Operation.lean's Cfg/Move world into the ontology. IESModel will instantiate it with Ind.st c for every Cfg. The theorem OperationRealisation.state_isPartOf is free once stateOf_isPartOf holds.",
    },
    {
      depth: true,
      layout: "compare",
      title: "Ontology audience: what this fragment covers — and what we tell integrators we omit",
      ref: "IES.lean L8-27; README roadmap",
      left: {
        h: "In scope for ladder-cat",
        color: C.green,
        pts: [
          "Classes under Entity / Asset; product kinds as local subclasses.",
          "`isPartOf` for assemblies; `isStateOf` for operating configurations.",
          "Typed individuals + `PartsFidelity` multiset check against wiring fold.",
        ],
      },
      right: {
        h: "Explicitly not in fragment",
        color: C.orange,
        pts: [
          "Events, powertypes, periods, 4D bounding states.",
          "Full product lifecycle BIM — only enough to type-check the pattern.",
          "Physical properties (mass, strength) — still arithmetic elsewhere.",
        ],
      },
      mid: "⊂",
      analogy: "Publishing an OpenAPI subset for one microservice: valid consumers know which endpoints exist and which are out of scope.",
      notes: "Set expectations for ontology stakeholders early. The value is a **checkable contract**, not IES completeness.",
    },
    theoremCards(
      "Headline theorems: fragment axioms, monotone kinds, parts fidelity",
      [
        { tag: "CONTRACT", h: "`IESFragment` fields", b: "subClass transitivity, `member_up`, `asset_sub_entity`, `stateOf_domain`, `stateOf_isPartOf`, `state_has_whole`.", color: C.blue },
        { tag: "FUNCTOR", h: "`KindInterp.mono`", b: "`IsA` on kinds ⇒ `subClassOf` in ontology — hierarchy cannot be inverted.", color: C.teal },
        { tag: "INTEGRITY", h: "`PartsFidelity`", b: "Named parts multiset = `kindAlg` fold; each individual typed and `isPartOf` whole.", color: C.green },
        { tag: "STATES", h: "`OperationRealisation.state_isPartOf`", b: "Every config state is a temporal part of the ladder individual.", color: C.orange },
      ],
      "IES.lean L33-134",
      "Schema contract + ORM mapping invariants — the theorems integrators would put in CI.",
      "Honesty: fragment is minimal; axioms are what ies-common.ttl expects for this slice."
    ),
    proofSketch({
      title: "Proof sketch: `KindInterp.mono` and `state_isPartOf`",
      ref: "IES.lean L74-134",
      steps: [
        "`KindInterp.mono`: given `IsA k₁ k₂`, map to `subClassOf (cls k₁) (cls k₂)` — preserves preorder of kinds.",
        "`toFunctor`: thin category of kinds → classes; identities and composition from transitivity.",
        "`PartsFidelity`: definitional equality `kinds_eq` on multisets — no proof search, decide or rfl.",
        "`state_isPartOf`: `isStateOf` sub-property of `isPartOf` + universal quantifier over configs.",
      ],
      analogy: "Foreign-key constraints + subtype checking in a warehouse schema — violations fail at ingest, not at query time.",
      notes: "IESModel supplies the witness that these are consistent together.",
    }),
    counterexample({
      title: "Counterexample mindset: what breaks without fragment axioms",
      ref: "IES.lean L33-52",
      cards: [
        { tag: "NO member_up", h: "Orphan typing", b: "Instance typed only as local kind, not entailed as Entity — export rejected.", color: C.red },
        { tag: "NO state_has_whole", h: "Floating state", b: "Operating configuration not linked to whole-life element — violates IES state pattern.", color: C.red },
        { tag: "BAD mono", h: "Inverted hierarchy", b: "Rail kind subclass of Ladder kind — contradicts ProductKind facts.", color: C.orange },
      ],
      analogy: "JSON Schema `oneOf` violations — data that looks fine locally but fails enterprise validation.",
      notes: "Not formal countermodels in Lean — pedagogical failures ontology owners recognise.",
    }),
    rosetta(
      [
        ["Kind hierarchy", "`ProductKind`, `IsA`", "Local class tree under Asset"],
        ["Thin functor", "`KindInterp.toFunctor`", "ORM mapping that preserves `extends` / `implements` order"],
        ["Assembly fold", "`kindAlg`", "BOM multiset predicted by wiring tree"],
        ["Parts list check", "`PartsFidelity`", "Row-level audit: individuals match BOM prediction"],
        ["Operating cfg", "`Cfg`, `stateOfCfg`", "State individual `isStateOf` the ladder entity"],
      ],
      "IES.lean L74-134",
      "Rosetta for ontology engineers — CT column is optional vocabulary."
    ),
    leanTour({
      file: "IES.lean",
      check: "KindInterp.toFunctor",
      edit: "-- break KindInterp.mono on one IsA edge",
      breakMsg: "mono or toFunctor goal fails",
      ref: "IES.lean L74-95",
    }),
    exercises({
      paper: [
        "Map a fictional kind `spreaders` under `halfLadder` on paper: list `cls`, one `subClassOf` edge, and where `isPartOf` attaches.",
        "Which `IESFragment` axiom fires when you type a `State` individual?",
      ],
      lean: [
        "Sketch fields needed for a `KindInterp` instance on a toy fragment (three kinds).",
        "Optional: read `PartsFidelity` type and narrate what `kinds_eq` checks.",
      ],
      ref: "IES.lean; workshop",
      notes: "Exercise 1 is the ontology-audience deliverable — no Lean required.",
    }),
  ],
};

// ------------------------------------------------------------------- IESModel
const iesModel = {
  id: "IESModel", file: "IESModel.lean", lines: 162, part: "G",
  openEdge: "Finite `ladderIES` covers inner-half parts fidelity only; outer half is a leaf individual; no events — full-ladder parts and timeline export remain roadmap.",
  question: "Is the fragment inhabited, and does the concrete ladder land inside it with modes and reachability intact?",
  slides: [
    {
      layout: "split", pw: 5.0, visualSide: "right",
      title: "A finite model shows the IES axioms are consistent and the interpretation is not vacuous",
      ref: "IESModel.lean L24-94",
      points: [
        "`Cl`: Entity, State, Asset, plus one local class per `ProductKind`.",
        "`Ind`: the ladder, two halves, two rails, one rung, and one state per `Cfg`.",
        "`ladderIES` fills every `IESFragment` field; `memberOf` is typing closed upward under `subClassOf`.",
        "If this builds, the fragment axioms have at least one model. That is the consistency check.",
      ],
      visual: (s, vb, D) => {
        D.box(s, vb.x + 0.8, vb.y, 3.2, 0.7, "ladder", "Entity · convertibleLadder", { fill: C.blueBg, line: C.blue, size: 12, round: true });
        D.box(s, vb.x, vb.y + 1.15, 2.3, 0.65, "innerHalf", "halfLadder", { fill: C.card, line: C.teal, size: 12, round: true });
        D.box(s, vb.x + 2.5, vb.y + 1.15, 2.3, 0.65, "outerHalf", "halfLadder", { fill: C.card, line: C.teal, size: 12, round: true });
        D.arrow(s, vb.x + 2.4, vb.y + 0.75, vb.x + 1.15, vb.y + 1.15, { color: C.muted, width: 1.8 });
        D.arrow(s, vb.x + 2.4, vb.y + 0.75, vb.x + 3.65, vb.y + 1.15, { color: C.muted, width: 1.8 });
        D.box(s, vb.x, vb.y + 2.2, 1.4, 0.55, "rail 0", "", { fill: C.goldBg, line: C.gold, size: 11, round: true });
        D.box(s, vb.x + 1.55, vb.y + 2.2, 1.4, 0.55, "rail 1", "", { fill: C.goldBg, line: C.gold, size: 11, round: true });
        D.box(s, vb.x + 3.1, vb.y + 2.2, 1.4, 0.55, "rung", "", { fill: C.goldBg, line: C.gold, size: 11, round: true });
        D.box(s, vb.x + 0.4, vb.y + 2.95, 4.0, 0.62, "st(c) for each Cfg", "State · isStateOf ladder", { fill: C.orangeBg, line: C.orange, size: 11.5, round: true });
        lbl(s, "part-of edges omitted for clarity", vb.x, vb.y + 3.7, vb.w, 0.25, { italic: true });
      },
      analogy:
        "An in-memory fixture that implements the repository interface: small enough to inspect, rich enough that every axiom fires.",
      notes:
        "Walk Ind and Cl. PartOf covers halves of ladder, rails/rung of inner half, and every state of the ladder. StateOf is only states of the ladder. The model deliberately covers the inner half's decomposition only; the outer half is a leaf individual without further parts. That limit is honest and listed in the README roadmap.",
    },
    {
      layout: "code", codeW: 6.9, codeTitle: "IESModel.lean: kinds and parts fidelity",
      title: "Kinds land as classes; the inner half's parts match what the wiring assembly predicts",
      ref: "IESModel.lean L99-124",
      code: [
        "def ladderKinds : KindInterp ladderIES where",
        "  cls := Cl.kind",
        "  mono _ _ h := Cl.Le.kind h",
        "  sub_asset k := Cl.Le.kindAsset k",
        "",
        "def innerHalfParts :",
        "    PartsFidelity ladderKinds Asm.halfIn .innerHalf where",
        "  parts := [(.rail 0, .rail),",
        "            (.rail 1, .rail),",
        "            (.rung, .rung)]",
        "  kinds_eq := by decide  -- = fold kindAlg",
        "  typed / partOf := ...",
      ],
      readTitle: "READ IT AS",
      points: [
        "`ladderKinds` is the monotone map Kinds → IES classes; hence `ladderKindFunctor`.",
        "`innerHalfParts` is the check that the named individuals are exactly the two rails and rung `Asm.halfIn` folds to.",
        "If the assembly changed and the parts list did not, `kinds_eq` would fail to decide.",
      ],
      psize: 14,
      analogy:
        "A schema migration test: the ORM entities you assert still match the join tree the query planner expects.",
      notes:
        "kinds_eq uses decide against Multiset equality with the fold of kindAlg over Asm.halfIn. That is the same algebra introduced in IES.lean. Outer half and the full ladder assembly are not yet given PartsFidelity instances; that is an open extension point.",
    },
    {
      layout: "split", pw: 5.3,
      title: "Every configuration is a State; every mode holds for D0 because the assemblies meet their requirements",
      ref: "IESModel.lean L129-146",
      points: [
        "`ladderOps`: one Entity (the ladder), `stateOfCfg := Ind.st`, every state `isStateOf` the ladder.",
        "`ladderOps_conform`: each config is a State, a part of the ladder, and `Mode.Holds D0 R0` for its mode.",
        "The mode claim is not re-proved here: it reuses `modes_hold_D0` from Modes.lean.",
        "So the ontology reading and the requirement reading agree on the same concrete design.",
      ],
      visual: (s, vb, D) => {
        const rows = [
          ["Cfg", "→", "Ind.st c", "State of ladder"],
          ["c.mode", "→", "Mode.Holds D0 R0", "assemblies + reqs"],
          ["Safe / Reach", "→", "move_conform", "next slide"],
        ];
        rows.forEach((r, i) => {
          const y = vb.y + i * 1.05;
          D.box(s, vb.x, y, 1.7, 0.75, r[0], "", { fill: C.card, line: C.line, size: 12, round: true });
          lbl(s, r[1], vb.x + 1.75, y + 0.2, 0.5, 0.4, { bold: true, color: C.muted });
          D.box(s, vb.x + 2.3, y, 2.55, 0.75, r[2], r[3], { fill: i === 1 ? C.orangeBg : C.blueBg, line: i === 1 ? C.orange : C.blue, size: 11.5, round: true });
        });
      },
      analogy:
        "A deployed service whose runtime status endpoints and whose acceptance tests both report green for the same build artefact.",
      notes:
        "This is the payoff slide for Part G: Operation, Modes and IES meet. Without modes_hold_D0 the ontology layer would be decorative. With it, every State the model names is one that the design actually supports.",
    },
    {
      layout: "cards", cols: 3,
      title: "Moves and reachability stay inside safe, supported States — and the model's limits are explicit",
      ref: "IESModel.lean L148-160; README roadmap",
      cards: [
        { tag: "MOVE", h: "`move_conform`", b: "Any safe move lands in a safe config that is still a State of the ladder in a supported mode.", color: C.green },
        { tag: "REACH", h: "`reachable_conform`", b: "Every config reachable from init is safe, a State of the ladder, and `Mode.Holds` for its mode.", color: C.blue },
        { tag: "LIMITS", h: "What is not claimed", b: "No events, powertypes or periods. Parts fidelity covers the **inner half** only. Outer half is a leaf individual.", color: C.orange },
      ],
      analogy:
        "A typed state machine whose every reachable node is also a valid row in the enterprise asset register — with the coverage gaps written down.",
      notes:
        "reachable_conform composes Reach.safe with ladderOps and modes_hold_D0. Close Part G by stressing honesty: the fragment and the finite model are enough to show the pattern, not enough to claim a full IES export of a product. The per-module series can deepen events and full-ladder parts later.",
    },
    theoremCards(
      "Headline theorems: consistency, parts check, mode and move conformance",
      [
        { tag: "CONSISTENCY", h: "`ladderIES : IESFragment`", b: "Finite classes/individuals — if it compiles, fragment axioms are satisfiable.", color: C.blue },
        { tag: "PARTS", h: "`innerHalfParts : PartsFidelity`", b: "Rails + rung individuals match `kindAlg` on `Asm.halfIn` — `kinds_eq` by `decide`.", color: C.teal },
        { tag: "MODES", h: "`ladderOps_conform`", b: "Each `Cfg` state is `isStateOf` ladder and `Mode.Holds D0 R0` for its mode — imports `modes_hold_D0`.", color: C.green },
        { tag: "DYNAMICS", h: "`move_conform` / `reachable_conform`", b: "Safe moves and reachable configs stay in safe, typed states with mode support.", color: C.orange },
      ],
      "IESModel.lean L24-160",
      "Fixture graph that proves the schema contract is inhabited and linked to requirements.",
      "Stress limits card verbally: inner half only; no events."
    ),
    proofSketch({
      title: "Proof sketch: `ladderOps_conform` — ontology row tracks the same gate as Modes",
      ref: "IESModel.lean L129-146",
      code: [
        "def ladderOps : OperationRealisation ladderIES where",
        "  entity := Ind.ladder",
        "  stateOfCfg c := Ind.st c",
        "  stateOf_cfg c := ... -- isStateOf proofs",
        "",
        "theorem ladderOps_conform c :",
        "  Mode.Holds D0 R0 (c.mode) := ...",
      ],
      steps: [
        "Each `Ind.st c` is built as a `State` individual with `isStateOf` the ladder.",
        "`state_isPartOf` gives `isPartOf` for free from fragment axiom.",
        "Mode claim: `exact modes_hold_D0 (c.mode)` — no duplicate arithmetic.",
        "Same `D0`/`R0` golden master as Part F Modes deck.",
      ],
      analogy: "Staging and production both point at the same container image digest — status page and test suite agree.",
      notes: "This is the integration slide between Parts F and G.",
    }),
    proofSketch({
      title: "Proof sketch: `reachable_conform` composes reachability with ontology + modes",
      ref: "IESModel.lean L148-160",
      steps: [
        "Start from `Reach.safe` / reachability on configurations.",
        "For each reachable `c`, apply `ladderOps_conform` — state typing + `Mode.Holds`.",
        "Move step: `move_conform` shows successor config still safe and conformant.",
        "No new ontology axioms — purely composition of prior lemmas.",
      ],
      analogy: "Stateful API walkthrough: every HTTP transition lands in a row that still satisfies the DB constraints.",
      notes: "Optional: draw init → moves → safe set overlapping with States table.",
    }),
    counterexample({
      title: "Honesty slide: model limits (not bugs)",
      ref: "IESModel.lean L24-94; README",
      cards: [
        { tag: "PARTS", h: "Inner half only", b: "`innerHalfParts` — no `PartsFidelity` for full ladder or outer-half decomposition.", color: C.orange },
        { tag: "INDIVIDUALS", h: "Outer half leaf", b: "One `halfLadder` individual, not rails — intentional simplification.", color: C.slate },
        { tag: "TIMELINE", h: "No events", b: "States exist; moves are not exported as IES events — roadmap item.", color: C.red },
      ],
      analogy: "Seed database for demos: referential integrity holds, production catalog is larger.",
      notes: "Pair with summary trust-boundary slide. Closing the gaps is extension work, not a flaw in the proofs shown.",
    }),
    rosetta(
      [
        ["Finite model", "`ladderIES`, `Ind`, `Cl`", "In-memory fixture implementing the repository interface"],
        ["Kind map instance", "`ladderKinds`", "Production ORM config for this product line"],
        ["Parts audit", "`innerHalfParts`", "Migration test: entities match assembly BOM"],
        ["Reach × ontology", "`reachable_conform`", "Every reachable node valid in asset register"],
      ],
      "IESModel.lean",
      "Second worked-example Rosetta — link back to Modes `modes_hold_D0`."
    ),
    leanTour({
      file: "IESModel.lean",
      check: "reachable_conform",
      edit: "-- break innerHalfParts.kinds_eq or mis-type one rail individual",
      breakMsg: "PartsFidelity or ladderOps proof fails",
      ref: "IESModel.lean L99-160",
      notes: "Also try breaking `Ind.st` typing — shows schema enforcement is live.",
    }),
    exercises({
      paper: [
        "Extend the fixture on paper: add `outerHalfParts` — list individuals, kinds, and `isPartOf` edges needed.",
        "What theorem would break if `modes_hold_D0` failed but IES instances still compiled?",
      ],
      lean: [
        "Follow `innerHalfParts.typed` / `partOf` proof structure for one new individual.",
        "Optional: `#check reachable_conform` and narrate dependency list.",
      ],
      ref: "IESModel.lean; workshop",
      notes: "Emphasise dependency on Modes — ontology without requirements gate would be hollow decoration.",
    }),
  ],
};

module.exports = { modules: [ies, iesModel] };
