import LadderCat.IES
import LadderCat.Convertible
import LadderCat.Reach

/-!
# A concrete model of the IES fragment, and the ladder interpreted in it

`IES.lean` states what an IES-shaped target must satisfy. Here we build one finite model (so the
axioms are shown consistent, and the interpretation is not vacuous) and then:

* interpret the kind hierarchy as a functor into the class preorder (`ladderKinds`);
* realise the decomposed inner half's parts as IES individuals (`innerHalfParts`), checked
  against the kinds the wiring assembly prescribes (the `kindAlg` fold);
* realise every operating configuration as a `State` of the ladder (`ladderOps`);
* tie operation to design: each *mode* a configuration can be in holds only because the
  corresponding assembly meets its requirement (`Mode.Holds`, `modes_hold_D0`).
-/

namespace LadderCat

/-! ## Classes -/

/-- IES classes used: `Entity`, `State`, `Asset`, plus one local subclass per product kind. -/
inductive Cl
  | entity | state | asset | kind (k : ProductKind)

/-- `rdfs:subClassOf`: reflexive, transitive; local kinds follow `IsA`, sit below `Asset`, which
sits below `Entity`. -/
inductive Cl.Le : Cl → Cl → Prop
  | refl (c : Cl) : Le c c
  | kind {a b : ProductKind} : a ≤ b → Le (.kind a) (.kind b)
  | kindAsset (k : ProductKind) : Le (.kind k) .asset
  | kindEntity (k : ProductKind) : Le (.kind k) .entity
  | assetEntity : Le .asset .entity

theorem Cl.Le.trans' {a b c : Cl} (h1 : Cl.Le a b) (h2 : Cl.Le b c) : Cl.Le a c := by
  cases h1 <;> cases h2 <;>
    first
    | exact .refl _
    | exact .kind (le_trans ‹_› ‹_›)
    | exact .kind ‹_›
    | exact .kindAsset _
    | exact .kindEntity _
    | exact .assetEntity
    | assumption

/-! ## Individuals -/

/-- Individuals of the model: the ladder, its two halves, the inner half's two rails and rung,
and one state per operating configuration. -/
inductive Ind
  | ladder | innerHalf | outerHalf
  | rail (i : Fin 2)
  | rung
  | st (c : Cfg)

/-- The most specific class each individual is asserted to belong to. -/
def Ind.typ : Ind → Cl
  | .ladder => .kind .convertibleLadder
  | .innerHalf | .outerHalf => .kind .halfLadder
  | .rail _ => .kind .rail
  | .rung => .kind .rung
  | .st _ => .state

inductive Ind.PartOf : Ind → Ind → Prop
  | innerHalf : PartOf .innerHalf .ladder
  | outerHalf : PartOf .outerHalf .ladder
  | rail (i : Fin 2) : PartOf (.rail i) .innerHalf
  | rung : PartOf .rung .innerHalf
  | st (c : Cfg) : PartOf (.st c) .ladder

inductive Ind.StateOf : Ind → Ind → Prop
  | st (c : Cfg) : StateOf (.st c) .ladder

/-- The model. `memberOf` is typing closed upward under `subClassOf`. -/
def ladderIES : IESFragment where
  Element := Ind
  ClassOfElement := Cl
  entityClass := .entity
  stateClass := .state
  assetClass := .asset
  subClassOf := Cl.Le
  memberOf e c := Cl.Le e.typ c
  isPartOf := Ind.PartOf
  isStateOf := Ind.StateOf
  subClass_refl := Cl.Le.refl
  subClass_trans := Cl.Le.trans'
  member_up h h' := Cl.Le.trans' h h'
  asset_sub_entity := .assetEntity
  stateOf_domain s e h := by cases h; exact .refl _
  stateOf_isPartOf s e h := by cases h; exact .st _
  state_has_whole s h := by
    cases s <;> first | (cases h; done) | exact ⟨.ladder, .st _⟩

/-! ## Kinds -/

/-- The kind hierarchy maps into the class hierarchy by `kind`, monotonically. -/
def ladderKinds : KindInterp ladderIES where
  cls := Cl.kind
  mono _ _ h := Cl.Le.kind h
  sub_asset k := Cl.Le.kindAsset k

/-- ... hence a functor between thin categories. -/
def ladderKindFunctor := ladderKinds.toFunctor

/-! ## Assemblies: the inner half's parts -/

/-- The inner half's decomposition (`Asm.halfIn`: two rails, one rung) is realised by actual
part individuals of the right kinds, all `isPartOf` the inner half. The `kinds_eq` field is
checked against the fold of `kindAlg` over the wiring assembly itself. -/
def innerHalfParts : PartsFidelity (I := ladderIES) ladderKinds Asm.halfIn .innerHalf where
  parts := [(.rail 0, .rail), (.rail 1, .rail), (.rung, .rung)]
  kinds_eq := by
    exact @of_decide_eq_true _ (Multiset.decidableEq _ _) (by decide +kernel)
  typed p hp := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact .refl _
  partOf p hp := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact Ind.PartOf.rail 0
    · exact Ind.PartOf.rail 1
    · exact Ind.PartOf.rung

/-! ## Operation -/

/-- Every configuration is a state of the one ladder individual. -/
def ladderOps : OperationRealisation ladderIES where
  ladder := .ladder
  ladder_isEntity := .kindEntity _
  stateOfCfg := .st
  state_isState _ := .refl _
  state_isStateOf _ := .st _

/-! ## Tying operation to design -/

/-- A mode is *supported* when the assembly it corresponds to meets the requirement that
concerns it, and exists (is realisable). Stowed has no mode-specific requirement. -/
def Mode.Holds (D : ConvertibleDesign) (R : ConvertibleReq) : Mode → Prop
  | .stowed => True
  | .extended =>
      Satisfies (Conv.fine D) (Asm.halves.expand Comp.decomp) (Slide.req R.minOverlap) ∧
      Realisable (Conv.fine D) (Asm.extensionClosed.expand Comp.decomp)
  | .aFrame =>
      Satisfies (Conv.fine D) (Asm.halves.expand Comp.decomp) (Hinge.req R.minAngle R.maxAngle) ∧
      Realisable (Conv.fine D) (Asm.aframeClosed.expand Comp.decomp)

theorem modes_hold_D0 (m : Mode) : Mode.Holds D0 R0 m := by
  cases m
  · trivial
  · exact ⟨D0_satisfies.2, D0_realisable.2⟩
  · exact ⟨D0_satisfies.1, D0_realisable.1⟩

/-- The state individuals of the realised operation: a state is only ever in a supported
mode, and every state is a part of the ladder, which is an `Entity`. -/
theorem ladderOps_conform (c : Cfg) :
    ladderIES.isState (ladderOps.stateOfCfg c) ∧
    ladderIES.isPartOf (ladderOps.stateOfCfg c) ladderOps.ladder ∧
    ladderIES.isEntity ladderOps.ladder ∧
    Mode.Holds D0 R0 c.mode :=
  ⟨ladderOps.state_isState c, ladderOps.state_isPartOf c, ladderOps.ladder_isEntity,
    modes_hold_D0 c.mode⟩

/-- Safe operation, in IES terms: along any move from a safe configuration, the target state is
again a state of the ladder, in a supported mode, and still safe. -/
theorem move_conform {c c' : Cfg} {a : Act} (h : Move c a c') (hs : Safe c) :
    Safe c' ∧ ladderIES.isStateOf (ladderOps.stateOfCfg c') ladderOps.ladder ∧
      Mode.Holds D0 R0 c'.mode :=
  ⟨h.safe_preserved hs, ladderOps.state_isStateOf c', modes_hold_D0 c'.mode⟩

/-- Every configuration the ladder can ever be in (reachable from the initial one) is a safe
state of the ladder, in a supported mode. -/
theorem reachable_conform {c : Cfg} (h : Reach c) :
    Safe c ∧ ladderIES.isStateOf (ladderOps.stateOfCfg c) ladderOps.ladder ∧
      Mode.Holds D0 R0 c.mode :=
  ⟨h.safe, ladderOps.state_isStateOf c, modes_hold_D0 c.mode⟩

end LadderCat
