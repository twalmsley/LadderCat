import LadderCat.Operation
import LadderCat.Kinds
import LadderCat.Algebra
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Bind

/-!
# A minimal IES fragment as the semantic target

Checked against `docs/specification/ies-common.ttl` in IES-Org/ont-ies (IES Common 5.0.x) and
the extension guidance in `docs/user-guides/extending-ies.md`:

* `Element` is a subclass of `Thing`; `Entity`, `State`, `Event`, `PeriodOfTime` are
  subclasses of `Element`. (In IES `State` is a subclass of `Element`, not of `Entity`.)
* `Asset` is a subclass of `Entity` ("an Entity that is either man-made ... "); `Device` is a
  subclass of `Asset`.
* `isPartOf : Element → Element`.
* `isStateOf : State → Element`, a sub-property of `isPartOf`.
* Every `State` must be related to its whole-life `Element`.
* Extensions are made with `rdfs:subClassOf` from the nearest IES class; instances are typed by
  the local class *and* the nearest IES class (`rdf:type`). Modelled here as `memberOf` closed
  upward under `subClassOf` (the RDFS entailment), so the second typing is automatic.

Only what the ladder model uses is encoded. Nothing here is IES-complete: there are no events,
no powertypes, no periods of time and no 4D bounding states.
-/

namespace LadderCat

/-- Signature of the fragment, with the spec's axioms as fields. Entities and states are
members of the classes `entityClass` and `stateClass`, as in IES. -/
structure IESFragment where
  Element : Type
  ClassOfElement : Type
  entityClass : ClassOfElement
  stateClass : ClassOfElement
  assetClass : ClassOfElement
  subClassOf : ClassOfElement → ClassOfElement → Prop
  memberOf : Element → ClassOfElement → Prop
  isPartOf : Element → Element → Prop
  isStateOf : Element → Element → Prop
  subClass_refl : ∀ c, subClassOf c c
  subClass_trans : ∀ {a b c}, subClassOf a b → subClassOf b c → subClassOf a c
  /-- RDFS: instances of a class are instances of its superclasses. -/
  member_up : ∀ {e c c'}, memberOf e c → subClassOf c c' → memberOf e c'
  asset_sub_entity : subClassOf assetClass entityClass
  /-- `isStateOf` has domain `State`, and is a sub-property of `isPartOf`. -/
  stateOf_domain : ∀ s e, isStateOf s e → memberOf s stateClass
  stateOf_isPartOf : ∀ s e, isStateOf s e → isPartOf s e
  /-- IES requires every `State` to be related to a whole-life `Element`. -/
  state_has_whole : ∀ s, memberOf s stateClass → ∃ e, isStateOf s e

namespace IESFragment

variable (I : IESFragment)

def isEntity (e : I.Element) : Prop := I.memberOf e I.entityClass
def isState (e : I.Element) : Prop := I.memberOf e I.stateClass

/-- Classes with `subClassOf` form a preorder, hence a thin category. -/
def classPreorder : Preorder I.ClassOfElement where
  le := I.subClassOf
  le_refl := I.subClass_refl
  le_trans _ _ _ := I.subClass_trans

end IESFragment

/-! ## Kinds (type level) into IES classes -/

/-- Interpretation of the product kinds as IES classes. It must respect the subtype order (a
monotone map between thin categories, i.e. a functor), and every kind must sit below `Asset`,
the nearest IES class for man-made things. -/
structure KindInterp (I : IESFragment) where
  cls : ProductKind → I.ClassOfElement
  mono : ∀ a b : ProductKind, a ≤ b → I.subClassOf (cls a) (cls b)
  sub_asset : ∀ k, I.subClassOf (cls k) I.assetClass

/-- The interpretation as a functor of thin categories `ProductKind ⥤ ClassOfElement`, the
latter with the order `subClassOf`. -/
def KindInterp.toFunctor {I : IESFragment} (K : KindInterp I) :
    @CategoryTheory.Functor ProductKind _ I.ClassOfElement
      (@Preorder.smallCategory _ I.classPreorder) :=
  @Monotone.functor ProductKind I.ClassOfElement _ I.classPreorder K.cls
    (fun a b h => K.mono a b h)

/-- Every instance of a kind is an `Entity`: the "also type by the nearest IES class" rule. -/
theorem KindInterp.member_entity {I : IESFragment} (K : KindInterp I) {e : I.Element}
    {k : ProductKind} (h : I.memberOf e (K.cls k)) : I.isEntity e :=
  I.member_up (I.member_up h (K.sub_asset k)) I.asset_sub_entity

/-! ## Assemblies (part-whole) into IES individuals -/

/-- The kind of each primitive component. -/
def Comp.kind : Comp → ProductKind
  | .innerHalf | .outerHalf => .halfLadder
  | .railIn | .railOut => .rail
  | .rung => .rung

/-- The multiset of kinds of an assembly's parts: another algebra over the wiring operad. -/
abbrev KindBag := Multiset ProductKind

def kindAlg : WAlg where
  Carrier _ := KindBag
  leaf c := {c.kind}
  par s t := (s : KindBag) + (t : KindBag)
  connect _ s := s
  swap s := s
  rot s := s

/-- An individual-level realisation of an assembly: a list of part individuals, each typed by
a kind, all parts of `whole`, whose kinds are exactly the kinds the assembly prescribes. -/
structure PartsFidelity {I : IESFragment} (K : KindInterp I) {i : Iface} (t : Asm i)
    (whole : I.Element) where
  parts : List (I.Element × ProductKind)
  kinds_eq : ((parts.map Prod.snd : List ProductKind) : Multiset ProductKind) = t.fold kindAlg
  typed : ∀ p ∈ parts, I.memberOf p.1 (K.cls p.2)
  partOf : ∀ p ∈ parts, I.isPartOf p.1 whole

/-! ## Operation (states) -/

/-- Interpretation of the operation model: each configuration an individual is in is a
`State` of the individual (its whole-life element). -/
structure OperationRealisation (I : IESFragment) where
  ladder : I.Element
  ladder_isEntity : I.isEntity ladder
  stateOfCfg : Cfg → I.Element
  state_isState : ∀ c, I.isState (stateOfCfg c)
  state_isStateOf : ∀ c, I.isStateOf (stateOfCfg c) ladder

/-- Realised states are parts of the ladder, as IES requires of `isStateOf`. -/
theorem OperationRealisation.state_isPartOf {I : IESFragment} (R : OperationRealisation I)
    (c : Cfg) : I.isPartOf (R.stateOfCfg c) R.ladder :=
  I.stateOf_isPartOf _ _ (R.state_isStateOf c)

end LadderCat
