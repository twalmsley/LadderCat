import LadderCat.Operation
import LadderCat.Kinds

/-!
# A minimal IES fragment as the semantic target

Checked against `docs/specification/ies-common.ttl` in IES-Org/ont-ies (IES Common 5.0.x):

* `Element` is a subclass of `Thing`; `Entity`, `State`, `Event`, `PeriodOfTime` are
  subclasses of `Element`. (In IES `State` is a subclass of `Element`, not of `Entity`.)
* `isPartOf : Element → Element`.
* `isStateOf : State → Element`, a sub-property of `isPartOf`.
* Note in the spec: every `State` must be related to its whole-life `Element`.
* Classes are `rdfs:Class`es with `ies:powertype` (`ClassOfEntity`, `ClassOfState`, ...);
  class membership is `rdf:type`, modelled here as `memberOf`.

Only what the ladder model uses is encoded. Nothing here is IES-complete.
-/

namespace LadderCat

/-- Signature of the fragment, with the spec's axioms as fields. -/
structure IESFragment where
  Element : Type
  ClassOfElement : Type
  isEntity : Element → Prop
  isState : Element → Prop
  isPartOf : Element → Element → Prop
  isStateOf : Element → Element → Prop
  memberOf : Element → ClassOfElement → Prop
  /-- `isStateOf` has domain `State`, and is a sub-property of `isPartOf`. -/
  stateOf_domain : ∀ s e, isStateOf s e → isState s
  stateOf_isPartOf : ∀ s e, isStateOf s e → isPartOf s e
  /-- IES requires every `State` to be related to a whole-life `Element`. -/
  state_has_whole : ∀ s, isState s → ∃ e, isStateOf s e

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
