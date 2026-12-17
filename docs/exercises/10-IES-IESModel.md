# Session 10 exercises — IES · IESModel

**Ontology / semantic-target audience welcome; still no Lean required for paper.**

## Paper

1. **Fragment as interface.** List three axioms an `IESFragment` must obey (e.g. `member_up`, `state_has_whole`, `stateOf_isPartOf`). Which engineering twin is “schema contract + fixture”?
2. **KindInterp.** If `convertibleLadder ≤ artefact` in `ProductKind`, what must hold of their IES classes? Invent a *broken* map that would fail `mono`.
3. **Coverage honesty.** `reachable_conform` says every reachable config is a safe State of the ladder in a supported mode. Name two things the finite model does *not* claim (events? full-ladder parts fidelity?).

## Lean (optional)

`#check reachable_conform` and `#check modes_hold_D0`. Confirm the ontology reading reuses Modes rather than re-proving mode claims.

## Check yourself

- IES fragment is minimal and explicit about limits.
- Consistency via a finite model is a fixture test for the interface.
