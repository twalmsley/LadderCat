# ladder-cat

A Lean 4 + Mathlib model of the specification, requirements, design, manufacturing process,
as-built conformance and operation of a convertible ladder (A-frame, or extended to double
length by sliding two halves), using category-theoretic structure. The example is
deliberately small. The aim is a machine-checked demonstration that spec ↔ design ↔ process
↔ as-built traceability can be *proved*, not only drawn.

Requirements and dimensions are invented (EN 131-shaped). Physics is not modelled; only
arithmetic over millimetres. Physical facts (e.g. material strength) must enter as explicit
hypotheses so the trust boundary stays visible.

## Decisions (agreed in the design interview)

1. Several categories, linked by arrows between them; the links matter more than any one category.
2. Code lives here (outside the iCloud vault); prose lives in the vault.
3. Use Mathlib's vocabulary where it fits (`Preorder` as thin category, `Functor`, `Adjunction`);
   own lightweight, decidable definitions for the assembly operad and process category.
4. "Checked" = structural laws proved + arithmetic over ℕ proved; physical facts as hypotheses.
5. Sliding joint modelled with discrete pin positions, not a continuous offset.
6. Slice 1: extension-mode overlap (done, two levels). Slice 2: A-frame hinge/lock angle (done, two levels).
7. Minimal IES fragment as the semantic target (checked against IES Common 5.0.x `ies-common.ttl`).
8. Assembly = typed-port wiring operad (free syntax, `Asm`); no cospans yet.
9. Specs are *compositional*: the same operad acts on specs and on designs; satisfaction is
   inclusion and composes leafwise (`Asm.eval_mono`, `Satisfies.of_leaves`).
10. Primary arrow is **design → spec** (satisfaction). Allocation of requirements to parts is a
    relation, not a functor. Adjoints (free design for a spec) only where they exist.
11. Process = non-cartesian resource model (multisets of items with lengths, conservation proved).
    Bill of parts is a fold over the assembly; theorem: plan output covers BOM.
12. Operation = labelled transition system with a safety invariant, interpreted as IES `State`s.
13. Tolerances = intervals, worst-case checked; conformant as-built individual ⇒ requirement.
14. Configurations depend on the mode (stowed = nested + folded; extended = any pin hole, hinge
    folded; A-frame = nested, any lock detent), so that one design can have a folded hinge
    position without breaking the A-frame angle window.
15. Two kinds of requirement: constraints (every behaviour; upper-bound leaf contracts) and
    capabilities (some behaviour; lower-bound leaf contracts), dual by complement.

## Module map

| Module | Content | Category-theory reading |
|---|---|---|
| `Kinds` | `ProductKind` with `IsA` preorder | thin category (Mathlib `Preorder` ⇒ `Category`) |
| `Wiring` | `PortColor`, `Mates`, `Comp`, `Asm` | free coloured operad / wiring syntax; part-whole with interfaces |
| `Behaviour` | `Spec`, `Assign`, `Asm.eval`, `eval_mono` | a monotone (ordered) algebra over the operad |
| `Requirement` | `Satisfies`, `Realisable`, `of_leaves` | design → spec as leafwise ≤; compositional satisfaction |
| `Hierarchy` | `Asm.expand`, `eval_expand`, `Satisfies.of_expansion` | operadic composition law; satisfaction transfers down a level |
| `Joint` | `ladderPart_iff` | generic: a rigid rung forces both rails to the same socket value |
| `Slide` | overlap requirement, contracts, design, `d0_fine_satisfies` | slice 1: half-ladders are *derived* from rails and rung |
| `Hinge` | angle window, contracts, design, `h0_fine_satisfies` | slice 2, same method via `ladderPart_iff` |
| `Convertible` | `ConvertibleDesign.satisfies_of_arith` | both modes bundled |
| `AsBuilt` | tolerance boxes for both slices, `asBuilt_fine_satisfies`, `asBuilt_hinge_satisfies` | individual-level instance of the type-level design |
| `Algebra` | `WAlg`, `Asm.fold`, `WAlg.Hom`, `eq_fold`, `map_fold` | operad algebras; `Asm` is initial (universal property); evaluation, BOM, length are all folds |
| `Process` | multiset stock, `Step`, `Plan`, `Asm.bom`, `bom_expand`, `decomp_bom` | non-cartesian resource model; BOM as a fold that commutes with decomposition |
| `ProcessCat` | `Res` monoidal preorder, `lenFunctor`, `bomAlg`, `bom_eq_fold`, `totalLenHom`, `half_plan_morphism` | resource theory as Mathlib `MonoidalCategory`; length a monoidal functor; BOM a `WAlg` homomorphism |
| `Operation` | `Cfg`, `Move`, `Safe` | transition system; invariant preservation |
| `Galois` | `polarity_gc`, `mem_reqsOf_singleton`, `Asm.residual_gc`, `Slide.contract_le_residual` | satisfaction as a polarity (always); residuation at a leaf used once: weakest contract is a right adjoint |
| `Hidden` | `Asm.evalT`, `eval_iff_evalT`, `AllPorts`, `evalT_inv`, `HiddenOK.of_leaves` | tapped semantics: behaviours with the trace of hidden connect values; per-port leaf contracts propagate to every hidden value |
| `Capability` | `Capable`, `Capable.of_leaves`, `capable_iff_not_satisfies_compl`, `Asm.CanHide`, `canHide_iff_not_hiddenOK` | existential requirements: monotone in the design, lower-bound leaf contracts; dual to constraints by complement |
| `TappedExpand` | `evalTL_expand`, `evalT_lift`, `evalT_decompose`, `HiddenOK.of_expand`, `HiddenOK.expand_of`, `CanHide.expand_of_coarse` | composition law of the tapped semantics: fine hidden values = coarse hidden values plus those inside used decompositions |
| `Modes` | `ConvertibleDesign.configs`, `Mode.Holds`, `*_hidden_iff(_fine)`, `*_canHide_iff`, `modes_hold` | mode-dependent configurations; per mode a constraint and a capability on hidden joint values, exact at both levels |
| `Reach` | `Reach`, `Reach.safe`, `reach_iff` | safety on reachable configurations; exact decidable characterisation of the reachable set |
| `IES` | `IESFragment`, `KindInterp(.toFunctor)`, `kindAlg`, `PartsFidelity`, `OperationRealisation` | semantic target: kinds ↦ classes (functor of thin categories), assemblies ↦ part individuals, configurations ↦ `State`s |
| `IESModel` | `ladderIES`, `ladderKinds`, `innerHalfParts`, `ladderOps`, `Mode.Holds`, `modes_hold_D0`, `move_conform` | a concrete finite model of the fragment (axioms consistent); ties each operating mode to the assembly and requirement that support it |

## How hierarchy works

`Asm.expand σ` substitutes an assembly for every leaf. `eval_expand` says evaluating the
expansion equals evaluating the original with each leaf replaced by its decomposition's
evaluation. So a coarse design behaviour is *defined* as the behaviour of the fine assembly
(`Asm.coarsen`); the half-ladder's behaviour (both rails at the same pin) is proved from the
rails and rung (`halfIn_iff`, via `ladderPart_iff`), not assumed. The arithmetic obligation
sits at the lowest level; the contracts at the coarse level compose to the requirement, and
`Satisfies.of_expansion` carries the result down.

## Not done yet (roadmap)

- IES fragment is minimal: no events, powertypes, periods of time or 4D bounding states; the
  concrete model covers the inner half's parts only.
- `Mode.Holds .stowed` is `True` (no mode-specific requirement yet).
- Capabilities are single-behaviour (`∃ behaviour in C`). Properties about the *set* of
  behaviours ("at least n distinct pin positions") are not captured.
- The as-built (tolerance) theorem covers the open-interface requirements and has worst-case
  checks for stowed length and fold angle (`stowed_conformant`, `fold_conformant`), but is not
  yet assembled into a per-mode `Mode.Holds` for individuals.
- The inner decomposition values can only be bounded through the fine assembly. If an inner
  behaviour never occurs in any behaviour of the whole, it does not constrain the whole, so
  `HiddenOK.expand_of` has no converse for the inner part.
- Residuals for components used more than once (the rails in a half) do not exist as adjoints
  (`eval` is not union-preserving there); a relational/approximate treatment is open.
- Reachability is over one ladder with abstract lock counts; physical hazards (e.g. unlocking
  under load) are modelled only by the move guards.
- Further decomposition levels (rail as tube + end caps + pin holes), and a hinge/spreader
  component as a real leaf with its own contract.

## Build

    lake exe cache get
    lake build
