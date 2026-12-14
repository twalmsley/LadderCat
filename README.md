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
6. First vertical slice: extension-mode overlap. Second slice (not started): A-frame hinge/lock angle.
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

## Module map

| Module | Content | Category-theory reading |
|---|---|---|
| `Kinds` | `ProductKind` with `IsA` preorder | thin category (Mathlib `Preorder` ⇒ `Category`) |
| `Wiring` | `PortColor`, `Mates`, `Comp`, `Asm` | free coloured operad / wiring syntax; part-whole with interfaces |
| `Behaviour` | `Spec`, `Assign`, `Asm.eval`, `eval_mono` | a monotone (ordered) algebra over the operad |
| `Requirement` | `Satisfies`, `Realisable`, `of_leaves` | design → spec as leafwise ≤; compositional satisfaction |
| `Slide` | overlap requirement, contracts, design, `d0_satisfies` | slice 1, spec ↔ design |
| `AsBuilt` | tolerance boxes, `asBuilt_satisfies` | individual-level instance of the type-level design |
| `Process` | multiset stock, `Step`, `Plan`, `Asm.bom` | non-cartesian monoidal/resource model; BOM as fold |
| `Operation` | `Cfg`, `Move`, `Safe` | transition system; invariant preservation |
| `IES` | `IESFragment`, `OperationRealisation` | semantic target for the views |

## Not done yet (roadmap)

- Hierarchical decomposition: show `innerHalf` as an `Asm` of rails and rungs whose evaluated
  behaviour refines the leaf contract.
- Unify the process side with the operad: `Asm.bom` as an operad-algebra map into the
  multiset monoid; functor from the plan category into a Mathlib `MonoidalCategory`.
- Interpret `ProductKind` and `Asm` into `IESFragment` (functor-like), and the slide model
  into IES states.
- Galois connection between requirement lattice and set of designs.
- Slice 2: A-frame hinge and lock angle.
- Observability: requirements about quantities hidden by `connect` are stated on the *open*
  interface (as in `Slide.req`); a stated convention, not yet a theorem.
- Safety invariant reachability from the initial configuration.

## Build

    lake exe cache get
    lake build
