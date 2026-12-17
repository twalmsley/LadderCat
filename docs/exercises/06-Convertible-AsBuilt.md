# Session 6 exercises — Convertible · AsBuilt

## Paper

1. **One design, both modes.** What does `ConvertibleDesign.satisfies_of_arith` package? Why must realisability be proved alongside satisfaction?
2. **Tolerance boxes.** Sketch a 1D tolerance interval around a design length. Mark worst-case corners. Why is corner checking enough for the interval model used here?
3. **As-built implication.** State in one line: if measured values stay inside the tolerance design, then the individual still meets the open-interface requirements.

## Lean (optional)

`#check D0_satisfies` and `#check asBuilt_satisfies`. On paper, name which `td0_*_worst` facts feed the as-built theorem for D0-shaped tolerances.

## Check yourself

- Convertible bundles slide + hinge obligations.
- Conformant manufacture ⇒ requirement (under the stated tolerance model).
