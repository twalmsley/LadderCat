# Session 8 exercises — Galois · Hidden · Capability

**Dense session — budget extra time.**

## Paper

1. **Residual / budget.** End-to-end latency 100 ms; other stages use 70 ms. What is the residual for the last stage? When does `Asm.residual` *exist* as a right adjoint (`occ = 1`)? What is honestly *not* claimed for a twice-used part?
2. **Write a HiddenOK predicate.** For slide joints, write in English: “every hidden overlap satisfies `f`”. How does `HiddenOK.of_leaves` relate leaf contracts to that claim?
3. **∀ vs ∃.** Constraint: every behaviour OK. Capability: some behaviour OK. Give the De Morgan / complement slogan that turns one into the other (`canHide_iff_not_hiddenOK`).

## Lean (optional)

`#check Asm.residual_gc` and `#check Asm.canHide_iff_not_hiddenOK`. On paper, allocate a residual for `.innerHalf` on `Asm.halves` given a whole-ladder overlap requirement (qualitative is fine).

## Check yourself

- Polarity always exists; residuals only where the part is used once.
- Hidden values are the tracing story; capabilities are feature tests.
