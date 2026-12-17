# Session 7 exercises — Algebra · Process · ProcessCat

## Paper

1. **Many folds, one syntax.** Name three folds over `Asm` (evaluation, BOM, length). What does “`Asm` is initial / free” buy you as an engineer (`eq_fold`)?
2. **No cloning stock.** Why is a multiset resource model “non-cartesian”? Give a software twin (linear types, move semantics, inventory).
3. **Plan covers BOM.** State `plan_covers_bom` in English. What conservation law (`plan_conserves`) sits beside it? What would a cheating plan look like?

## Lean (optional)

`#check Asm.bom_eq_fold` and `#check half_plan_morphism`. Trace `half_length_balance` as “input length = useful + waste”.

## Check yourself

- Visitor / tagless-final intuition is enough for WAlg.
- Process proofs are about covering and conserving, not physics.
