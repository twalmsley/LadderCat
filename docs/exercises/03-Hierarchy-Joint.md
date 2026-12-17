# Session 3 exercises — Hierarchy · Joint

## Paper

1. **Expand then transfer.** In one sentence each: what does `Asm.expand` do to *syntax*? What does `eval_expand` say about *behaviour*? Why does that let you prove a coarse contract and inherit it at the fine level?
2. **No hand-written facade.** Why is `Asm.coarsen` safer than writing a separate coarse behaviour by hand?
3. **Rigid rung.** Explain `ladderPart_iff` as a SQL join: what is the shared key `s`, and what does “iff” buy you vs a one-way implication?

## Lean (optional)

`#check Asm.eval_expand` and `#check ladderPart_iff`. On paper, instantiate `ladderPart_iff` for the inner half (what are `x` and `y`?).

## Check yourself

- Hierarchy is inlining with a correctness law.
- The half’s behaviour is derived, not assumed.
