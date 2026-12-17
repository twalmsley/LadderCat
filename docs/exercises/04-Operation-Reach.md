# Session 4 exercises — Operation · Reach

## Paper

1. **Guards as policy.** Write the `load` guard for extended and for A-frame in plain English. What goes wrong if `engagePin` is allowed while stowed?
2. **Inductive invariant.** State `Move.safe_preserved` as a property-based test: generator = one transition rule. What failed in the first model draft?
3. **Exact reachable set.** Why is `Reach ⇒ Safe` alone not enough? What does `reach_iff` add (completeness)? Classify: `⟨extended, 2, true⟩`, `⟨extended, 1, true⟩`, `⟨aFrame, 0, true⟩`.

## Lean (optional)

```lean
example : Reach ⟨.extended, 2, true⟩ := by decide
example : ¬ Reach ⟨.extended, 1, true⟩ := by decide
```

Weaken a `load` guard in `Operation.lean` and see which example breaks.

## Check yourself

- Safe is preserved one step at a time; Reach makes it unconditional from init.
- Exact characterisation prevents “vacuously safe because nothing moves”.
