# Session 9 exercises — TappedExpand · Modes

**Headline theorem session: `modes_hold_D0`.**

## Paper

1. **Fine vs coarse hidden values.** After expand, fine hidden values = coarse hidden values **plus** values inside substituted parts. What do `HiddenOK.of_expand` / `expand_of` say about transferring constraints across that cut?
2. **Mode.Holds.** For each mode (stowed / extended / A-frame), list the conjuncts: realisability, open-interface satisfies (if any), HiddenOK, CanHide (if any).
3. **Dshort.** Why can a design pass every overlap *constraint* (`≥ minOverlap`) and still fail as an extension ladder? Which existential check catches it (`≤ reachOverlap`)?

## Lean (optional)

```lean
#check modes_hold_D0
-- sabotage: raise minOverlap or lower reachOverlap in the design constants, then:
-- lake build
```

Restore constants afterward. Optional: discharge a tiny `decide`/`omega` goal on a numeric fact used by `modes_hold`.

## Check yourself

- Exact iff theorems give teeth to negative tests.
- Capabilities are not optional decoration — Dshort proves why.
