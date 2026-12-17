# Session 1 exercises — Kinds · Wiring

**Audience:** systems / software engineers  
**Time:** ~20 min paper, optional 15 min Lean

## Paper

1. **Kinds as types.** Draw the `IsA` diamond for `convertibleLadder` → `stepLadder` / `extensionLadder` → `ladder` → `artefact`. Mark one path Lean proves with `decide` and one that needs a chain (`.trans`).
2. **Typed ports.** A rail has ports `[rungSocket, slide, hinge]`. A rung has `[rungEnd, rungEnd]`. Which pairs may mate? Write one illegal mating and say why a typed netlist would reject it.
3. **Mode profiles.** For extension / A-frame / stowed, list which joint colours are *mated* vs *left open*. (One BOM, three feature-flag sets.)

## Lean (optional)

```lean
#check ProductKind.convertibleLadder
example : ProductKind.convertibleLadder ⟶ ProductKind.artefact := by
  -- fill using parent edges / IsA
  sorry
```

Replace `sorry` so `lake build` accepts it. Then change a parent edge in `Kinds.lean` and watch the example fail.

## Check yourself

- You can explain kinds without saying “category”.
- You can say why `Asm i` makes bad wiring a type error.
