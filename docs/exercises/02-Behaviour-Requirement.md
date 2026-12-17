# Session 2 exercises — Behaviour · Requirement

## Paper

1. **Spec vs design.** A requirement is a *large* set of allowed port-value tuples; a design behaviour is a *small* set. Draw two nested ovals and mark one point outside the outer oval as a counterexample to satisfaction.
2. **Vacuous green.** Why does an empty design “satisfy” every requirement? What gate (`Realisable`) blocks that?
3. **Leafwise flow-down.** Fill the blanks: if every leaf meets its contract (`hparts`) and the contracts meet `R` (`hwhole`), then the real design meets `R` because evaluation is ________ (`eval_mono`).

## Lean (optional)

Open `Requirement.lean`. `#check Satisfies.of_leaves`. Sketch (in comments) which obligation is “supplier” vs “system architect”.

## Check yourself

- Satisfaction = inclusion of behaviours.
- Compositional satisfaction is assume-guarantee / DbC, not magic.
