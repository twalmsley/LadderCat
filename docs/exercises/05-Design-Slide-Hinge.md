# Session 5 exercises — Design · Slide · Hinge

## Paper

1. **Parameters.** List the numeric knobs on `SlideDesign` / `HingeDesign` that show up in arithmetic obligations (holes, pitch, overlaps, detents, angles, fold).
2. **Two-level proof.** Coarse: contracts on halves meet the open-interface requirement. Fine: rails+rung meet those contracts via `ladderPart_iff`. Draw the dependency arrows.
3. **Broken design.** Invent a slide design where some `overlapAt k < minOverlap`. Which theorem fails? Same for a hinge detent outside `[minAngle, maxAngle]`.

## Lean (optional)

`#check Slide.fine_satisfies` / `#check Hinge.fine_satisfies`. Change `D0`’s min overlap hypothesis and rebuild.

## Check yourself

- Arithmetic lives at the lowest level; contracts compose above.
- Both slices share the Joint pattern.
