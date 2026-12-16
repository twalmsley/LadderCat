# Plan: per-module presentations

This overview deck (`ladder-cat-overview.pptx`) is the skeleton. Each Lean module later gets a deeper presentation generated from the same content pipeline, then expanded.

## Goals

- One short deck per module (or tight pair: e.g. IES + IESModel), aimed at the same audience: systems / software engineers without Lean or CT background.
- Same visual system and analogies as the overview; more code, more negative tests, optional Lean walkthrough.
- Content stays data-driven: overview slides live in `tools/content/*.js`; per-module decks start from `--only=` and grow in place or in sibling files.

## Pipeline (already in place)

```bash
cd docs/tools
node build.js --list
node build.js                                    # full overview → ../ladder-cat-overview.pptx
node build.js --only=Wiring,Behaviour            # → ../module-Wiring-Behaviour.pptx
node build.js --only=Modes --out=/tmp/modes.pptx
```

Render / QA (local):

```bash
~/.grok/venvs/office/bin/python render.py <pptx> /tmp/render <range>
~/.grok/venvs/office/bin/python sheet.py /tmp/render <range> /tmp/sheet.png
```

## Suggested series order

Follow dependency order (same as parts A–G), but group for ~45–60 min sessions:

| Session | Modules | Focus |
|---|---|---|
| 1 | Kinds, Wiring | Vocabulary: kinds as types; assembly as typed wiring |
| 2 | Behaviour, Requirement | Specs, satisfaction, leafwise composition |
| 3 | Hierarchy, Joint | Expansion; rigid rung forces equal sockets |
| 4 | Operation, Reach | LTS, safety invariant, exact reachable set |
| 5 | Design, Slide, Hinge | Parameters; extension and A-frame slices |
| 6 | Convertible, AsBuilt | One design both modes; tolerance ⇒ requirement |
| 7 | Algebra, Process, ProcessCat | Folds; BOM; monoidal resources |
| 8 | Galois, Hidden, Capability | Residuals; ∀ vs ∃; duality |
| 9 | TappedExpand, Modes | Fine/coarse hidden values; `modes_hold_D0` |
| 10 | IES, IESModel | Ontology fragment; finite model; `reachable_conform` |

Sessions 8–9 are the densest; budget extra time or split Modes alone.

## Depth per module deck

Each per-module deck should contain:

1. **Title + question** — reuse the module `question` from content.
2. **Overview slides** — the 3–5 slides already in the overview (via `--only=`).
3. **Deepening block** (new content, ~5–10 slides):
   - Full theorem statements (not abbreviated).
   - Proof sketch in plain language (what Lean is checking, not tactic scripts).
   - At least one **failed** design or counterexample where the module bites.
   - Where CT vocabulary appears: one Rosetta slide linking to the summary glossary.
4. **Lean tour** (optional, ~3 slides or a live demo):
   - Where the file lives; how to `#check` / `#eval` the headline theorem.
   - What breaks if you edit a number (rebuild fails).
5. **Exercises** (1–2):
   - Paper: allocate a residual / write a HiddenOK predicate.
   - Lean (optional): discharge a small `decide`/`omega` goal on a variant of D0.
6. **Closing** — what this module enables next; open edges that touch only this file.

## Content authoring rules

- Keep analogies from SE/software (visitor, DbC, CI, tracing, budgets). Do not introduce CT terms without the Rosetta column.
- Every slide: `ref` to Lean lines; speaker `notes`; one `analogy`.
- Prefer exactness theorems and negative tests over motivational prose.
- When Lean changes, update the matching `content/*.js` entry and rebuild; do not fork a second narrative in Markdown slides.
- New deep slides: either extend the module's `slides` array with a `depth: true` flag (filter later), or add `content/deep/<Module>.js` required only by a `--deep` build flag. Prefer the flag-on-same-array approach so `--only=Modes` can grow without a second source of truth.

## Implementation checklist (later work)

- [ ] Add `depth` (or similar) flag on slides; `build.js --deep` includes them.
- [ ] Speaker-notes export (PDF or Markdown) for facilitators.
- [ ] One worked example deck end-to-end: **Modes** (largest file, strongest headline theorem).
- [ ] Second example: **IES + IESModel** (ontology audience).
- [ ] Exercise sheets as Markdown under `docs/exercises/`.
- [ ] Optional: short loom / recording script per session (5 bullets from `notes`).
- [ ] Keep README roadmap and summary "not claimed" slide in sync when edges close.

## Success criteria

- An engineer who attended sessions 1–6 can explain satisfaction, hierarchy and as-built without reading Lean.
- An engineer who attended 7–10 can explain ∀/∃ requirements, residuals-where-they-exist, and what the IES fragment does and does not cover.
- Every claim on a slide still matches `lake build` with 0 `sorry`.
