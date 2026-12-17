# ladder-cat docs

Explainer decks for engineers who are not Lean / category-theory experts. One overview presentation covering all 23 modules, plus deeper per-module workshop decks generated from the same content.

## Deliverables

| File | What |
|---|---|
| `ladder-cat-overview.pptx` | Intro + every module (3–5 slides) + summary |
| `module-01-…` … `module-10-….pptx` | Ten workshop decks (overview slides + depth) |
| `PLAN-per-module-presentations.md` | Series order, depth template, success criteria |
| `exercises/` | One Markdown sheet per workshop session |
| `tools/` | Generator (pptxgenjs), layouts, content data |

## Build

```bash
cd docs/tools
npm install          # once
node build.js --list
node build.js                    # overview (depth slides excluded)
node build.js --deep --only=Modes
node build.js --sessions         # all 10 workshop decks with depth
node build.js --only=IES,IESModel --deep
```

Optional render / contact sheets (LibreOffice + PyMuPDF via the local venv):

```bash
~/.grok/venvs/office/bin/python render.py ../ladder-cat-overview.pptx /tmp/lc-render 1-20
~/.grok/venvs/office/bin/python sheet.py /tmp/lc-render 1-20 /tmp/lc-sheet.png
```

## Layout

- `tools/content/intro.js` — title and framing
- `tools/content/partA.js` … `partG.js` — modules by part (overview + `depth: true` slides)
- `tools/content/deepCommon.js` — shared factories for Rosetta / Lean tour / exercises
- `tools/content/summary.js` — closing for the overview
- `tools/lib.js` — layouts, palette, fit warnings
- `tools/build.js` — assembly CLI (`--deep`, `--only=`, `--sessions`)

Content is data; layouts are code. Edit a module's slides in the matching `part*.js`, rebuild, fix any `[fit]` warnings printed by `build.js`. Overview builds skip `depth: true` slides; workshop builds (`--deep` / `--sessions`) include them.

## Workshop series

| # | Deck | Modules | Focus |
|---|---|---|---|
| 1 | `module-01-Kinds-Wiring.pptx` | Kinds, Wiring | Vocabulary; typed wiring |
| 2 | `module-02-Behaviour-Requirement.pptx` | Behaviour, Requirement | Specs; leafwise satisfaction |
| 3 | `module-03-Hierarchy-Joint.pptx` | Hierarchy, Joint | Expansion; rigid rung |
| 4 | `module-04-Operation-Reach.pptx` | Operation, Reach | LTS; exact reachable set |
| 5 | `module-05-Design-Slide-Hinge.pptx` | Design, Slide, Hinge | Parameters; two slices |
| 6 | `module-06-Convertible-AsBuilt.pptx` | Convertible, AsBuilt | Both modes; tolerance ⇒ req |
| 7 | `module-07-Algebra-Process-ProcessCat.pptx` | Algebra, Process, ProcessCat | Folds; BOM; resources |
| 8 | `module-08-Galois-Hidden-Capability.pptx` | Galois, Hidden, Capability | Residuals; ∀ vs ∃ |
| 9 | `module-09-TappedExpand-Modes.pptx` | TappedExpand, Modes | Hidden expand; `modes_hold_D0` |
| 10 | `module-10-IES-IESModel.pptx` | IES, IESModel | Ontology fragment; model |

Matching exercise sheets live under `exercises/01-…` … `10-…`.

## Audience notes

- Analogies prefer systems / software engineering (visitor, design-by-contract, CI, tracing, budgets).
- Category-theory names appear with an engineering twin; see the Rosetta stone summary slide and per-module Rosetta depth slides.
- Lean is the source of truth: if `lake build` changes a theorem, update the slide `ref` and wording.
