# ladder-cat docs

Explainer deck for engineers who are not Lean / category-theory experts. One overview presentation covering all 23 modules, plus a plan for deeper per-module decks later.

## Deliverables

| File | What |
|---|---|
| `ladder-cat-overview.pptx` | Intro + every module (3–5 slides) + summary |
| `PLAN-per-module-presentations.md` | How to grow per-module presentations from this content |
| `tools/` | Generator (pptxgenjs), layouts, content data |

## Build

```bash
cd docs/tools
npm install          # once
node build.js --list
node build.js        # writes ../ladder-cat-overview.pptx
node build.js --only=Modes
node build.js --only=IES,IESModel --out=/tmp/ies.pptx
```

Optional render / contact sheets (LibreOffice + PyMuPDF via the local venv):

```bash
~/.grok/venvs/office/bin/python render.py ../ladder-cat-overview.pptx /tmp/lc-render 1-20
~/.grok/venvs/office/bin/python sheet.py /tmp/lc-render 1-20 /tmp/lc-sheet.png
```

## Layout

- `tools/content/intro.js` — title and framing (8 slides)
- `tools/content/partA.js` … `partG.js` — modules by part
- `tools/content/summary.js` — closing (5 slides)
- `tools/lib.js` — layouts, palette, fit warnings
- `tools/build.js` — assembly CLI

Content is data; layouts are code. Edit a module's slides in the matching `part*.js`, rebuild, fix any `[fit]` warnings printed by `build.js`.

## Audience notes

- Analogies prefer systems / software engineering (visitor, design-by-contract, CI, tracing, budgets).
- Category-theory names appear with an engineering twin; see the Rosetta stone summary slide.
- Lean is the source of truth: if `lake build` changes a theorem, update the slide `ref` and wording.
