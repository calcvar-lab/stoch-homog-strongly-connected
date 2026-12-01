# Visual paper

Reading edition of the article [`../paper/main.pdf`](../paper/main.pdf). Open `index.html` in a
browser: no server and no network access are needed (the Lean links point to the files of the
repository on GitHub).

* `index.html`, `js/`, `css/`: the presentation, adapted from the visual papers of
  [`calcvar-lab/membrane-det-positive`](https://github.com/calcvar-lab/membrane-det-positive).
* `data.js`: the text of the article, its formulas rendered by KaTeX, the dependencies between the
  results and the Lean status of each result. Generated; do not edit by hand.
* `article.pdf`: a copy of [`../paper/main.pdf`](../paper/main.pdf), opened by the “Read PDF” button
  (a copy, so that the button works in every browser when the page is opened from the disk); copy
  `paper/main.pdf` here again after recompiling the article.
* `figures/`: the three TikZ figures of the article, as images.
* `vendor/katex/`: KaTeX (MIT license).

## Regenerate `data.js`

Requires Python 3 and Node (or macOS JavaScriptCore). Compile the article first, so that
`paper/main.aux` and `paper/main.bbl` exist:

```sh
cd paper && pdflatex main && bibtex main && pdflatex main && pdflatex main && cd ..
cd visual-paper/build
python3 -I patch_paper.py   # writes build.py from build.sychev.py
python3 -I build.py         # writes ../data.js
```

`build.sychev.py` is the generic builder; `patch_paper.py` adapts it to this article (environments,
hypothesis lists, macros, nicknames of the results, main results). `lean_map.json` gives, for each
numbered statement, its Lean status, its declarations with their file and line, and a note on the
formulation; it is the data of [`../lean/REGISTRY.md`](../lean/REGISTRY.md). Statements are keyed by
their LaTeX label, or by `kind-number` (for instance `remark-2.3`) when they have none.
