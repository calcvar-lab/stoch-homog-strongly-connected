# Stochastic homogenization of nonconvex singular integrals in strongly connected sets

Article, Lean 4 formalization and visual companion of the paper

> O. Anza Hafsa, M. L. Leghmizi, J.-P. Mandallena,
> *Stochastic homogenization of nonconvex singular integrals in strongly connected sets*.

The paper establishes the almost sure Γ(Lᵖ(O_ε, O))-convergence of nonconvex integral functionals
`∫_{O_ε(ω)} W_ε(ω, x, ∇u) dx` defined on random strongly connected sets `O_ε(ω)`, and applies it to
stochastic homogenization with random perforations, in the case of integrands with p-growth
and in the singular case where only the quasiconvexification has p-growth, which allows the
behavior `W(ω, x, ξ) → ∞` as `det ξ → 0` and the constraint `det ∇u ≠ 0`.

**Visual paper online:** https://calcvar-lab.github.io/stoch-homog-strongly-connected/visual-paper/

| Folder | Content |
| --- | --- |
| [`paper/`](paper/) | The article [`main.pdf`](paper/main.pdf), its LaTeX source [`main.tex`](paper/main.tex) and the bibliography [`SSCS-ref.bib`](paper/SSCS-ref.bib) |
| [`lean/`](lean/) | Lean 4 / Mathlib project `StochHomog`; correspondence with the article in [`lean/README.md`](lean/README.md) (in French) and [`lean/REGISTRY.md`](lean/REGISTRY.md) |
| [`visual-paper/`](visual-paper/) | Visual companion: open [`visual-paper/index.html`](visual-paper/index.html) |

## Compile the article

```sh
cd paper
pdflatex main && bibtex main && pdflatex main && pdflatex main
```

## Check the Lean formalization

Requires [elan](https://github.com/leanprover/elan); the toolchain (`leanprover/lean4:v4.33.0`),
Mathlib (`v4.33.0`) and the library
[`calcvar-lab/homogenization-beyond-convex-growth`](https://github.com/calcvar-lab/homogenization-beyond-convex-growth)
are pinned in `lean/lean-toolchain`, `lean/lakefile.toml` and `lean/lake-manifest.json`.

```sh
cd lean
lake exe cache get        # downloads the compiled Mathlib
lake build
lake env lean scripts/CheckAxioms.lean
```

The last command prints the axioms of the 168 declarations checked by
[`scripts/CheckAxioms.lean`](lean/scripts/CheckAxioms.lean), among them the complete forms of
the main results; each must depend only on `propext`, `Classical.choice` and `Quot.sound` (no
`sorry`, no `axiom`).

Every numbered statement of the article is proved in Lean (Remarks 2.1, 2.3 and 2.12, which only
comment on the text, are not formalized). The main results, with exactly the hypotheses of the
article, are in `lean/StochHomog/Final.lean`, `FinalWhom.lean`, `Prop211Full.lean`,
`Coro51Full.lean` and `Prop317Full.lean`:

| Article | Lean |
| --- | --- |
| Theorem 3.3 | `StochHomog.gammaConverges_complete` |
| Theorem 3.8 | `StochHomog.secondGammaConverges_complete` |
| Theorem 3.16 | `StochHomog.stochasticHomogenization_of_randomIntegrand_complete` |
| Theorem 3.19 | `StochHomog.stochasticHomogenizationSingular_of_randomIntegrand_complete` |
| Corollary 5.1 | `StochHomog.coro_5_1`, `StochHomog.coro_5_1_whom` |

Some file and declaration names (`Lemma313.lean`, `prop316_bounds`, …) date from an earlier
numbering of the article; the numbers of [`lean/README.md`](lean/README.md) and
[`lean/REGISTRY.md`](lean/REGISTRY.md) are those of the final version.

## View the visual paper

Open `visual-paper/index.html` in a browser (no server and no network access are needed). It is a
reading edition of the article: the text at three depths, previews of the cross-references, the
figures, the dependency atlas, the hypotheses across the paper and the Lean status of each result,
with links to the Lean files of this repository. After recompiling the article,
`cd visual-paper/build && python3 -I patch_paper.py && python3 -I build.py` regenerates
`visual-paper/data.js`; see [`visual-paper/README.md`](visual-paper/README.md).

## Licenses

* `paper/`: CC BY 4.0 ([`paper/LICENSE`](paper/LICENSE)).
* `lean/`: Apache License 2.0 ([`lean/LICENSE`](lean/LICENSE)); see [`lean/NOTICE.md`](lean/NOTICE.md).
* `visual-paper/`: CC BY 4.0 ([`visual-paper/LICENSE`](visual-paper/LICENSE)); KaTeX is
  redistributed under the MIT license ([`visual-paper/vendor/THIRD_PARTY_LICENSES`](visual-paper/vendor/THIRD_PARTY_LICENSES)).
