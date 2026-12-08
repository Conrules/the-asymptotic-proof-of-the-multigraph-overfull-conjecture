# The Asymptotic Proof of the Multigraph Overfull Conjecture

Chengshuo Qiao, Zhijun Lu, and Qirui Ying

[Read the paper (PDF)](quarter-density-multigraphs.pdf)

[LaTeX source](quarter-density-multigraphs.tex) · [Document class](elsarticle-arxiv.cls)

## Build

With TeX Live, run:

~~~sh
latexmk -pdf -outdir=build quarter-density-multigraphs.tex
~~~

## Lean formalization

The [Lean project](lean/) includes the proofs of the quarter-density theorem for large multigraphs, the regular case, and the large-order Stiebitz threshold. See the [build and replay instructions](lean/README.md) for the pinned Lean toolchain and the Trellis and Chen–Folz–Shan dependencies used in the full proof replay.
