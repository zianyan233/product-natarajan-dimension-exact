# The exact Natarajan dimension of a Cartesian product

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25554455.svg)](https://doi.org/10.5281/zenodo.25554455)

An independent answer to the **Natarajan branch** of Hanneke–Moran–Waknine,
[COLT 2024, Open Question 6](https://proceedings.mlr.press/v247/hanneke24c/hanneke24c.pdf#page=3).
See [the source lock](TARGET.md) and [the paper](paper/main.pdf).

Let (p(F)) be the largest Natarajan dimension of a nonempty subclass obtained
by fixing one label at one point. For nonempty classes on nonempty domains,
[
d_{m N}(Fotimes G)=
max{d_{m N}(F),d_{m N}(G),p(F)+p(G)}.
]
For fixed finite marginal dimensions (a,b), the possible values are exactly
the integers from (max{a,b,(a-1)_++(b-1)_+}) through (a+b).
The binary examples for (a=b=2) attain all three values (2,3,4).

The proof partitions any shattered set of pairs according to which label
components vary. Unless one factor varies across the entire set, each factor
is pinned at one point. The matching lower bound uses two slices meeting only
at an omitted center.

## Reproduce

- **Paper:** `tectonic --outdir paper paper/main.tex` (or run LaTeX twice).
- **Lean:** with Elan and Python 3 on macOS or Linux, run
  `./lean/build.sh setup`, `./lean/build.sh build`, then `./lean/build.sh check`.
  Lean and Mathlib revisions are pinned; both checks use the shared lock.
- **Exact replay:** `./verification/replay.sh`. This uses only the
  Python standard library; it computes the product dimensions directly.
- **Records:** [adversarial review](REVIEW.md), [exact replay](verify.log),
  [Lean build and axiom output](lean/build.log).

The paper and Lean artifact do not claim results for the graph dimension,
the Daniely–Shwartz dimension, or the other direct-sum questions. No
publication or author endorsement is implied.
