STATUS: SOLVED

**Target:** The Natarajan-dimension branch of Hanneke, Moran, and Waknine,
COLT 2024, Open Question 6, §3.2. See [TARGET.md](TARGET.md) for the
source, statement, and exclusion check.

**Result:** For nonempty classes on nonempty domains,
(d_N(F\otimes G)=\max\{d_N(F),d_N(G),p(F)+p(G)\}), where (p) is the
largest Natarajan dimension after fixing an attained label at one point.
The exact finite range is
([\max\{a,b,(a-1)_++(b-1)_+\},a+b]\cap\mathbb{Z}) for marginal
dimensions (a,b). All values are realized by finite binary classes.

**Acceptance evidence**
- [Complete proof](paper/main.pdf) and [editable LaTeX source](paper/main.tex);
  both PDF pages rendered and visually inspected.
- [Adversarial review](REVIEW.md).
- [Lean proof](lean/ProductNatarajan.lean) and [build/axiom log](lean/build.log).
  Build and direct check exited 0 under the shared lock. No proof gaps,
  warnings, or errors. The six printed axiom sets contain only
  `propext`, `Classical.choice`, and `Quot.sound`.
- [Exact verification](verification/check.py) and [replay log](verify.log):
  7,665 exhaustive products plus sharp-range examples, all passed.
- [SHA-256 manifest](verification/SHA256SUMS).

This is a local research artifact, not a publication or an institutional
acceptance. No push or email was performed.
