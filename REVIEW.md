# Adversarial review

## Source and scope

The proceedings explicitly list Natarajan dimension in Open Question 6.
Proposition 1 only brackets the value. This note determines the sharp
range for any pair of marginal dimensions and gives a formula that
determines the value for a given pair of classes. It does not exploit
the source's argument or notation, and does not claim to resolve other
dimensions in the question's list. See the source and open-status checks
in [TARGET.md](TARGET.md).

## Attempts to break the proof

| Objection | Check |
|---|---|
| Product points are distinct, but a projection might repeat. | Whenever a component varies, its site cannot coincide with another site whose label is required at the same time: keep the latter bit fixed and flip the former. Lean checks injectivity for any indexed marginal cube. |
| A product edge can vary in both components. | The upper bound assigns it to the first side only, not to both, and uses the second side only on the complement where the second component must vary. |
| A fiber might depend on the binary pattern. | The anchor is chosen from a coordinate whose two projected labels agree. Every full pattern has exactly the same required label at that anchor. |
| The upper bound case split might leave no anchor. | If a side varies everywhere, it gives a marginal cube of the full size and no pinned estimate is needed. Otherwise a constant projected component exists on each side. |
| A product of two fibers could impose incompatible choices on the crossing slices. | The fixed sites are excluded from their own shattered sets. The two slices are disjoint and agreement is automatic with the prescribed constant opposing labels. |
| Zero dimension or empty witness. | Nonempty classes and domains permit a size-zero pinned witness; the truncation in ((a-1)_+) matters. An empty domain/class is not silently included in the nonemptiness theorem. |
| Infinite dimensions or unattained unbounded suprema. | Every argument first operates on finite witnesses. If a term on the right is infinite, it supplies witnesses of unbounded finite size. Finite suprema of nonempty sets of natural sizes are attained. |
| The purported tight examples could have an extra degree of freedom. | In the full binary cube all unpinned sites vary independently; pinning fixes exactly one. Adding one permanently constant site leaves the dimension unchanged and permits pinning without losing any variable site. |
| The independent verifier could repeat the same proof error. | It materializes the product class and searches directly for a two-label box in each restriction. It computes the two fiber dimensions separately, and uses the formula only in the final comparison. |

## Evidence boundaries

The exact replay is finite and does not establish the general formula.
The universal proof is in the paper and the indexed-witness equivalence in
the Lean artifact covers arbitrary domains and labels. The review is an
internal adversarial audit, not external peer review.
