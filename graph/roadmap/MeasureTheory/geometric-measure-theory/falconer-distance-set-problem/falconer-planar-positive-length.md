# Falconer's distance set conjecture in the plane

Falconer's distance set conjecture for $d=2$ asserts that every compact set of Hausdorff dimension greater than $1$ in the plane has a Euclidean distance set of positive Lebesgue length:

$$
\dim_{\mathrm H}E>1\implies\mathcal L^1(\{|x-y|:x,y\in E\})>0\qquad\text{for every compact } E\subseteq\mathbb R^2 .
$$

This is the positive-length assertion, not a separate assertion that the infimum of admissible thresholds is one. The best planar threshold known in 2018 was $5/4$ (Guth, Iosevich, Ou and Wang).

**Status.** Conjectured; open as of L. Guth, A. Iosevich, Y. Ou and H. Wang, *On Falconer's distance set problem in the plane*, arXiv:1808.09346 (2018), §1, which proves positive length above dimension $5/4$ and states the conjecture as open. Claimed proofs appeared in 2026, in W. Burstein, A. Iosevich and A. Yavicoli's preprint arXiv:2611.14867 (for all dimensions) and in OpenAI's published material (both not read; unverified).

## Depends on

- [Distance set](distance-sets/distance-set.md).
- [Planar threshold property](planar-falconer-threshold/planar-threshold-property.md).

## Proof depends on

*Claimed argument (from the cited openai/math material; not read; unverified).*

- [Falconer's distance set conjecture](falconer-half-dimension-sufficiency.md), via specialization to $d=2$.

## Proof strategy

*Claimed argument (from the cited openai/math material; not read; unverified).*

Use the claimed all-dimensional bound or separately prove the planar incidence-to-distance estimate. In the specialization identify the Euclidean model, normalize $2/2=1$ in the extended-real dimension convention, and keep compactness and the strict inequality.

## Consequences
If the conjecture holds, it is admissibility of the real threshold $1$, so the [least-threshold bound](planar-falconer-threshold/planar-distance-threshold-le-of-property.md) gives the upper bound $1$. Combined with [Falconer’s lower bound](falconer-s-measure-zero-distance-sets/lower-bound-falconer1985-holds.md), the planar distance threshold would then be exactly $1$.

## Sources

- L. Guth, A. Iosevich, Y. Ou and H. Wang, *On Falconer's distance set problem in the plane*, arXiv:1808.09346 (2018), <https://arxiv.org/abs/1808.09346>, §1 and Theorem 1.1 (the conjecture and the planar threshold $5/4$).
- W. Burstein, A. Iosevich and A. Yavicoli, *Falconer's conjecture through descent and chaining*, arXiv:2611.14867 (2026), <https://arxiv.org/abs/2611.14867> (not read; unverified).
- OpenAI, [comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PlanarFalconer.lean#L20-L22) and [formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/073.md).
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
