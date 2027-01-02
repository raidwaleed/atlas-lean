# Falconer's distance set conjecture

For a set $E\subseteq\mathbb R^d$ let $\Delta(E)=\{|x-y|:x,y\in E\}$ be its distance set, for the Euclidean norm. Falconer proved that $\Delta(E)$ has positive one-dimensional Lebesgue measure for every compact $E\subseteq\mathbb R^d$, $d\geq2$, with $\dim_{\mathrm H}E>(d+1)/2$, and used the integer lattice to construct, for every $s\leq d/2$, sets of Hausdorff dimension $s$ whose distance set is Lebesgue-null. Falconer's distance set conjecture asserts that the threshold is $d/2$:

$$
\dim_{\mathrm H}E>\frac d2\implies\mathcal L^1(\Delta(E))>0\qquad\text{for every integer } d\geq2 \text{ and every compact } E\subseteq\mathbb R^d .
$$

The dimension comparison is strict, with no claim at equality. By 2018 the threshold $(d+1)/2$ had been lowered to $4/3$ (Wolff) and then $5/4$ (Guth, Iosevich, Ou and Wang) in the plane, to $9/5$ in dimension three (Du, Guth, Ou, Wang, Wilson and Zhang), and to $d/2+1/4+o(1)$ for large $d$ (Du and Zhang).

W. Burstein, A. Iosevich and A. Yavicoli, *Falconer's conjecture through descent and chaining*, arXiv:2611.14867 (2026), claim a proof of this statement (not read; unverified).

**Status.** Conjectured; open as of L. Guth, A. Iosevich, Y. Ou and H. Wang, *On Falconer's distance set problem in the plane*, arXiv:1808.09346 (2018), §1, which states it as a conjecture together with the thresholds above. OpenAI's published material and the preprint above claim proofs; neither has been read or checked here.

## Depends on

- [Distance set](distance-sets/distance-set.md).
- [Hausdorff dimension](../dimension-functions-for-hausdorff-measures/hausdorff-dimension-function.md).

## Proof depends on

*Claimed argument (from the cited openai/math material; not read; unverified).*

The claimed all-dimensional proof uses a quantitative planar Furstenberg incidence estimate, distance-coordinate reductions, and summable multiscale error bounds. The earlier sufficient threshold $(d+1)/2$ does not give this bound.

## Expansion

*Claimed argument (from the cited openai/math material; not read; unverified).*

Specify the planar point-and-direction model with its scale, separation and nonconcentration data. Prove the finite multiscale incidence inequality first, then identify the reduction from distance measures in general dimension and the step turning it into positive length of the unpinned distance set.

## Sources

- L. Guth, A. Iosevich, Y. Ou and H. Wang, *On Falconer's distance set problem in the plane*, arXiv:1808.09346 (2018), <https://arxiv.org/abs/1808.09346>, §1 (the conjecture, Falconer's bound and lattice examples, and the thresholds known in 2018).
- W. Burstein, A. Iosevich and A. Yavicoli, *Falconer's conjecture through descent and chaining*, arXiv:2611.14867 (2026), <https://arxiv.org/abs/2611.14867> (not read; unverified).
- OpenAI, [comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FalconerAllDimensions.lean#L9-L16) and [formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/073.md).
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
