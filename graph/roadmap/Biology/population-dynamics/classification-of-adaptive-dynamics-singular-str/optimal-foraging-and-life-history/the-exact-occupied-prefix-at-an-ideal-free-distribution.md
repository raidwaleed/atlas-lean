# The exact occupied prefix at an ideal free distribution

Let $H\ge 1$ be an integer. Distribute a total density $M>0$ among $H$ patches.
For each patch $i$, let $V_i:[0,\infty)\to\mathbb R$ be continuous and
strictly decreasing. Patch $i$ pays $V_i(Mp_i)$ at a distribution
$p\in\Delta_H$ of nonnegative shares summing to one. Order the patches
by $r_i=V_i(0)$ so that $r_1\ge\cdots\ge r_H$, breaking ties arbitrarily.

Write $p^*$ for the unique ideal free distribution and $V^*$ for the
common payoff of its occupied patches. For some integer $1\le k\le H$,

$$
\{i:p_i^*>0\}=\{i:r_i>V^*\}=\{1,\ldots,k\}.
$$

Every patch with $r_i=V^*$ is empty. If $k<H$, then
$r_k>V^*\ge r_{k+1}$. If $k=H$, then $r_H>V^*$, including when $H=1$.

## Depends on

- [Standard simplex](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/simplex.md)
- [Ideal free distribution](../../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/ideal-free-distribution/is-ifd.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Cumulative payoff maximization characterizes ideal free states](cumulative-payoff-maximization-characterizes-ideal-free-states.md)

## Sources

The support criterion, including the equality case for empty patches,
is derived here. The reference is for the ideal free distribution convention.

- R. Cressman and V. Křivan, Migration dynamics for the ideal free distribution, Am. Nat. 168 (2006), 384–397, section "The IFD Is an ESS" (p. 386, the definition of the IFD and equal payoffs) (not read; unverified). <https://doi.org/10.1086/506970>
