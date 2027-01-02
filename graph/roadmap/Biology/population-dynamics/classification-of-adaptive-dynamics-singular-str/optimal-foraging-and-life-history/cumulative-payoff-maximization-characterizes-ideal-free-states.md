# Cumulative payoff maximization characterizes ideal free states

Let $H\ge 1$ be an integer. A population of total density $M>0$ occupies a habitat with $H$ patches.
For each patch $i$, let $V_i:[0,\infty)\to\mathbb R$ be continuous and
strictly decreasing. A distribution $p\in\Delta_H$ has $p_i\ge 0$ and
$\sum_{i=1}^H p_i=1$. The payoff in patch $i$ is $V_i(Mp_i)$.

The cumulative payoff

$$
\Phi(p)=\sum_{i=1}^H\int_0^{p_i} V_i(Ms)\,ds
$$

is strictly concave on $\Delta_H$ and has a unique maximizer there.
A distribution $p$ maximizes $\Phi$ if and only if

$$
p_i>0\quad\Longrightarrow\quad V_i(Mp_i)=\max_{1\le j\le H}V_j(Mp_j)
\qquad(1\le i\le H).
$$

Thus there is exactly one ideal free distribution: every occupied patch
pays the same amount and no empty patch pays more. The payoffs need not
be differentiable or have a zero.

## Depends on

- [Standard simplex](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/simplex.md)
- [Probability distributions on a finite set](../../../../Probability/not-yet-classified/is-dist.md)
- [Ideal free distribution](../../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/ideal-free-distribution/is-ifd.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [The standard simplex is convex](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/convex-simplex.md)
- [Compactness of the standard simplex](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/is-compact-simplex.md)
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Derivative of an interval integral at the upper endpoint](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Sources

The maximization criterion, existence and uniqueness are derived here.
The references give the definition and historical context.

- R. Cressman and V. Křivan, Migration dynamics for the ideal free distribution, Am. Nat. 168 (2006), 384–397, section "The IFD Is an ESS" (p. 386, the definition of the IFD and equal payoffs) and online Appendix A, inequality (A1) (the evolutionary-stability inequality and its proof) (not read; unverified). Author copy with the appendixes: <https://fix.prf.jcu.cz/~krivan/clanky/CressmanKrivan-AmNat-2006all.pdf>. <https://doi.org/10.1086/506970>
- Original result: S. D. Fretwell and H. L. Lucas, On territorial behavior and other factors influencing habitat distribution in birds, Acta Biotheor. 19 (1969), 16–36 (not read; unverified). <https://doi.org/10.1007/BF01601953>

## Related topics

- [The IFD is an ESS](../../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/ideal-free-distribution/ifd-is-ess.md)
