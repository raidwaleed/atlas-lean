# A small path estimate for Itô processes with Hölder coefficients

Fix $T>0$ and an $m$-dimensional Brownian motion $B$ for a filtration satisfying the usual conditions. Consider real processes

$$
Y_s=Y_0+\int_0^s a_u\,du+\sum_{j=1}^m\int_0^s b^j_u\,dB^j_u,\qquad 0\le s\le T,
$$

with $Y_0$ measurable at time zero and continuous adapted coefficients. Suppose the full $1/4$-Hölder norms of $Y,a,b$ have finite moments of all positive orders. The full norm on $[0,T]$ is the supremum norm plus the supremum of $|f(s)-f(u)|/|s-u|^{1/4}$ for distinct times, using Euclidean norms for vectors.

For every $q>0$ and $0<r<1$,

$$
P\bigl(\|Y\|_\infty\le r,\ \max(\|a\|_\infty,\|b\|_\infty)>r^{1/50}\bigr)\le C_q r^q.
$$

The constants can be chosen uniformly in any family with fixed $m,T$ and uniform bounds on those moments.

## Depends on

- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [The usual augmentation is complete and right-continuous](../../../martingales/stopping-times-and-martingale-problems/the-usual-augmentation-is-complete-and-right-continuous.md), for the usual conditions.
- [Multidimensional Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Localized Itô integral and integrals up to stopping times](../../it-integral/localized-ito-integral-and-integrals-up-to-stopp.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Strong progressivity of strongly adapted processes with continuous paths](../../../markov-chains/martingale-problems/strong-progressivity-from-continuous-paths.md)
- [Martingale property for progressive integrands](../../it-integral/martingale-ito-integral-of-is-progressiv.md)
- [Multidimensional Itô formula and covariation](../../it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Quadratic variation of continuous local martingales](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Quadratic sums converge to the bracket of a continuous local martingale](../../it-s-formula/quadratic-sums-converge-to-the-bracket.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Constant times are stopping times](../../../martingales/stopping-times-and-martingale-problems/constant-times-are-stopping-times.md)
- [The minimum of two stopping times is a stopping time](../../../martingales/stopping-times-and-martingale-problems/minimum-of-two-stopping-times.md)
- [Burkholder–Davis–Gundy inequalities for continuous local martingales](../continuous-semimartingales-bdg-and-girsanov/burkholder-davis-gundy-inequality.md)
- [Markov's inequality](../../realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Expansion

Apply Itô's formula to the square. On the small path event the martingale with integrand $Yb$ has small bracket unless the coefficient norm is large. Stop at a deterministic bracket level before using the maximal inequality. This bounds the energy of $b$. A second stopped estimate controls the primitive of $a$. Recover the two coefficients by averaging on intervals of length $r^{1/10}$, including one-sided intervals at the endpoints.

## Sources

- The statement and argument are derived here.
