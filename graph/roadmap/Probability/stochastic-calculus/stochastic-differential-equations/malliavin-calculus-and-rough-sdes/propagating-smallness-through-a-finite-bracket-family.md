# Propagating smallness through a finite bracket family

Fix $m,n\ge1$, $T>0$ and an integer $d\ge0$. Start with labels $i=1,\ldots,m$ at depth zero. A label $w$ has children $jw$ for $0\le j\le m$, up to depth $d+2$. Let $Z_w$ be continuous adapted $\mathbb R^n$-valued processes on $[0,T]$ with full $1/4$-Hölder norms having moments of all positive orders. Suppose their starting values are deterministic and those at depths at most $d$ span $\mathbb R^n$. For a common $m$-dimensional Brownian motion in a filtration satisfying the usual conditions, assume the following Itô equations through depth $d$ inclusive:

$$
dZ_w=\left(Z_{0w}+\tfrac12\sum_{j=1}^m Z_{jjw}\right)ds+\sum_{j=1}^m Z_{jw}\,dB^j_s.
$$

Then for every $q>0$ and $0<\varepsilon<1$,

$$
\sup_{|v|=1} P\left(\sum_{i=1}^m\int_0^T |v^{\mathsf T}Z_i(s)|^2\,ds\le\varepsilon\right)\le C_q\varepsilon^q.
$$

The supremum is over deterministic directions. Only the depth-zero labels occur in the integral.

## Depends on

- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [The usual augmentation is complete and right-continuous](../../../martingales/stopping-times-and-martingale-problems/the-usual-augmentation-is-complete-and-right-continuous.md), for the usual conditions.
- [Multidimensional Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Localized Itô integral and integrals up to stopping times](../../it-integral/localized-ito-integral-and-integrals-up-to-stopp.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Span of a set of vectors](../../../../LinearAlgebra/bases-and-dimension/span.md)

## Proof depends on

- [A small path estimate for Itô processes with Hölder coefficients](a-small-path-estimate-for-ito-processes-with-holder-coefficients.md)
- [Markov's inequality](../../realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Additivity of the Itô integral for a pre-Brownian integrator](../../it-integral/ito-integral-add-of-is-pre-brownian-real.md)
- [Homogeneity of the Itô integral for a pre-Brownian integrator](../../it-integral/ito-integral-smul-of-is-pre-brownian-rea.md)
- [Strong progressivity of strongly adapted processes with continuous paths](../../../markov-chains/martingale-problems/strong-progressivity-from-continuous-paths.md)

## Expansion

An energy bound first makes the depth-zero projections small in supremum norm outside events of arbitrarily small polynomial probability. For each further generation use the small path estimate twice. The first application bounds the noise children and the corrected drift. The second, on each noise child, controls the repeated noise brackets. Subtract these to isolate the drift child. Stop when the initial spanning condition rules out simultaneous smallness.

## Sources

- The statement and argument are derived here.
