# Yan's separation theorem in $L^1$

On a probability space $(\Omega,\mathcal F,\mathbb P)$, let $C$ be a convex cone in $L^1(\mathbb P)$, closed in the norm topology, with $-L^1_+\subseteq C$ and $C\cap L^1_+=\{0\}$. Then there is a bounded random variable $Z$ with $Z>0$ almost surely and $\mathbb E[Z]=1$ such that $\mathbb E[ZX]\le0$ for every $X\in C$.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Closed cones as nonnegative-scalar submodules](../../../Analysis/convex-analysis-and-variations/convex-cones-polars-and-convex-topology/closed-and-proper-convex-cones/closed-cones-as-nonnegative-scalar-submodules.md): in the real normed space $L^1$, the cone contains zero and is closed under addition and nonnegative scaling.
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Essential supremum of a function](../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md)

## Proof depends on

- [A bounded separator detected by one event](a-bounded-separator-detected-by-one-event.md): use all measurable $0\le Y\le1$ satisfying the cone inequalities and $E[Y]>0$. They form a nonempty family by taking $A=\Omega$, and for each positive-probability event $A$ one of them satisfies $E[Y\mathbf1_A]>0$.
- [Monotonicity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): $0\le Y\mathbf1_A\le Y\le1$, so a witness on $A$ has positive finite mean.
- [Constant functions are integrable on a finite measure space](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integrable-const.md): the constant one is integrable.
- [The dual of $L^1$ is $L^\infty$ for a σ-finite measure](../../../MeasureTheory/lp-spaces/duality-of-lp-spaces/dual-of-l1/l1-dual-sigma-finite.md): bounded witnesses have integrable products with indicators and with the constant one.
- [Homogeneity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md): form the density $Y/E[Y]$.
- [Integral of a nonnegative integrable function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md): its nonnegative integral is one.
- [Is Probability Measure with Density of lintegral eq one](../../bayesian-statistics/decision-theory/binary-unequal-cost-bayes-adapter/is-probability-measure-with-density-of-l.md): $P_Y$ with this density is a probability measure.
- [Absolute continuity of a measure with a density](../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/with-density-absolutely-continuous.md): $P_Y\ll\mathbb P$, and $P_Y(A)=\mathbb E[Y\mathbf1_A]/\mathbb E[Y]$.
- [Statistical experiment and dominated experiment](../../statistical-estimation/minimax-lower-bounds/comparison-of-statistical-experiments/statistical-experiments-and-decision-risk/statistical-experiment.md): the family $(P_Y)_Y$ on the original measurable space is dominated by $\mathbb P$.
- [Halmos–Savage countable domination lemma](../../statistical-estimation/minimax-lower-bounds/comparison-of-statistical-experiments/statistical-experiments-and-decision-risk/dominated-experiment-countable-domination.md): choose a countable subfamily $P_{Y_j}$ and positive weights $c_j$ of sum one such that the mixture has exactly the null events common to the whole family.
- [Bounded sums of nonnegative separators](bounded-sums-of-nonnegative-separators.md): use $Y_j$ themselves, not the normalized densities. The sum $W=\sum_j c_jY_j$ is at most one and satisfies the cone inequalities.
- [A nonnegative function with integral zero vanishes almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md): $W>0$ almost surely gives $\mathbb E[W]>0$.

## Expansion

If $A=\{W=0\}$, then each selected $Y_j$ vanishes on $A$. Hence $P_{Y_j}(A)=0$ for every $j$, so the mixture and therefore every $P_Y$ give $A$ mass zero. The eventwise separation result forces $\mathbb P(A)=0$. Thus $Z=W/\mathbb E[W]$ is bounded, is strictly positive almost surely and has mean one. The final positive scaling preserves every cone inequality.

The distinction between the two mixtures matters: $Y_j/\mathbb E[Y_j]$ need not share a uniform bound, whereas the $Y_j$ do. The argument separates in the norm topology of $L^1$, not the weak-star topology of $L^\infty$.

Source check: locate the theorem number and page in Yan's paper and compare its hypotheses with the norm-closed cone used here.

## Related results

- [Kreps–Yan separation in $L^\infty$](kreps-yan-separation.md): the form for weak-star closed cones in $L^\infty$, with an integrable density

## Sources

The theorem is derived here. The reference is for the theorem of this kind in $L^1$.

- J.-A. Yan, "Caractérisation d'une classe d'ensembles convexes de $L^1$ ou $H^1$", *Séminaire de Probabilités XIV*, Lecture Notes in Mathematics 784, Springer, 1980 (not read; unverified)
