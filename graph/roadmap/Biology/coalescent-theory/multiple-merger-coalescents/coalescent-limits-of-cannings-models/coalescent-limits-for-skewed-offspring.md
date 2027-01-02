# Explicit skew-offspring models and their Λ-coalescent limits

Fix a sample of $n\ge 1$ distinct individuals from a population of size $N\ge\max(n,2)$. At each backward step, group the sampled lineages by common parent. Let $c_N$ be the probability that a given pair merges in one step. In the Cannings notation, if $\nu_1$ is the offspring count of one specified parent, then $c_N=\mathbb E[\nu_1(\nu_1-1)]/(N-1)$. The limits below concern the finite-dimensional distributions of the ancestral partition at steps $\lfloor t/c_N\rfloor$ for $t\ge 0$, starting from singletons. For $n=1$ the partition is constant.

**Supercritical sampling.** In the [supercritical sampling model](../sweepstakes-reproduction-coalescents/supercritical-sampling.md), take independent potential offspring counts with common law $X$ satisfying $\mathbb P(X>x)\sim Cx^{-\alpha}$ as $x\to\infty$, with $C>0$ and $\alpha\ge 1$. For $\alpha>1$ assume $1<\mathbb E[X]<\infty$. The relevant cases of the [supercritical sampling limits](../sweepstakes-reproduction-coalescents/supercritical-sampling-coalescent-limits.md) are the Kingman regime $\alpha\ge 2$ and the $\mathrm{Beta}(2-\alpha,\alpha)$ regime $1\le\alpha<2$, including the Bolthausen–Sznitman coalescent at $\alpha=1$.

**Modified Moran reproduction.** Fix $\gamma>0$ and $0<\psi<1$. Consider independent steps of the [Eldon–Wakeley model](../sweepstakes-reproduction-coalescents/eldon-wakeley-family-size.md) along a sequence $N\to\infty$ for which $N\psi$ is an integer at least $2$. The family size is $2$ in the ordinary event and $N\psi$ in the event of probability $N^{-\gamma}$. Eldon and Wakeley distinguish three regimes for mergers. On the pair clock the ancestral partition converges to the $\Lambda$-coalescent restricted to the sample, with

$$
\Lambda=\begin{cases}
\delta_\psi & 0<\gamma<2,\\
\displaystyle\frac{2\delta_0+\psi^2\delta_\psi}{2+\psi^2} & \gamma=2,\\
\delta_0 & \gamma>2.
\end{cases}
$$

Here $\delta_x$ is unit mass at $x$, and $\delta_0$ gives Kingman's coalescent. Each measure has total mass and pair rate $1$. With $\psi^2/c_N$ steps per unit time instead, the measure in each case is $\psi^2\Lambda$, including the mass at zero, and the pair rate is $\psi^2$.

**Integer family sizes.** For fixed $\psi$ the exact model uses only population sizes for which $N\psi$ is an admissible integer. The extension to any $0<\psi\le 1$ replaces $N\psi$ in the second event by integers $2\le m_N\le N$ with $m_N/N\to\psi$. With $c_N$ computed for these family sizes, the same limits hold on both clocks. This includes $m_N=N$ when $\psi=1$.

## Depends on

- [Family size in the Eldon–Wakeley model](../sweepstakes-reproduction-coalescents/eldon-wakeley-family-size.md)
- [Cannings model of a haploid population](../cannings-models/cannings-model.md)
- [Coalescence probability of a Cannings model](../cannings-models/coal-prob.md)
- [The supercritical sampling model](../sweepstakes-reproduction-coalescents/supercritical-sampling.md)
- [The Λ-coalescent rate matrix on partitions of a finite sample](../../coalescents/the-coalescent-rate-matrix-on-partitions-of-a-fi.md)
- [Kingman's coalescent](../../coalescents/merger-rate-dirac-zero.md)
- [The Beta-coalescent measure on the unit interval](../merger-rates-and-beta-coalescents/beta-lambda.md)

## Proof depends on

- [Coalescent limits of supercritical sampling with heavy-tailed potential offspring](../sweepstakes-reproduction-coalescents/supercritical-sampling-coalescent-limits.md)
- [The α = 1 Beta-coalescent measure is the uniform measure](../merger-rates-and-beta-coalescents/beta-lambda-one.md)
- [Merger probabilities are offspring factorial moments](merge-prob-mul-desc-factorial.md)
- [Marked items in a uniform random sample](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/marked-items-in-a-uniform-random-sample.md)
- [Pitman's merger rate](../../coalescents/merger-rate.md)
- [Pair merger rate of a Λ-coalescent](../../coalescents/merger-rate-two-two.md)
- [Convergence of Cannings ancestral partition chains for a fixed sample size](mohle-sagitov-fixed-n-cannings-partition-generat.md)

## Related results

- [Möhle–Sagitov conditions for a Λ-coalescent limit](mohle-sagitov-lambda.md)
- [Möhle–Sagitov limit of the lineage count of Cannings models](tendsto-lineage-matrix-pow.md): the limit for the number of lineages rather than the partition

## Expansion

1. For supercritical sampling, the exchangeable parent law and the asymptotics of $c_N$ for $\alpha=1$, $1<\alpha<2$, $\alpha=2$ and $\alpha>2$.
2. For $1\le\alpha<2$ and $0<x<1$, the comparison of the probability of a family occupying at least a fraction $x$ of the population with the Beta-coalescent event rate $x^{-\alpha}(1-x)^\alpha/(\alpha\Gamma(\alpha)\Gamma(2-\alpha))$ on the pair clock.
3. The merger conditions and identification of the limiting measure in the supercritical model.
4. For modified Moran reproduction, the one-step pair probability, the probabilities of mergers of each size, and the three limiting rate matrices on both clocks.

## Sources

- B. Eldon and J. Wakeley, [*Coalescent processes when the distribution of offspring number among individuals is highly skewed*](https://pmc.ncbi.nlm.nih.gov/articles/PMC1456405/), *Genetics* 172 (2006), 2621–2633, Methods and Results, Mathematical analysis of ancestral limit processes, discussion immediately before (4) for the clocks, paragraph after (7) for the model and paragraph immediately before Table 1 for the three merger regimes. The extension to $m_N/N\to\psi$, including $\psi=1$, is derived here.
- N. Berestycki, *Recent Progress in Coalescent Theory*, Ensaios Matemáticos 16 (2009), §3.2.1, (75), (77), Theorem 3.8 and Example 3 (not read; unverified), for the supercritical model and limits.
- J. Schweinsberg, *Coalescent processes obtained from supercritical Galton–Watson processes*, Stochastic Processes and their Applications 106 (2003), 107–139, Theorem 4 (not read; unverified), for the original supercritical sampling result.
