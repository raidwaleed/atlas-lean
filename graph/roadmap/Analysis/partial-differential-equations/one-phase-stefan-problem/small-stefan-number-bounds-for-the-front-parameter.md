# Bounds for the front parameter of the one-phase Stefan problem

Let $\mathrm{St}>0$, and let $\lambda>0$ be the number with $\lambda e^{\lambda^2}\operatorname{erf}(\lambda)=\mathrm{St}/\sqrt\pi$, as in the [Neumann similarity solution](neumann-similarity-solution-of-the-one-phase-stefan-problem.md), whose front is $s(t)=2\lambda\sqrt{\alpha t}$. Then

$$
2\lambda^2e^{2\lambda^2/3}<\mathrm{St}<2\lambda^2e^{\lambda^2},
$$

and hence

$$
\frac{\mathrm{St}}2\,e^{-\mathrm{St}/2}<\lambda^2<\frac{\mathrm{St}}2 .
$$

In particular $\lambda^2/(\mathrm{St}/2)\to1$ as $\mathrm{St}\to0$. The time $X^2/(4\alpha\lambda^2)$ at which the front reaches a depth $X>0$ is longer than $X^2/(2\alpha\,\mathrm{St})$, by a factor less than $e^{\mathrm{St}/2}$.

## Depends on

- [Neumann similarity solution of the one-phase Stefan problem](neumann-similarity-solution-of-the-one-phase-stefan-problem.md), for $\lambda$ and the front
- [Gauss error function](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/erf.md)

## Proof depends on

- [Strict Jensen inequality for averages](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/strict-jensen-for-integrals.md), for the factor $e^{2\lambda^2/3}$

## Sources

- ATLAS, [Neumann similarity solution of the one-phase Stefan problem](neumann-similarity-solution-of-the-one-phase-stefan-problem.md), for the definition of $\lambda$ only. The bounds and their proof are derived here.
