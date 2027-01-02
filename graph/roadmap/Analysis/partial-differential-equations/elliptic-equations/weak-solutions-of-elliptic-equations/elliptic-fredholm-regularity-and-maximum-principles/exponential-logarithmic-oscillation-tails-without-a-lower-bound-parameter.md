# Exponential logarithmic oscillation tails without a lower-bound parameter

Let $B_r$ denote the open ball of radius $r$ about the origin in $\mathbb R^n$.
Suppose $v\in H^1(B_2)$ is a [weak solution](../is-weak-solution-on.md) of

$$
-\sum_{i,j=1}^n \partial_j(a^{ij}\partial_i v)+\sum_{i=1}^n b^i\partial_i v+cv=0
\quad\text{in } B_2.
$$

The coefficients are real and measurable. For some $\theta>0$ and $\Lambda<\infty$ assume
that almost everywhere on $B_2$,

$$
\sum_{i,j=1}^n a^{ij}\xi_i\xi_j\ge\theta|\xi|^2
\quad(\xi\in\mathbb R^n),\qquad |a^{ij}|,\ |b^i|,\ |c|\le\Lambda.
$$

Assume $v\ge\varepsilon$ almost everywhere for some $\varepsilon>0$. The mean

$$
k=\frac{1}{|B_1|}\int_{B_1}\log v\,dx
$$

is finite. There are constants $C,\alpha>0$ depending only on $n,\theta,\Lambda$ such that
for every $s>0$ the Lebesgue measure of the deviation set satisfies

$$
\bigl|\{x\in B_1:|\log v(x)-k|>s\}\bigr|\le C e^{-\alpha s}.
$$

In particular, this measure is at most $C'/s$ with $C'=C/\alpha$. None of these constants
depends on $v$ or $\varepsilon$.

## Depends on

- [Weak solution of a divergence-form elliptic equation](../is-weak-solution-on.md)
- [Sobolev space $H^1(U)$](../mem-h1-on.md)
- [Spatial mean](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/spatial-mean.md)

## Proof depends on

- [Scale-uniform logarithmic energy control for a positive weak solution](scale-uniform-logarithmic-energy-control-for-a-positive-weak-solution.md)
- [Poincaré–Wirtinger inequality on bounded connected C¹ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/poincare-wirtinger-inequality-on-domains.md)
- [Almost every point is a Lebesgue point, for doubling measures](../../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-points-almost-everywhere/ae-tendsto-average-norm-sub.md)
- [Linear lower bound for the exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md)

## Expansion

Separate the exponential estimate for oscillation about each cube's mean from the comparison
of those means with the mean on $B_1$.

## Sources

- J. Moser, On Harnack's theorem for elliptic differential equations, *Comm. Pure Appl. Math.* 14 (1961), 577–591, <https://doi.org/10.1002/cpa.3160140329> (not read; unverified), for background on estimating the logarithm of a positive solution.
- The result in this form is derived here.
