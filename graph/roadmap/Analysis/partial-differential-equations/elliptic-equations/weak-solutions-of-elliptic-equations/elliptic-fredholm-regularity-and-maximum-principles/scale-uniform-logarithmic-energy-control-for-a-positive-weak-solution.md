# Scale-uniform logarithmic energy control for a positive weak solution

Write $B_r(x)$ for the open ball of radius $r$ about $x$ in $\mathbb R^n$ and $B_r=B_r(0)$.
Let $v\in H^1(B_2)$ be a [weak solution](../is-weak-solution-on.md) of

$$
-\sum_{i,j=1}^n \partial_j(a^{ij}\partial_i v)+\sum_{i=1}^n b^i\partial_i v+cv=0
\quad\text{in } B_2.
$$

Suppose the coefficients are real and measurable and, almost everywhere on $B_2$,

$$
\sum_{i,j=1}^n a^{ij}\xi_i\xi_j\ge\theta|\xi|^2
\quad(\xi\in\mathbb R^n),\qquad |a^{ij}|,\ |b^i|,\ |c|\le\Lambda
$$

for constants $\theta>0$ and $\Lambda<\infty$. Assume $v\ge\varepsilon$ almost everywhere
for some $\varepsilon>0$. Then $w=\log v$ belongs to $H^1(B_2)$, and for every real Lipschitz
function $\eta$ with compact support in $B_2$,

$$
\int_{B_2}\eta^2|Dw|^2\,dx\le C\int_{B_2}(|D\eta|^2+\eta^2)\,dx.
$$

In particular, for $0<r\le1$ and $\overline{B_{2r}(x)}\subset B_2$,

$$
\int_{B_r(x)}|Dw|^2\,dy\le C r^{n-2}.
$$

The unit ball also satisfies $\int_{B_1}|Dw|^2\,dx\le C$. One constant $C>0$ depending only
on $n,\theta,\Lambda$ works in all three bounds, independently of $v$ and $\varepsilon$.

## Depends on

- [Weak solution of a divergence-form elliptic equation](../is-weak-solution-on.md)
- [Sobolev space $H^1(U)$](../mem-h1-on.md)

## Proof depends on

- [Sobolev space $H^1_0(U)$](../mem-h10-on.md)
- [Chain rule for Sobolev compositions](../../../../function-spaces/sobolev-spaces-and-variational-foundations/composition-and-truncation/chain-rule-for-sobolev-compositions.md)
- [Bounded Lipschitz representatives on Euclidean space](../../../../function-spaces/sobolev-embedding-theorem/lipschitz-representatives-and-gradient-length/bounded-lipschitz-representatives-on-euclidean-space.md)
- [Local smooth approximation of Sobolev functions by mollification](../../../../function-spaces/sobolev-spaces-and-variational-foundations/friedrichs-mollifier-sobolev-approximation.md)

## Expansion

Separate the admissibility of $\eta^2/v$ as a test function from the energy estimate.
Only the former may use bounds that depend on $\varepsilon$.

## Sources

- J. Moser, On Harnack's theorem for elliptic differential equations, *Comm. Pure Appl. Math.* 14 (1961), 577–591, <https://doi.org/10.1002/cpa.3160140329> (not read; unverified), for background on estimating the logarithm of a positive solution.
- The result in this form is derived here.
