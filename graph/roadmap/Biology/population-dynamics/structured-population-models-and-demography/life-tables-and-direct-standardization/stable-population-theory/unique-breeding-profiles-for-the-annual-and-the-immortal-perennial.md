# Unique breeding profiles for the annual and the immortal perennial

Count breeders just before reproduction each year. All offspring survive to breed at age one.
An annual produces a real mean of $B \ge 0$ offspring at age one and dies. Its update is the
one-class [Leslie matrix](../../leslie-matrix-model/leslie-matrix.md) $[B]$. An immortal
perennial produces a real mean of $b > 0$ offspring every year from age one onwards. Its
[age update](age-recursion-for-a-normalized-immortal-perennial-profile.md) counts offspring
in the first class and moves every breeder to the next age, with no last class.

A normalized profile gives nonnegative real counts by age with sum one. A growth factor
is a nonnegative real number $\lambda$ for which the update multiplies some normalized
profile by $\lambda$.

Each model has a unique growth factor and a unique normalized profile for that factor.
The annual has growth factor $B$ and profile $(1)$, including when $B=0$. The perennial
has growth factor $b+1$ and profile

$$
v_x = \frac{b}{(b+1)^x} \qquad (x = 1,2,\ldots).
$$

For every trial value $\lambda > 1$, the perennial's series converges with sum

$$
\sum_{x=1}^{\infty} b\lambda^{-x} = \frac{b}{\lambda-1}.
$$

## Depends on

- [Leslie matrix](../../leslie-matrix-model/leslie-matrix.md)
- [Age recursion for a normalized immortal perennial profile](age-recursion-for-a-normalized-immortal-perennial-profile.md)

## Proof depends on

- [Discrete Euler–Lotka equation for the annual when the growth factor is nonzero](../../leslie-matrix-model/sum-fertility-mul-survivorship-div-pow-e.md)
- [Tail of a geometric series](../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md)
- [Growth factor of the immortal perennial](../../life-tables/perennial-has-sum-iff.md)

## Sources

- The profile comparison and series evaluation are derived here. The [life-history credits](README.md#life-history-credits) concern only the breeding conventions.
