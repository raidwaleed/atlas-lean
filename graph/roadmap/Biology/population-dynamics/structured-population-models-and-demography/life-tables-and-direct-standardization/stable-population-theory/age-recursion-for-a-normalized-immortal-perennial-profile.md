# Age recursion for a normalized immortal perennial profile

Count breeders just before reproduction each year. An immortal perennial produces a real
mean of $b > 0$ offspring each year from age one onwards. All offspring survive to breed
at age one. A profile $v$ is a nonnegative, summable [real sequence](../../../../../Analysis/sequences-and-series/limits-of-real-sequences/real-sequence.md)
of breeder counts $v_x$ at integer ages $x \ge 1$, with no last class. Its yearly update $T$ is

$$
(Tv)_1 = b\sum_{x=1}^{\infty} v_x, \qquad (Tv)_{x+1} = v_x \quad (x \ge 1).
$$

A profile is normalized if its total mass is one. Its update is then $(b,v_1,v_2,\ldots)$.
A growth factor is a nonnegative real number $\lambda$ such that $Tv=\lambda v$ for some
normalized profile $v$.

Every growth factor is positive. For each such profile and factor,

$$
\lambda v_1=b, \qquad \lambda v_{x+1}=v_x, \qquad v_x=b\lambda^{-x} \quad (x \ge 1).
$$

For a real $\lambda > 0$, the number $\lambda$ is a growth factor if and only if
$\sum_{x=1}^{\infty} b\lambda^{-x}$ converges to one. Whenever the series converges
to one, $v_x=b\lambda^{-x}$ defines a normalized profile with $Tv=\lambda v$.

## Depends on

- [Real sequences](../../../../../Analysis/sequences-and-series/limits-of-real-sequences/real-sequence.md)
- [Convergence of a series in order](../../../../../Analysis/sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md)

## Proof depends on

- [Closed form of a first-order affine recurrence](../../../../../Algebra/algebraic-identities/first-order-affine-recurrences/eq-pow-mul-add-geom-sum.md)

## Sources

- The profile characterization is derived here. The [life-history credits](README.md#life-history-credits) concern only the breeding conventions.
