# Prime periods under predation between two periodical species

Consider the [global fitness](arithmetic-fitness-model-of-periodical-species.md) $(F_1,F_2)$ of two periodical species for the fitness tuple $(-1,1,1,-1)$: the first species, the predator, gains when both emerge, and the second, the prey, loses.

1. No pair of periods is a [global fixed point](global-fixed-point-of-period-mutations.md) of the period mutations.
2. Let $c_1\ge2$ and let $c_2$ be a prime that divides none of $c_1-1$, $c_1$ and $c_1+1$. Then $(c_1,c_2)$ is a [$1$-fixed point](p-fixed-point-of-period-mutations.md), and $F_1(c_1,c_2)<0$.

## Remarks

The source's Proposition 4 prints for the second part the condition that $c_2$ is prime and $c_2\notin\{c_1-1,c_1+1\}$. In the second part it is not enough to require that the prime $c_2$ differs from $c_1-1$ and $c_1+1$. For $(c_1,c_2)=(5,3)$ the period $c_1+1=6$ is a multiple of $3$, and the change from $5$ to $6$ raises $F_1$ from $-1/3$ to $1$.

This is not part of the formal statement.

## Proof sketch

Let $c_1,c_2\ge2$ and $g=\gcd(c_1,c_2)$. By the [closed form of the global fitness](closed-form-of-the-global-fitness.md), $F_1=2g/c_2-1$ and $F_2=1-2g/c_1$: the first species prefers a large $g$ and the second a small $g$.

If $c_2\nmid c_1$, the first species raises its fitness by changing its period to $c_2$. If $c_2\mid c_1$, the second species raises its fitness by changing its period to $c_1+1$, which is coprime to $c_1$. So there is no global fixed point.

In the second part, $\gcd(c,c_2)=1$ for $c=c_1-1,c_1,c_1+1$, so a change of $c_1$ by $1$ does not change $F_1$, and $g=1$ is best for the second species. The prime $c_2$ is not $2$, because $2$ divides $c_1$ or $c_1+1$. So $c_2\ge3$ and $F_1=2/c_2-1<0$.

## Sources

- Eric Goles, Ivan Slapničar and Marco A. Lardies, "Universal evolutionary model for periodical species", arXiv (2020), Section 2 (model, fitness tuples and $p$-fixed points), Proposition 4 and the appendix proofs, <https://doi.org/10.48550/arXiv.2010.00940>.
