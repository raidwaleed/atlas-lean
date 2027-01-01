# Prime periods under competition of two periodical species

Consider the [global fitness](arithmetic-fitness-model-of-periodical-species.md) of two periodical species for the fitness tuple $(1,-1,-1,0)$.

1. No pair of periods is a [global fixed point](global-fixed-point-of-period-mutations.md) of the period mutations.
2. Every pair $(c_1,c_2)$ with $c_1$ prime and $2\le c_2<c_1-1$ is a [$1$-fixed point](p-fixed-point-of-period-mutations.md).

## Proof sketch

Let $c_1,c_2\ge2$ and $g=\gcd(c_1,c_2)$. By the [closed form of the global fitness](closed-form-of-the-global-fitness.md), $F_1=1-2g/c_2$ and $F_2=g/c_1-1$: the first species prefers a small $g$ and the second a large $g$.

If $g=1$, the second species raises its fitness by changing its period to $c_1$. If $g>1$, the first species raises its fitness by changing its period to $c_2+1$, which is coprime to $c_2$. So there is no global fixed point.

If $c_1$ is prime and $2\le c_2<c_1-1$, then $c_1$ is coprime to $c_2-1$, $c_2$ and $c_2+1$, because these are positive and smaller than $c_1$. So $g=1$, which is best for the first species, and a change of $c_2$ by $1$ does not change $F_2$.

## Sources

- Eric Goles, Ivan Slapničar and Marco A. Lardies, "Universal evolutionary model for periodical species", arXiv (2020), Section 2 (model, fitness tuples and $p$-fixed points), Proposition 1 and the appendix proofs, <https://doi.org/10.48550/arXiv.2010.00940>.
