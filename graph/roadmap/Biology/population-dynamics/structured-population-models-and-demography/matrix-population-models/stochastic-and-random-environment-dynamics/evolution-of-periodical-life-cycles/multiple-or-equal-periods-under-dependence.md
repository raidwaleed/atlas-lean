# Multiple or equal periods under dependence of two periodical species

Consider the [global fitness](arithmetic-fitness-model-of-periodical-species.md) of two periodical species with periods $c_1,c_2\ge2$.

1. For the fitness tuple $(-1,0,1,0)$, every pair with $c_2\mid c_1$ is a [global fixed point](global-fixed-point-of-period-mutations.md) of the period mutations.
2. For the fitness tuple $(1,-1,1,0)$, every pair with $c_1\mid c_2$ is a global fixed point.
3. For the fitness tuple $(0,-1,1,0)$, every pair with $c_1=c_2$ is a global fixed point.

## Remarks

The tuple $(-1,0,1,0)$ describes a first species that does well only when both emerge, and a second species whose payoffs are all $0$.

For $(1,-1,1,0)$ the global fixed points are exactly the pairs $c_1,c_2\ge2$ with $c_1\mid c_2$, and for $(0,-1,1,0)$ they are exactly the pairs $c_1,c_2\ge2$ with $c_1=c_2$: for every other pair of periods of at least $2$ one of the species raises its fitness by taking the period of the other one.

These remarks are not part of the formal statement.

## Proof sketch

Let $g=\gcd(c_1,c_2)$ and use the [closed form of the global fitness](closed-form-of-the-global-fitness.md). For $(-1,0,1,0)$ we have $F_1=2g/c_2-1$ and $F_2=0$. For fixed $c_2$ the first is largest when $g=c_2$, that is, when $c_2$ divides $c_1$. For $(1,-1,1,0)$ we have $F_1=1$ and $F_2=g/c_1-1$, which for fixed $c_1$ is largest when $c_1$ divides $c_2$. For $(0,-1,1,0)$ we have $F_1=g/c_2$ and $F_2=g/c_1-1$, and both conditions hold when $c_1=c_2$.

## Sources

- Eric Goles, Ivan Slapničar and Marco A. Lardies, "Universal evolutionary model for periodical species", arXiv (2020), Section 2 (model, fitness tuples and $p$-fixed points), Proposition 1 and the appendix proofs, <https://doi.org/10.48550/arXiv.2010.00940>.
