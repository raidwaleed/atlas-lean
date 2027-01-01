# Fixed points of period mutations of bounded size

Let $F$ assign to every pair $(c_1,c_2)$ of natural numbers, the emergence periods of two species, a pair $(F_1(c_1,c_2),F_2(c_1,c_2))$ of rational numbers, their fitness. Let $p\ge0$ be an integer. A pair $(c_1,c_2)$ is called a $p$-fixed point of the period mutations when $c_1,c_2\ge2$ and

$$
\begin{aligned}
F_1(c,c_2)&\le F_1(c_1,c_2)&&\text{for all integers }c\ge2\text{ with }|c-c_1|\le p,\\
F_2(c_1,c)&\le F_2(c_1,c_2)&&\text{for all integers }c\ge2\text{ with }|c-c_2|\le p.
\end{aligned}
$$

So no change of one period by at most $p$, to a new period of at least $2$, raises the fitness of the species that changes it.

See [Global fixed points of period mutations](global-fixed-point-of-period-mutations.md) and [Global fitness of two periodical species](arithmetic-fitness-model-of-periodical-species.md).

## Remarks

The definition describes the pairs at which the following process stops: each species in turn proposes a new period, at least $2$, that differs from its own by at most $p$, and accepts it when this raises its own fitness.

For $p=0$ every pair with $c_1,c_2\ge2$ is a fixed point.

These remarks are not part of the definition.

## Sources

- Eric Goles, Ivan Slapničar and Marco A. Lardies, "Universal evolutionary model for periodical species", arXiv (2020), Section 2 (evolution algorithm and $p$-fixed points), <https://doi.org/10.48550/arXiv.2010.00940>.
