# Coprime periods under mutual avoidance of two periodical species

Consider the [global fitness](arithmetic-fitness-model-of-periodical-species.md) of two periodical species for the fitness tuple $(1,1,-1,-1)$: each species has payoff $1$ when it emerges alone and $-1$ when both emerge.

1. Every pair $(c_1,c_2)$ of coprime periods $c_1,c_2\ge2$ is a [global fixed point](global-fixed-point-of-period-mutations.md) of the period mutations.
2. Infinitely many pairs $(c_1,c_2)$ that are not coprime are [$1$-fixed points](p-fixed-point-of-period-mutations.md).

## Proof sketch

Let $g=\gcd(c_1,c_2)$. By the [closed form of the global fitness](closed-form-of-the-global-fitness.md), $F_1=1-2g/c_2$ and $F_2=1-2g/c_1$. A change of $c_1$ keeps $c_2$ and $g\ge1$, so it cannot raise $F_1$ when $g=1$. The same holds for $c_2$ and $F_2$.

For the second part, take $c_1=30$ and $c_2=3596+26970\,n$ with integers $n\ge0$. Then $\gcd(30,c_2)=2$, while $\gcd(29,c_2)=29$, $\gcd(31,c_2)=31$, $\gcd(30,c_2-1)=5$ and $\gcd(30,c_2+1)=3$. So each change of one period by $1$ raises the greatest common divisor and lowers the fitness of the species that changes its period.

## Remarks

The tuple $(1,1,-1,-1)$ describes two species that do well alone and badly when they emerge together, as with shared predators or competition.

For the tuple $(1,1,-1,-1)$ a pair of periods $c_1,c_2\ge2$ is a global fixed point if and only if $\gcd(c_1,c_2)=1$: if $g=\gcd(c_1,c_2)>1$, the first species raises $F_1=1-2g/c_2$ by changing its period to $c_2+1$.

These remarks are not part of the formal statement.

## Sources

- Eric Goles, Ivan Slapničar and Marco A. Lardies, "Universal evolutionary model for periodical species", arXiv (2020), Section 2 (model, fitness tuples and $p$-fixed points), Proposition 3 and the appendix proofs, <https://doi.org/10.48550/arXiv.2010.00940>.
