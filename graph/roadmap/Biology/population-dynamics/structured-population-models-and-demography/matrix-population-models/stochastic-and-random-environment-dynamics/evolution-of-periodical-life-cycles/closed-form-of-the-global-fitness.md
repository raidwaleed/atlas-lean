# Closed form of the global fitness of two periodical species

Let $c_1,c_2\ge1$ be natural numbers, let $\nu_1,\nu_2,\nu_3,\nu_4$ be integers, and write $g=\gcd(c_1,c_2)$. The [global fitness](arithmetic-fitness-model-of-periodical-species.md) of two species with periods $c_1$ and $c_2$ for the fitness tuple $(\nu_1,\nu_2,\nu_3,\nu_4)$ is

$$
F_1(c_1,c_2)=\frac{\nu_1(c_2-g)+\nu_3\,g}{c_2},\qquad F_2(c_1,c_2)=\frac{\nu_2(c_1-g)+\nu_4\,g}{c_1}.
$$

## Proof sketch

In the years $1,\dots,c_1c_2$ the first species emerges $c_2$ times and the second $c_1$ times, and they emerge together $g$ times: see [Numbers of emergences of two periodical species](emergences-of-two-periodical-species.md). So the first species emerges alone $c_2-g$ times and the second alone $c_1-g$ times.

## Sources

- Eric Goles, Ivan Slapničar and Marco A. Lardies, "Universal evolutionary model for periodical species", arXiv (2020), Section 2 (model), <https://doi.org/10.48550/arXiv.2010.00940>.
