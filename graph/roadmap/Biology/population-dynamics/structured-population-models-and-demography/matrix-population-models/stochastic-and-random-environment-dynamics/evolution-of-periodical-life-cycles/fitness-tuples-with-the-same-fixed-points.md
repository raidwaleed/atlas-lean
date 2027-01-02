# Fitness tuples of periodical species with the same fixed points

For a tuple $v=(\nu_1,\nu_2,\nu_3,\nu_4)$ of integers and an integer $p\ge0$, let $A_p(v)$ be the set of the pairs of periods that are [$p$-fixed points](p-fixed-point-of-period-mutations.md) for the [global fitness](arithmetic-fitness-model-of-periodical-species.md) of two periodical species with fitness tuple $v$. For every $p\ge0$,

$$
\begin{aligned}
A_p(-1,0,1,1)&=A_p(0,0,1,1)=A_p(-1,-1,1,1),\\
A_p(-1,1,1,1)&=A_p(0,1,1,1),\\
A_p(-1,1,1,-1)&=A_p(0,1,1,-1),\\
A_p(-1,1,1,0)&=A_p(0,1,1,0).
\end{aligned}
$$

## Proof sketch

By the [closed form of the global fitness](closed-form-of-the-global-fitness.md),

$$
F_1=\nu_1+(\nu_3-\nu_1)\frac{\gcd(c_1,c_2)}{c_2},\qquad F_2=\nu_2+(\nu_4-\nu_2)\frac{\gcd(c_1,c_2)}{c_1}
$$

for $c_1,c_2\ge1$. A change of $c_1$ changes $F_1$ only through $\gcd(c_1,c_2)$, and a change of $c_2$ changes $F_2$ only through $\gcd(c_1,c_2)$. So whether a change raises the fitness depends only on the signs of $\nu_3-\nu_1$ and $\nu_4-\nu_2$, and these signs agree for the tuples of each line.

## Sources

- Eric Goles, Ivan Slapničar and Marco A. Lardies, "Universal evolutionary model for periodical species", arXiv (2020), Section 2 (fitness tuples and classes, $p$-fixed points) and the appendix proofs, <https://doi.org/10.48550/arXiv.2010.00940>.
