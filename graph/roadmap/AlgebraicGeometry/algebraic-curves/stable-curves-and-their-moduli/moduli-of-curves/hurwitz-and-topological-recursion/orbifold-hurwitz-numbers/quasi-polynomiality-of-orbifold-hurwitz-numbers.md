# Quasi-polynomiality of orbifold Hurwitz numbers

Let $r\ge1$, $g\ge0$ and $n\ge1$ be integers with $2g-2+n>0$, and let $c=(c_1,\dots,c_n)$ be a tuple of residue classes modulo $r$ with $c_1+\dots+c_n=0$. There is a polynomial $Q_{g,c}\in\mathbb Q[m_1,\dots,m_n]$ of degree at most $3g-3+n$ such that, for all tuples $\mu=(\mu_1,\dots,\mu_n)$ of positive integers with $\mu_i$ in the class $c_i$ for every $i$, the [$r$-orbifold Hurwitz number](orbifold-hurwitz-numbers.md) is

$$
H_g^{[r]}(\mu)=\Big(2g-2+n+\frac{\mu_1+\dots+\mu_n}r\Big)!\;\prod_{i=1}^n\frac{\mu_i^{\lfloor\mu_i/r\rfloor}}{\lfloor\mu_i/r\rfloor!}\;Q_{g,c}(\mu_1,\dots,\mu_n).
$$

## Depends on

- [Orbifold Hurwitz numbers](orbifold-hurwitz-numbers.md)

## Proof depends on

- [Charged vacuum formula for double Hurwitz numbers](../charged-vacuum-formula-for-double-hurwitz.md)

## Expansion

The statement also follows from the Johnson–Pandharipande–Tseng formula, but here it is to be proved without that formula, which the recursion that uses this page serves to prove. First find the place of such a proof in P. Dunin-Barkowski, D. Lewanski, A. Popolitov and S. Shadrin, *Polynomiality of orbifold Hurwitz numbers, spectral curve, and a new proof of the Johnson–Pandharipande–Tseng formula*, Journal of the London Mathematical Society 92 (2015). A good expansion writes the numbers as vacuum expectations in the semi-infinite wedge space, conjugates the operators, and shows that the coefficients are polynomials.

## Sources

- P. Johnson, R. Pandharipande, and H.-H. Tseng, *Abelian Hurwitz–Hodge integrals*, Michigan Math. J. 60 (2011), pp. 171–198, [https://doi.org/10.1307/mmj/1301586310](https://doi.org/10.1307/mmj/1301586310), Theorem 1, which implies the statement.
