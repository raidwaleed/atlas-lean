# Hurwitz–Hodge integrals from the orbifold Lambert curve

Let $r\ge2$, $g\ge0$ and $n\ge1$ be integers with $2g-2+n>0$, and let $\omega_{g,n}$ be the correlator of the [$r$-orbifold Lambert curve](topological-recursion-for-orbifold-hurwitz-numbers.md) $x=\log z-z^r$, $y=z^r$, a rational multidifferential that is holomorphic near $z_1=\dots=z_n=0$. As on that page, the case $r=1$ is left out. For a tuple $\mu=(\mu_1,\dots,\mu_n)$ of positive integers whose sum is divisible by $r$ let

$$
I_g(\mu)=\int_{\overline{\mathcal M}_{g,n}(B\mathbb Z_r;-\mu)}\frac{\sum_{j\ge0}(-r)^j\lambda_j^{(1)}}{\prod_{i=1}^n(1-\mu_i\bar\psi_i)}
$$

be the integral of the [Hurwitz–Hodge classes](hurwitz-hodge-classes.md) $\lambda_j^{(1)}$ over the [stack of torsors](cyclic-torsors-on-stable-twisted-curves.md) whose monodromy at the $i$-th marking is the class of $-\mu_i$. Here $1/(1-\mu_i\bar\psi_i)$ stands for the finite sum $\sum_{k\ge0}\mu_i^k\bar\psi_i^k$ (the classes $\bar\psi_i^k$ vanish for $k>3g-3+n$), the classes are multiplied in the rational Chow ring of the stack, and the integral is the degree of the part of codimension $3g-3+n$, the dimension of the [stack](stack-of-cyclic-torsors-is-smooth-and-proper.md); the parts of other codimensions do not contribute. Near $z_1=\dots=z_n=0$, with $X_i=z_ie^{-z_i^r}$ and $\{t\}=t-\lfloor t\rfloor$,

$$
\omega_{g,n}(z_1,\dots,z_n)=\sum_\mu r^{\,1-g+\sum_i\{\mu_i/r\}}\prod_{i=1}^n\frac{\mu_i^{\lfloor\mu_i/r\rfloor}}{\lfloor\mu_i/r\rfloor!}\;I_g(\mu)\;\prod_{i=1}^n\mu_iX_i^{\mu_i}\,\frac{dX_i}{X_i},
$$

where the sum is over all such tuples $\mu$.

This statement does not mention Hurwitz numbers: it computes the correlators of one spectral curve.

## Depends on

- [Topological recursion for orbifold Hurwitz numbers](topological-recursion-for-orbifold-hurwitz-numbers.md)
- [Eynard–Orantin topological recursion](../eynard-orantin-topological-recursion.md)
- [Torsors under a cyclic group on stable twisted curves](cyclic-torsors-on-stable-twisted-curves.md)
- [The stack of cyclic torsors on twisted curves is smooth and proper](stack-of-cyclic-torsors-is-smooth-and-proper.md)
- [Hurwitz–Hodge bundles and their Chern classes](hurwitz-hodge-classes.md)

## Proof depends on

- [Eynard's intersection-number formula for topological recursion](../eynard-tautological-intersection-formula-for-tr.md)
- [Moduli of untwisted roots on stable pointed curves](../../tautological-ring/untwisted-roots-on-stable-pointed-curves.md)

## Expansion

First find the place of this result in D. Lewański, A. Popolitov, S. Shadrin and D. Zvonkine, *Chiodo formulas for the $r$-th roots and topological recursion*, Letters in Mathematical Physics 107 (2017), and compare the signs. A good expansion has a page for each of these steps:

- the local expansions of $dy$ and $B$ at the points with $z^r=\frac1r$, whose coefficients are values of Bernoulli polynomials;
- Chiodo's formula for the Chern character of the derived direct image of the universal root on the moduli of roots;
- the comparison of the integrals over the moduli of roots with those over the stack of torsors.

The two cited theorems together give the formula as well, by comparing coefficients, but this proof cannot be used where the formula serves to prove the Johnson–Pandharipande–Tseng formula.

## Sources

- P. Johnson, R. Pandharipande, and H.-H. Tseng, *Abelian Hurwitz–Hodge integrals*, Michigan Math. J. 60 (2011), pp. 171–198, [https://doi.org/10.1307/mmj/1301586310](https://doi.org/10.1307/mmj/1301586310), Theorem 1.
- N. Do, O. Leigh, and P. Norbury, *Orbifold Hurwitz numbers and Eynard–Orantin invariants*, Math. Res. Lett. 23 (2016), pp. 1281–1327, [https://doi.org/10.4310/MRL.2016.v23.n5.a3](https://doi.org/10.4310/MRL.2016.v23.n5.a3), Theorem 1.
