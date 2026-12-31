# Johnson–Pandharipande–Tseng formula for orbifold Hurwitz numbers

Orbifold Hurwitz numbers are, up to an explicit factor, integrals of Hodge classes over a stack of cyclic covers of stable curves.

Let $r\ge1$, $g\ge0$ and $n\ge1$ be integers with $2g-2+n>0$, and let $\mu=(\mu_1,\dots,\mu_n)$ be a tuple of positive integers whose sum $d$ is divisible by $r$. Let $b=2g-2+d/r+n$, let $H_g^{[r]}(\mu)$ be the [$r$-orbifold Hurwitz number](orbifold-hurwitz-numbers.md), and write $\{t\}=t-\lfloor t\rfloor$. Let $\overline{\mathcal M}_{g,n}(B\mathbb Z_r;-\mu)$ be the [stack of torsors under $\mathbb Z_r$](cyclic-torsors-on-stable-twisted-curves.md) whose monodromy at the $i$-th marking is the class of $-\mu_i$ in $\mathbb Z_r$, with the classes $\bar\psi_i$ and the [Hurwitz–Hodge classes](hurwitz-hodge-classes.md) $\lambda_j^{(1)}$.

**Theorem (Johnson, Pandharipande and Tseng).**

$$
H_g^{[r]}(\mu)=b!\;r^{\,1-g+\sum_{i=1}^n\{\mu_i/r\}}\prod_{i=1}^n\frac{\mu_i^{\lfloor\mu_i/r\rfloor}}{\lfloor\mu_i/r\rfloor!}\int_{\overline{\mathcal M}_{g,n}(B\mathbb Z_r;-\mu)}\frac{\sum_{j\ge0}(-r)^j\lambda_j^{(1)}}{\prod_{i=1}^n(1-\mu_i\bar\psi_i)}.
$$

Here $1/(1-\mu_i\bar\psi_i)=\sum_{k\ge0}\mu_i^k\bar\psi_i^k$, and the integral takes the part of codimension $3g-3+n$.

For $r=1$ this is the [ELSV formula](../elsv-formula-and-its-proof/elsv-formula-for-simple-hurwitz-numbers.md). For example, $H_0^{[2]}(2,1,1)=24$, $H_0^{[2]}(4,1,1)=384$, $H_0^{[2]}(2,2,2)=192$, $H_0^{[3]}(3,2,1)=54$, $H_0^{[2]}(1,1,1,1)=288$ and $H_1^{[2]}(2)=\frac12$.

## Depends on

- [Orbifold Hurwitz numbers](orbifold-hurwitz-numbers.md)
- [Torsors under a cyclic group on stable twisted curves](cyclic-torsors-on-stable-twisted-curves.md)
- [The stack of cyclic torsors on twisted curves is smooth and proper](stack-of-cyclic-torsors-is-smooth-and-proper.md)
- [Hurwitz–Hodge bundles and their Chern classes](hurwitz-hodge-classes.md)

## Proof depends on

- [Topological recursion for orbifold Hurwitz numbers](topological-recursion-for-orbifold-hurwitz-numbers.md)
- [Hurwitz–Hodge integrals from the orbifold Lambert curve](hurwitz-hodge-integrals-from-the-orbifold-lambert-curve.md)
- [The Ekedahl–Lando–Shapiro–Vainshtein (ELSV) formula](../elsv-formula-and-its-proof/elsv-formula-for-simple-hurwitz-numbers.md), which is the case $r=1$

## Expansion

First compare the statement with Theorem 1 of the cited paper: the paper states its theorem with more general ramification over $0$, and the sign of the monodromy and the choice of the character have to be matched.

For $r\ge2$ the formula follows from the pages on the recursion and on the Hurwitz–Hodge integrals, which are stated for $r\ge2$ only, by comparing the coefficients of two expansions of the same differentials. For $r=1$ it is the ELSV formula. The original proof is another route: it applies virtual localization to the stack of relative maps to the projective line with one orbifold point of order $r$, and needs that stack, its branch morphism and the contribution of the fixed locus over the orbifold point.

## Related topics

- [Virtual localization](../../../../../enumerative-geometry/virtual-classes/virtual-localization-sources/virtual-localization.md)

## Sources

- P. Johnson, R. Pandharipande, and H.-H. Tseng, *Abelian Hurwitz–Hodge integrals*, Michigan Math. J. 60 (2011), pp. 171–198, [https://doi.org/10.1307/mmj/1301586310](https://doi.org/10.1307/mmj/1301586310), Theorem 1.
