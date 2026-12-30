# Belyi covers of the modular curve $X(2)$ and their cusp charts

Let $X(2)=Y(2)\cup\{0,1,\infty\}$ be the [modular curve with its cusp discs](modular-curve-x2-and-its-cusp-discs.md) $B_\kappa=\dot B_\kappa\cup\{\kappa\}$ and their charts $z_\kappa:B_\kappa\to B(0,1)$ onto the open unit disc.

A **Belyi cover** of $X(2)$ is a nonconstant holomorphic map $\pi:Y\to X(2)$ of compact connected Riemann surfaces that is unramified over $Y(2)$. Its degree $\deg\pi$ is the number of points in the fibre over a point of $Y(2)$. The points of $Y$ over the cusps of $X(2)$ are the **cusps** of $Y$. For a cusp $y$ of $Y$ over $\kappa$ let $e_y$ be the ramification index of $\pi$ at $y$, that is, the multiplicity of $\pi$ at $y$.

1. For a cusp $y$ over $\kappa$ exactly one connected component $\dot V_y$ of $\pi^{-1}(\dot B_\kappa)$ has $y$ in its closure in $Y$. Every connected component of $\pi^{-1}(\dot B_\kappa)$ is the set $\dot V_y$ of exactly one cusp $y$ over $\kappa$.
2. The set $V_y=\dot V_y\cup\{y\}$ is open in $Y$, and there is a biholomorphic map $w_y:V_y\to B(0,1)$ with

    $$
    w_y(y)=0\qquad\text{and}\qquad w_y^{\,e_y}=z_\kappa\circ\pi|_{V_y}.
    $$

    It is unique up to multiplication by an $e_y$-th root of unity. The charts $(V_y,w_y)$ are the **cusp charts** of $Y$, and they form an atlas of $Y$.
3. For each $\kappa$ the sum of the $e_y$ over the cusps $y$ over $\kappa$ is $\deg\pi$. So $Y$ has at least $3$ and at most $3\deg\pi$ cusps.
4. Put $s_1=\sqrt{1/2}$, define $r_1$ by $r_1^{\deg\pi}=s_1$, and let $V_y^{r_1}=\{x\in V_y:|w_y(x)|<r_1\}$. Then $\tfrac12<r_1<1$, and $Y$ is the union of the sets $V_y^{r_1}$.
5. Let $f:Y\to\mathbb P^1(\mathbb C)$ be a nonconstant holomorphic map of compact connected Riemann surfaces that is unramified over $\mathbb P^1(\mathbb C)\setminus\{0,1,\infty\}$, and let [$\lambda:X(2)\to\mathbb P^1(\mathbb C)$](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-functions/lambda-identifies-x2-with-the-projective-line.md) be the isomorphism given by the modular lambda function. Then $\lambda^{-1}\circ f$ is a Belyi cover of $X(2)$ of the same degree as $f$.

## Depends on

- [The modular curve $X(2)$ and its cusp discs](modular-curve-x2-and-its-cusp-discs.md)
- [Multiplicity of a holomorphic map](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/multiplicity-and-ramification-of-holomorphic-map/multiplicity-at.md)
- [The modular lambda function identifies $X(2)$ with the projective line](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-functions/lambda-identifies-x2-with-the-projective-line.md), for item 5

## Proof depends on

- [Connected finite coverings of the punctured disc](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/finite-coverings-of-the-punctured-disc.md), for items 1 and 2
- [Local normal form of a holomorphic map](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/multiplicity-and-ramification-of-holomorphic-map/exists-eq-add-pow-multiplicity-at.md), for item 1
- [Riemann's theorem on removable singularities](../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/riemann-removable-singularity.md), for item 2

## Related results

- [`g ≤ deg π` for a map ramified above three points](belyi-covers-and-their-models/genus-le-degree-of-riemann-hurwitz.md): the count behind the bound of the genus of a Belyi cover by its degree

## Expansion

- Source check: compare the definition, the closure in item 1 and the numbers $s_1$ and $r_1$ with the places below.

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, §3.2, pp. 105–106 (atlas of $X(2)$, Definition 3.2.1, cusp charts), Definition 3.4.4, p. 110, and proof of Theorem 4.5.1, p. 122 (composition with $\lambda^{-1}$). The proofs of the five items are derived here.
