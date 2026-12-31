# λ-adic representations attached to cuspidal eigenforms of weight at least two

Let $N \ge 1$, let $\varepsilon$ be a Dirichlet character mod $N$ and $k \ge 2$ an integer with $\varepsilon(-1) = (-1)^k$, and
let $f \ne 0$ be a cusp form of [type $(k, \varepsilon)$ on $\Gamma_0(N)$](../modular-forms-of-type-k-epsilon.md) that is an eigenvector of the
Hecke operators $T_p$, $p \nmid N$, with eigenvalues $a_p$. Let $K$ be a finite extension of $\mathbb{Q}$ containing the
$a_p$ and the $\varepsilon(p)$, let $\lambda$ be a finite place of $K$ with residue characteristic $\ell$, and let
$K_\lambda$ be the completion of $K$ at $\lambda$. Then there is a continuous semisimple representation
$\rho_\lambda \colon \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(K_\lambda)$, unramified outside $N\ell$, with

$$\operatorname{Tr}(F_{\rho_\lambda,p}) = a_p \qquad \text{and} \qquad \det(F_{\rho_\lambda,p}) = \varepsilon(p)\, p^{k-1} \qquad
\text{for every prime } p \nmid N\ell,$$

with the conventions of [Semisimple Galois representations with the same Frobenius polynomials](../image-of-galois-steps/equal-frobenius-polynomials-proof/semisimple-galois-representations-with-equal-frobenius-polynomials.md).

This is the cuspidal case of Théorème 6.1 of Deligne–Serre, which for a cusp form they attribute to Deligne, in a
special case, and to Langlands in general (Remarque 6.2). For a primitive form it is the case $k \ge 2$ of
[Diamond–Shurman's Theorem 9.6.5](../../exists-galois-rep-charpoly-frob.md).

## Depends on

- [Modular forms of type (k, ε) on Γ₀(N)](../modular-forms-of-type-k-epsilon.md), for the character convention
- [Hecke eigenvectors of type $(k,\varepsilon)$](../exists-hecke-operators-of-type-kepsilon.md), for cusp forms and the operators $T_p$
- [Decomposition of a semisimple module into simple modules](../../../../../Algebra/modules/simple-and-semisimple-modules/decomposition.md)
- [Equivalence with modules over the group algebra](../../../../../RepresentationTheory/representations-of-groups/representations-as-modules-over-monoid-algebras/equivalence-with-the-module-category.md)
- [Semisimple Galois representations with the same Frobenius polynomials are isomorphic](../image-of-galois-steps/equal-frobenius-polynomials-proof/semisimple-galois-representations-with-equal-frobenius-polynomials.md), for the conventions on unramified representations and Frobenius elements

## Proof depends on

- [Reduction to a primitive form](../analytic-input-steps/proof-of-rankin-bound/eigenforms-have-the-eigenvalues-of-a-primitive-form.md), for $g$ of type $(k,\varepsilon_M)$ at level $M\mid N$ with eigenvalues $a_p$ for $p\nmid N$
- [Hecke relations of a primitive form](../analytic-input-steps/proof-of-rankin-bound/euler-product-of-a-primitive-form.md), including the $U_p$ at $p\mid M$
- [The coefficient field of a primitive form](coefficient-field-of-a-primitive-form.md), for $K_g\subseteq K$
- [Galois representations attached to normalized eigenforms](../../exists-galois-rep-charpoly-frob.md), only for $k=2$ and $k\ge 3$, over $(K_g)_\mu$ at the place $\mu$ below $\lambda$
- [Characteristic polynomial in dimension two](../../../../../LinearAlgebra/linear-maps-and-duality/similarity-invariants-of-linear-maps/trace-and-determinant/charpoly-of-finrank-eq-two.md), for trace and determinant
- [Extension of scalars to a larger completion](extending-scalars-in-two-dimensional-galois-representations.md), for the semisimple representation over $K_\lambda$

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): Théorème 6.1, p. 520; Remarque 6.2, p. 521; §1.9, p. 510, for the
  primitive forms.
