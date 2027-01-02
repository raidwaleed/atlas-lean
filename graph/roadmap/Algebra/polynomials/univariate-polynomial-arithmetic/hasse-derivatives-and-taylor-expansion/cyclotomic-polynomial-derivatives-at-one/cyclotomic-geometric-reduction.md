# Möbius reduction of cyclotomic logarithmic derivatives to geometric sums

For an integer $n\ge 2$ let $\Phi_n(X)$ be the monic polynomial with the primitive complex $n$th roots of unity as its simple roots and no others. For $d\ge 1$ put $P_d(X)=\sum_{a=0}^{d-1}X^a$. Write $L_k(f)$ for the $(k-1)$st ordinary derivative of $f'/f$.

For every integer $k\ge 1$ the following identity holds in $\mathbb C(X)$:

$$
L_k(\Phi_n)=\sum_{d\mid n}\mu(n/d)L_k(P_d),
$$

where the sum uses positive divisors and $\mu$ is the Möbius function. Both sides can be evaluated at $1$: $P_d(1)=d$ and $\Phi_n(1)\ne 0$.

More generally, let $K$ be any field, and let $\Phi_n$ be the $n$th cyclotomic polynomial over $K$. The identity holds in $K(X)$, also for $k=0$, where $L_0$ is read as $L_1$, and $P_d(1)$ is the image of $d$ in $K$, which may be zero. If $K$ has characteristic zero, then $\Phi_n(1)$ and all $P_d(1)$ are nonzero, so that every term of the identity can be evaluated at $1$. This extension is derived here.

## Proof sketch

The proof uses:

- The factorization of the geometric sum into cyclotomic polynomials (`Polynomial.prod_cyclotomic_eq_geom_sum` in Mathlib).

## Informally uses

- [Cyclotomic polynomial via the primitive complex roots](../../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/cyclotomic-polynomial.md)
- [Logarithmic derivative of a product](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/logarithmic-derivative-of-a-product.md)

## Sources

- A. Herrera-Poyatos and P. Moree, [*Coefficients and higher order derivatives of cyclotomic polynomials: old and new*](https://doi.org/10.1016/j.exmath.2019.07.003), *Expositiones Mathematicae* **39** (2021), no. 3, 309–343. Locations in [arXiv:1805.05207v2](https://arxiv.org/pdf/1805.05207v2): §2.2, (2.2)–(2.4) and Lemma 2.2, p. 5; §3, (3.2), p. 10.
