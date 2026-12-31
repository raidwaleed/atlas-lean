# The coefficient field of a primitive form from primes away from a multiple of its level

Let $M,N$ be positive integers with $M\mid N$. Let $k\ge 2$ be an integer and $\chi$ a Dirichlet
character modulo $M$ with $\chi(-1)=(-1)^k$. Let
$g(z)=\sum_{n\ge 1} b_n q^n$, where $q=e^{2\pi i z}$, be a primitive form of type $(k,\chi)$ on
$\Gamma_0(M)$, normalized by $b_1=1$.

The coefficient field $K_g$ is a number field, and

$$K_g=\mathbb Q(b_n:n\ge 1)=\mathbb Q\bigl(b_p,\chi(p):p\text{ prime},\ p\nmid N\bigr).$$

Here $N$ may have prime factors that do not divide the level $M$ of $g$.

## Depends on

- [Primitive forms](../analytic-input-steps/proof-of-rankin-bound/primitive-forms-of-type-k-epsilon.md), for $g$ and its Fourier coefficients
- [Modular forms of type $(k,\chi)$](../modular-forms-of-type-k-epsilon.md), for the character convention

## Proof depends on

- [Hecke relations of a primitive form](../analytic-input-steps/proof-of-rankin-bound/euler-product-of-a-primitive-form.md), including the primes dividing $M$
- [Algebraicity of the Hecke eigenvalues](../analytic-input-steps/proof-of-the-integral-lattice-of-cusp-forms/hecke-eigenvalues-are-algebraic-integers.md), for finiteness over $\mathbb Q$
- [Primes in arithmetic progressions](../../../../distribution-of-primes/primes-in-progressions/dirichlet-density-primes-arithmetic-prog.md), for the values of $\chi$
- [Galois conjugates of Hecke eigenforms](../analytic-input-steps/proof-of-the-integral-lattice-of-cusp-forms/galois-conjugates-of-hecke-eigenforms.md), for coefficientwise conjugation
- [Fourier coefficients of a rescaled form](../../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/eisenstein-series-and-eisenstein-congruences/eisenstein-series/q-coeff-rescale-gamma1.md), for $q\mapsto q^d$ up to the factor $d^{k-1}$
- [Uniqueness from Fourier coefficients](../eq-zero-of-q-coeff-eq-zero.md)
- [Decomposition into dilates of primitive forms](primitive-form-decomposition-of-the-cusp-space.md), for uniqueness at the raised level
- [Finite Galois correspondence](../../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/finite-galois-correspondence.md), for fixed fields
- [Extension of subfield automorphisms](../../../../../FieldTheory/transcendental-extensions/extending-automorphisms-through-transcendence-ba/exists-ring-equiv-restrict-eq.md), for automorphisms of $\mathbb C$

## Expansion

A further expansion should isolate the formula for deleting the terms $b_nq^n$ with $\gcd(n,N)>1$
and the effect of dilation on the $g$-component in the decompositions at levels $M$ and $MN^2$.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*,
  Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530
  ([doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277)), §§1.3, 1.5–1.7, pp. 508–509, for the Fourier,
  character and Hecke conventions. The coefficient-field assertion is derived in the contributing change.
