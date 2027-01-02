# Splitting off the least slope of a φ-module over K_0

Let $k$ be a perfect field of characteristic $p$, $W = W(k)$, $K_0 = W[1/p]$, and let $D \ne 0$ be a $\varphi$-module over $K_0$ of dimension $l$ with its subspaces $D^\mu$, $\mu \in \mathbb{Q}$, as on [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md). For $\mu = d/h$ with $d \in \mathbb{Z}$, $h \ge 1$, a $\varphi$-module $E$ is *pure of slope $\mu$* if it has a $W$-lattice $N$ with $p^{-d}\varphi^h(N) = N$. Then:

1. among the rational numbers $\mu$ with $D^\mu = D$ there is a largest one, $a$, and its denominator is at most $l$;
2. there are unique $\varphi$-submodules $P, Q$ of $D$ with $D = P \oplus Q$ such that $P \ne 0$ is pure of slope $a$ and $Q = D^\mu$ for some rational $\mu > a$;
3. $Q = D^\mu$ for all rational $\mu$ with $a < \mu \le a + \frac{1}{lh}$, where $a = d/h$ in lowest terms, and $a \dim_{K_0} P \in \mathbb{Z}$.

Repeated application to $Q$ decomposes $D$ into pure $\varphi$-modules of increasing slopes, the first assertion of the [Dieudonné–Manin classification](dieudonne-manin-classification.md).

## Depends on

- [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md), for $D^\mu$
- [Perfect field](../../../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/perfect-field.md)
- [Teichmüller expansion of Witt vectors over a perfect ring](ring-r-and-b-dr/witt-vectors-of-a-perfect-ring.md)
- [A φ-module as a (φ, N)-module with zero monodromy](../of-phi.md)
- [Semilinear equivalences](../../../../../../Algebra/modules/semilinear-equivalences/statement.md)
- [Finite-dimensional vector space](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Natural number rank of a module](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/module-finrank.md)
- [Internal direct sum decompositions](../../../../../../Algebra/graded-structures/internal-direct-sum-decompositions/statement.md)
- [Finitely generated module](../../../../../../RingTheory/modules/finitely-generated-module.md)
- [Submodule](../../../../../../Algebra/modules/submodule.md)

## Proof depends on

- [The slope cutoff of one Frobenius orbit](the-slope-cutoff-of-one-frobenius-orbit.md)
- [Splitting a stable Witt lattice by reduction modulo powers of p](splitting-a-stable-witt-lattice-by-reduction-modulo-powers-of-p.md)
- [Every vector space has a basis](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md)
- [Higher slope from a vanishing Frobenius iterate modulo p](higher-slope-from-a-vanishing-frobenius-iterate-modulo-p.md)
- [Discrete valuation rings](../../../../../../RingTheory/valuation-rings/discrete-valuation-rings/discrete-valuation-ring.md)
- [A finitely generated torsion-free module over a principal ideal domain is free](../../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/finite-torsion-free-module-pid-free.md)
- [The additive valuation of the fraction field of the Witt ring](../../frobenius-isocrystals-of-rank-one/add-valuation.md)
- [Frobenius preserves the additive valuation](../../frobenius-isocrystals-of-rank-one/add-valuation-frobenius.md)
- [Valuation of an integer power of p](../../frobenius-isocrystals-of-rank-one/add-valuation-p-zpow.md)
- [Valuation of a Witt unit](../../frobenius-isocrystals-of-rank-one/add-valuation-algebra-map-unit.md)
- [Nonzero determinant of the matrix of Frobenius](../det-comp-ne-zero.md)
- [Determinant of a matrix product](../../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/det-mul.md)
- [Leibniz formula for the determinant](../../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- The determinant of a scalar multiple of a matrix (Mathlib, `Matrix.det_smul`).

## Expansion

Take the smallest orbit cutoff among the vectors of a basis. This avoids assuming that the whole module has a cyclic vector. At that cutoff split a stable lattice for $T=p^{-d}\varphi^h$ by reduction modulo all powers of $p$. The contracting summand gives the interval of length $1/(lh)$ by the vanishing-iterate criterion. Use bounded backward orbits for uniqueness of the pure summand, and take the determinant of $T$ on its lattice to obtain the integrality assertion.

It remains to compare this argument with the proofs named on the classification page. Neither the classification nor left continuity of the slope filtration is a prerequisite here.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), §8.2.2, the definitions before Proposition 8.27, p. 201, and Definition 8.23, p. 200 (not read; unverified), for the subspaces $D^\mu$ and for purity.
- The three assertions are derived here.
