# Splitting a stable Witt lattice by reduction modulo powers of p

Let $k$ be a perfect field of characteristic $p$, $W=W(k)$, $K_0=W[1/p]$ and $D$ a $K_0$-vector space of dimension $l\ge1$ with bijective Witt-Frobenius-semilinear map $\varphi$. Let $h\ge1$ and $d$ be integers, and let $M$ be a $W$-lattice with $T(M)\subseteq M$ for $T=p^{-d}\varphi^h$.

There is a unique decomposition $M=A\oplus B$ into $T$-stable $W$-submodules such that $T(A)=A$ and $T^l B\subseteq pB$. For each $n\ge1$ the reductions of $A,B$ in $M/p^nM$ are respectively the eventual image and the eventual kernel of the iterates of $T$.

After inverting $p$, the two summands are characterized by

$$
A[1/p]=\{x\in D:\{T^{-j}x:j\ge0\}\text{ is bounded}\},\qquad
B[1/p]=\{x\in D:T^j x\to0\}.
$$

Bounded means contained in $p^{-c}M$ for some integer $c\ge0$, and convergence is for the $p$-adic topology. In particular both rational summands are stable under $\varphi$, even if $M$ is not.

## Depends on

- [Perfect field](../../../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/perfect-field.md)
- [Teichmüller expansion of Witt vectors over a perfect ring](ring-r-and-b-dr/witt-vectors-of-a-perfect-ring.md)
- [A φ-module as a (φ, N)-module with zero monodromy](../of-phi.md)
- [Semilinear equivalences](../../../../../../Algebra/modules/semilinear-equivalences/statement.md)
- [Finite-dimensional vector space](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md)
- [Natural number rank of a module](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/module-finrank.md)
- [Submodule](../../../../../../Algebra/modules/submodule.md)
- [Finitely generated module](../../../../../../RingTheory/modules/finitely-generated-module.md)
- [Internal direct sum decompositions](../../../../../../Algebra/graded-structures/internal-direct-sum-decompositions/statement.md)
- [Quotient module](../../../../../../Algebra/modules/quotient-module.md)
- [Free module](../../../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Proof depends on

- [Frobenius on a perfect field is bijective](../../../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/perfect-implies-bijective-frobenius.md)
- The Witt ring of a perfect field is a discrete valuation ring with uniformizer $p$ (Mathlib, `WittVector.isDiscreteValuationRing` and `WittVector.irreducible`).
- The Witt Frobenius and its extension to the fraction field are automorphisms (Mathlib, `WittVector.frobeniusEquiv` and `WittVector.FractionRing.frobenius`).
- [Discrete valuation rings](../../../../../../RingTheory/valuation-rings/discrete-valuation-rings/discrete-valuation-ring.md)
- [A finitely generated torsion-free module over a principal ideal domain is free](../../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/finite-torsion-free-module-pid-free.md)
- [Length of a module](../../../../../../RingTheory/local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/module-length.md)
- [Additivity of length in a short exact sequence](../../../../../../RingTheory/local-rings/length-of-modules/length-in-a-short-exact-sequence.md)
- [A module has finite length iff it is both Artinian and Noetherian](../../../../../../RingTheory/noetherian-and-artinian-rings/artinian-rings-and-modules/finite-length-iff-artinian-noetherian.md)
- [Stable image of normalized Frobenius modulo p](stable-image-of-normalized-frobenius-modulo-p.md)

## Expansion

At every level $M/p^nM$, stabilize both the images and the kernels. The residue field need not be finite: use finite module length rather than counting points. Show that reduction respects the two summands and hence the projections. Lift the projections using completeness, and use the dimension of $M/pM$ to bound the exponent on the second summand.

## Sources

- The statement and argument are derived here.
