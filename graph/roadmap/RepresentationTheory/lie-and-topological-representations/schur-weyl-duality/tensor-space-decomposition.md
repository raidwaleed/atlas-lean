# Schur–Weyl decomposition of a tensor power

Let $k$ be a field of characteristic zero and $V$ a finite-dimensional $k$-vector space. For a nonnegative integer $n$, give $V^{\otimes n}$ the commuting actions of $S_n$ by permutation of places and of $\mathrm{GL}(V)$ by applying the same automorphism in every place. For each partition $\lambda$ of $n$, let $P_\lambda$ denote its Specht module over $k$. For $n=0$ the empty partition gives the sole simple module of $k[S_0]=k$. As an $S_n\times\mathrm{GL}(V)$-representation,

$$
V^{\otimes n}\cong\bigoplus_{\lambda\vdash n} P_\lambda\otimes_k L_\lambda(V),\qquad
L_\lambda(V)=\operatorname{Hom}_{S_n}(P_\lambda,V^{\otimes n}).
$$

The nonzero $L_\lambda(V)$ are irreducible $\mathrm{GL}(V)$-representations and no two of them are isomorphic.

## Depends on

- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Permutation action of the symmetric group on tensor powers](sym-action.md)
- [Diagonal action of the general linear group on tensor powers](gl-action.md)
- [Young's lattice](../../../Order/lattices-boolean-algebras/young-s-lattice/young-s-lattice.md)
- [The Schur functor attached to a symmetric-group representation](schur-functor.md)
- [Simple module over a ring](../../../Algebra/modules/simple-module.md)
- [Specht modules over a field of characteristic zero](specht-modules-in-characteristic-zero.md), for the Specht module over $k$

## Proof depends on

- [The enveloping algebra generates the full commutant of the symmetric group on tensor space](enveloping-algebra-on-tensor-space.md)
- [Schur–Weyl duality: the general linear side](gl-action-range-eq-centralizer-sym-actio.md)
- [Schur–Weyl duality: the symmetric group side](sym-action-range-eq-centralizer-gl-actio.md)
- [Specht modules over a field of characteristic zero](specht-modules-in-characteristic-zero.md)
- [Simple modules paired by a split semisimple algebra and its commutant](simple-module-pairing-for-split-semisimple-algebras.md)

## Sources

- P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), authors’ book copy, §5.19, Corollary 5.19.2, p. 125; §5.18, Theorems 5.18.1 and 5.18.4, pp. 122–124, and §5.19, Proposition 5.19.1, p. 124.
- Mathlib (`fc4f59e5`), [`MonoidAlgebra.Submodule.exists_isCompl`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Maschke.lean#L162 "MonoidAlgebra.Submodule.exists_isCompl").
