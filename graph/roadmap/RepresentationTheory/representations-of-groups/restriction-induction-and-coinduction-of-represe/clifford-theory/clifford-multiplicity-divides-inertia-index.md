# Divisibility of Clifford multiplicities

Let $G$ be a finite group, $N$ a normal subgroup and $k$ an algebraically closed field of characteristic zero. Let $V$ be an irreducible finite-dimensional $k$-representation of $G$. In a decomposition of the restriction of $V$ to $N$ as a direct sum of simple $k[N]$-modules, choose a summand $W$ and let $e$ be the number of summands isomorphic to $W$.

Let $T=I_G(W)$ be the inertia group of $W$: the elements $g\in G$ for which replacing the action of each $n\in N$ on $W$ by that of $gng^{-1}$ gives an isomorphic $N$-module. Then $e$ divides $[T:N]$.

## Depends on

- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md)
- [Index of a subgroup](../../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md)
- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Simple module over a ring](../../../../Algebra/modules/simple-module.md)
- [Restriction of a group representation to a subgroup](restriction-to-a-subgroup.md)
- [Inertia group of a module](inertia-group.md)

## Proof depends on

- [Clifford’s theorem on semisimplicity of restriction](semisimple-restriction-to-a-normal-subgroup.md): the restriction of $V$ to $N$ is a direct sum of simple $k[N]$-modules, so the $W$-homogeneous component $C$ is the direct sum $W_1\oplus\cdots\oplus W_e$ of the summands isomorphic to $W$.
- [Homogeneous component of a simple module type](homogeneous-component.md): $C$ is the sum of the submodules of $V$ isomorphic to $W$, and every $k[N]$-map $W\to V$ lands in $C$, as its image is $0$ or isomorphic to $W$.
- [Multiplicity equals the dimension of the intertwining space](../../../finite-group-representations/schur-s-lemma-and-multiplicities/multiplicity-eq-finrank-intertwining-map.md): $e=\dim_k H$ for $H=\operatorname{Hom}_{k[N]}(W,V)$.
- [Schur's lemma, dimension form](../../../finite-group-representations/schur-s-lemma-and-multiplicities/finrank-intertwining-map-eq-one-or-zero.md): as $k$ is algebraically closed, $\operatorname{End}_{k[N]}(W)=k$, and $\operatorname{Hom}_{k[N]}(W,W_j)$ is one-dimensional; with the projections $\pi_j\colon C\to W_j$ of the direct sum, $\varphi\mapsto(\pi_j\circ\varphi)_j$ identifies $H$ with $\bigoplus_j\operatorname{Hom}_{k[N]}(W,W_j)$, so chosen isomorphisms $\iota_j\colon W\to W_j$ form a basis of $H$.
- [The universal property of the tensor product of modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md): the evaluation map $W\otimes_kH\to C$, $w\otimes\varphi\mapsto\varphi(w)$, is induced by the bilinear map $(w,\varphi)\mapsto\varphi(w)$, and is $k[N]$-linear; the basis $(\iota_j)$ of $H$ identifies $W\otimes_kH$ with $W^{\oplus e}$ (Mathlib, `TensorProduct.equivFinsuppOfBasisRight`), under which evaluation becomes the isomorphism $W^{\oplus e}\to W_1\oplus\cdots\oplus W_e$, $(w_j)\mapsto\sum_j\iota_j(w_j)$.
- [Recovering a simple module by induction from its inertia group](clifford-induction-from-a-component.md): the stabilizer of $C$ in $G$ is $T=I_G(W)$, and $C$ is a simple $k[T]$-module.
- [Inertia group of a module](inertia-group.md): for $t\in T$ the module $W$ with $n$ acting by $t^{-1}nt$ is isomorphic to $W$, as $t^{-1}\in T$; choose such an isomorphism $B_t$, with $B_n=n^{-1}$ on $W$ for $n\in N$, and set $P_t(\varphi)=t\circ\varphi\circ B_t$ on $H$. $P_t$ is invertible, with inverse $\varphi\mapsto t^{-1}\circ\varphi\circ B_t^{-1}$, and it is $k$-linear in $\varphi$; each $P_t(\varphi)\colon W\to V$ is $k[N]$-linear, so $P_t$ maps $H$ to $H$, as $t\varphi(B_t(nw))=t\varphi((t^{-1}nt)B_tw)=nt\varphi(B_tw)$.
- [Normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md): $N$ is normal in $G$, hence in $T$ (Mathlib, `Subgroup.normal_subgroupOf`), so $T/N$ is a group.
- [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md): by Schur, $B_sB_t$ and $B_{ts}$ are isomorphisms between the same simple modules, so $B_sB_t=c\,B_{ts}$ with $c\ne0$ and $P_tP_s=c\,P_{ts}$; with $P_n=\mathrm{id}$ for $n\in N$, $P_{tn}=c'P_tP_n=c'P_t$, so $P_t$ depends on the coset $tN$ only up to a nonzero scalar, and choosing coset representatives (with $1$ for $N$) gives maps $P_x$, $x\in T/N$, with $P_1=\mathrm{id}$ and $P_xP_y=c(x,y)P_{xy}$, $c(x,y)\ne0$.
- Irreducibility: for a subspace $U\subseteq H$ invariant under all $P_x$, the inclusion $U\to H$ stays injective after tensoring with $W$ over the field $k$ (Mathlib, `Module.Flat.lTensor_preserves_injective_linearMap`), so $\operatorname{ev}(W\otimes U)$ is a $k[T]$-submodule of $C$ of dimension $\dim W\cdot\dim U$ (Mathlib, `Module.finrank_tensorProduct`); as $C$ is simple over $T$, this dimension is $0$ or $\dim C=\dim W\cdot\dim H$, and as $\dim W>0$, $U$ is $0$ or $H$.
- [Removing the scalar factor in projective degree divisibility](removing-the-scalar-factor-in-projective-degree-divisibility.md): applied to $Q=T/N$, finite, and the irreducible projective action on $H\ne0$, $\dim_kH$ divides $|T/N|$.
- [Index of a subgroup](../../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md): $|T/N|=[T:N]$ (Mathlib, `Subgroup.index_eq_card`).

## Expansion

- Formalize the statement, derived here.

## Sources

The main result is derived here.

- The mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Rep.res`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Rep/Res.lean#L42) and [`Representation.IntertwiningMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Intertwining.lean#L35), for the conventions on restriction and intertwining maps.
