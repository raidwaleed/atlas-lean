# Homogeneous locally nilpotent derivations of toric semigroup algebras

Let $k$ be a field of characteristic zero. Let $N$ be a lattice (a free abelian group of finite rank), $M=\operatorname{Hom}(N,\mathbb Z)$ its dual, and $\langle m,v\rangle=m(v)$ their pairing. For a pointed rational polyhedral cone $\sigma\subseteq N_{\mathbb Q}=N\otimes_{\mathbb Z}\mathbb Q$, let

$$
S=\sigma^\vee\cap M=\{m\in M:\langle m,v\rangle\ge 0\text{ for every }v\in\sigma\}.
$$

Here pointed means that $\sigma$ contains no line. The semigroup algebra $A=k[S]$ has basis $\chi^m$ for $m\in S$, with $\chi^m\chi^{m'}=\chi^{m+m'}$. Grade it by $M$, giving $\chi^m$ degree $m$. A $k$-derivation has degree $e$ if it maps $A_m$ into $A_{m+e}$ for every $m\in M$, where the component is zero off $S$; it is locally nilpotent if each element is killed by some iterate.

Choose an extremal ray of $\sigma$ (a one-dimensional face), with primitive lattice generator $u\in N$. Take $e\in M$ such that

$$
\langle e,u\rangle=-1,\qquad \langle e,u'\rangle\ge 0\quad\text{for every primitive generator }u'\text{ of another extremal ray}.
$$

Define the $k$-linear operator $D_{u,e}$ first on the group algebra $k[M]$ by

$$
D_{u,e}(\chi^m)=\langle m,u\rangle\,\chi^{m+e}\qquad(m\in M),
$$

with the integer multiplier read in $k$. Its restriction to $A$ is a homogeneous locally nilpotent derivation of degree $e$. Its kernel **in $A$** is $k[S\cap u^\perp]$, where $u^\perp$ is defined by $\langle m,u\rangle=0$. Conversely, every nonzero homogeneous locally nilpotent $k$-derivation of $A$ is $\lambda D_{u,e}|_A$ for some such $u,e$ and some $\lambda\in k^\times$.

## Proof sketch

For the restriction of $D_{u,e}$ to $A$, the source (Liendo, Remark 2.2 and Lemma 2.6, pp. 9–10) uses the drop in the integer weight $\langle m,u\rangle$ at each nonzero step to obtain local nilpotence and identify the kernel with the algebra of the face $u^\perp\cap\sigma^\vee$.

## Depends on

- [Field](../../rings-and-fields/field.md) and [characteristic](../../rings-and-fields/integral-domains-and-fields-of-fractions/characteristic-from-the-identity.md)
- [Finitely generated cone](../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/fg-cone.md) and [pointed polyhedron](../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/is-pointed.md), here with rational coefficients and lattice generators.
- [The cone defined by a pairing](../../../Analysis/convex-analysis-and-variations/convex-cones-polars-and-convex-topology/dual-cones-and-farkas-lemma/the-cone-defined-by-a-pairing.md)
- [Homogeneous parts of an additive monoid algebra](../../graded-structures/homogeneous-parts-of-an-additive-monoid-algebra/statement.md), for the inclusion $S\hookrightarrow M$.
- [A relative derivation with values in a semimodule](../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/derivations-and-square-zero-lifts/relative-derivation.md), with values in $A$.
- [Local nilpotence of a derivation](../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/locally-nilpotent-derivations-and-slices/local-nilpotence.md)
- [Weighted derivation of a basis term](weighted-derivation-single.md)
- [Shifted weight derivation on a lattice algebra](shifted-lattice-weight-derivation.md)

## Proof depends on

- [Translation criterion for a toric root](toric-root-translation-criterion.md)
- [Locally nilpotent restriction of a shifted weight derivation](toric-shifted-derivation-restriction.md)
- [Kernel of the restricted shifted weight derivation](toric-shifted-derivation-kernel.md)
- [The kernel of a homogeneous locally nilpotent derivation as a hyperplane section](toric-kernel-hyperplane.md)
- [The kernel facet and degree shift of a homogeneous toric derivation](toric-kernel-facet-and-shift.md)
- [Derivations that agree on algebra generators are equal](../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/ext-of-adjoin-eq-top.md), for comparison with a scalar multiple of $D_{u,e}$ on the monomials.
- [Factors of nonzero constants of a locally nilpotent derivation](../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/locally-nilpotent-derivations-and-slices/kernel-factors.md), for $\sigma=\{0\}$.

## Sources

- Alvaro Liendo, [*Affine $\mathbb T$-varieties of complexity one and locally nilpotent derivations*](https://arxiv.org/abs/0812.0802v2), *Transformation Groups* **15** (2010), no. 2, 389–425. In arXiv:0812.0802v2: field and lattice conventions, p. 3; §1.2, Lemma 1.7 and Definition 1.9, p. 7; §2, Notation 2.1, Remark 2.2 and Definition 2.3, p. 9; Lemmas 2.4 and 2.6, Theorem 2.7 and its proof, and Corollary 2.9, pp. 9–10.
- Mathlib, [`Derivation`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/Basic.lean#L42-L51), for the linear map and its Leibniz rule with values in the algebra itself.
