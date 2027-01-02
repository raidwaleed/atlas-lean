# The kernel facet and degree shift of a homogeneous toric derivation

Use the notation of the [kernel hyperplane theorem](toric-kernel-hyperplane.md). Thus $k$ is a field of characteristic zero, $N$ is a finite-rank lattice with dual $M$, and $S=\sigma^\vee\cap M$ for a pointed rational polyhedral cone $\sigma\subseteq N_{\mathbb Q}$. Let $D$ be a nonzero locally nilpotent $k$-derivation of $k[S]$, homogeneous of degree $e\in M$ for the grading by exponents. Let $H\subseteq M_{\mathbb Q}$ be the hyperplane spanned by the exponents of the monomials killed by $D$, so $\ker D=k[S\cap H]$.

Then $\tau=\sigma^\vee\cap H$ is a facet of $\sigma^\vee$, that is, a face of codimension one. Its dual face in $\sigma$ consists of the vectors pairing to zero with every point of $\tau$. This face is an extremal ray, with primitive generator $u\in N$ satisfying $H=u^\perp$. Here $u$ generates the lattice points of the ray by nonnegative integer multiples. The degree satisfies

$$
e\notin S,\qquad m+e\in S\quad\text{for every }m\in S\setminus\tau.
$$

## Depends on

- [The kernel of a homogeneous locally nilpotent derivation as a hyperplane section](toric-kernel-hyperplane.md), for $H$ and the description of $\ker D$.
- [Local nilpotence of a derivation](../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/locally-nilpotent-derivations-and-slices/local-nilpotence.md)

## Proof depends on

- [The degree measured by a locally nilpotent derivation](../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/locally-nilpotent-derivations-and-slices/degree.md), for the last nonzero iterate of a monomial and the degree of a product.

## Sources

- Alvaro Liendo, [*Affine $\mathbb T$-varieties of complexity one and locally nilpotent derivations*](https://arxiv.org/abs/0812.0802v2), *Transformation Groups* **15** (2010), no. 2, 389–425. In arXiv:0812.0802v2: §1.2, Lemma 1.7(v), Definition 1.9 and the degree conventions following it, p. 7; §2, ray and face conventions preceding Definition 2.3, p. 9; proof of Theorem 2.7, second and third paragraphs, and the negativity assertion of Corollary 2.9, p. 10.
