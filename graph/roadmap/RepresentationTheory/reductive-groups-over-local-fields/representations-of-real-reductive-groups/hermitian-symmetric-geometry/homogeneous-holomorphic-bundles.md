# Homogeneous holomorphic bundles on the compact dual and its open orbit

Let $G$ be a connected real reductive linear Lie group with compact centre and $K$ a maximal
compact subgroup such that $G/K$ is Hermitian symmetric with $G$-invariant structure. For a
compact Cartan subgroup $H\subseteq K$ of $G$ and a compatible positive system as in the abelian
tangent splitting, let $j:G/K\to G^{\mathbb C}/Q$ be the Borel embedding, with
$Q=K^{\mathbb C}P_+$.

Let $\rho:K^{\mathbb C}\to\mathrm{GL}(V)$ be a holomorphic representation on a finite-dimensional
complex vector space. It extends to $Q$ by $\widetilde\rho(kp)=\rho(k)$ for $k\in K^{\mathbb C}$,
$p\in P_+$. The associated bundle

$$
E=G^{\mathbb C}\times_Q V\longrightarrow G^{\mathbb C}/Q,
\qquad [a,v]\longmapsto aQ
$$

is a $G^{\mathbb C}$-homogeneous holomorphic vector bundle. Here $(aq,v)\sim(a,\widetilde\rho(q)v)$
for $q\in Q$. Its restriction $j^*E$ is the $G$-homogeneous holomorphic bundle $G\times_K V$:
the identification sends $[g,v]$ to $(gK,[g,v])$, with $K$ acting on $V$ by $\rho|_K$ and the
holomorphic structure on $G\times_K V$ induced by this identification.

## Expansion

- The holomorphic projection $K^{\mathbb C}P_+\to K^{\mathbb C}$ with kernel $P_+$.
- Holomorphic associated bundles for complex Lie group quotients.
- Restriction of an associated bundle to a subgroup orbit.

## Depends on

- [The Borel embedding in the compact dual](borel-embedding.md), for the map $j$ and the compact dual
- [The parabolic subgroup of the compact dual](compact-dual-parabolic.md), for the subgroup $Q$
- [Vector bundle with Cⁿ transition maps](../../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/smooth-vector-bundles/vector-bundle-with-cn-transition-maps.md), for holomorphic transition maps over $\mathbb C$

## Proof depends on

- [The Borel embedding in the compact dual](borel-embedding.md), for the open orbit $j(G/K)$
- [The parabolic subgroup of the compact dual](compact-dual-parabolic.md), for the identity $G\cap Q=K$

## Sources

- W. Schmid, "On the characters of the discrete series. The Hermitian symmetric case", Invent. Math. 30 (1975), 47–144,
  <https://gdz.sub.uni-goettingen.de/id/PPN356556735_0030>: §3, pp. 69–71, (3.1)–(3.4) (the setting; the ordering in which
  the sum of two noncompact positive roots is never a root; $\mathfrak{p}^{\mathbb{C}} = \mathfrak{p}_+ \oplus \mathfrak{p}_-$, $P_\pm$; the parabolic
  subgroup $K^{\mathbb{C}} \cdot P_+$ with $G \cap (K^{\mathbb{C}} \cdot P_+) = K$; the embedding of $G/K$ in its compact dual) and the
  construction of the bundles that follows.
