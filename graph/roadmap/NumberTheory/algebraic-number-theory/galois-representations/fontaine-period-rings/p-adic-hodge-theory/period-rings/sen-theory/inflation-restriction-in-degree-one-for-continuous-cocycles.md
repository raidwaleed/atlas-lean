# Inflation–restriction in degree one for continuous cocycles

Let $G$ be a group with a topology, $H$ a normal subgroup of $G$, and $M$ a group with a topology, written multiplicatively and not necessarily abelian, on which $G$ acts by group automorphisms. Let $H^1_{\mathrm{cont}}(G, M)$ be the pointed set of continuous maps $a \colon G \to M$ with $a_{gg'} = a_g \, g(a_{g'})$, where $a$ and $a'$ are identified when $a'_g = m^{-1} a_g \, g(m)$ for some $m \in M$ and all $g \in G$, and the distinguished point $1$ is the class of the trivial cocycle.

The subgroup $M^H$ of the elements fixed by $H$ carries the action $gH \cdot m = g(m)$ of $G/H$. Here $H$ and $M^H$ have the subspace topology and $G/H$ has the quotient topology. Let

$$H^1_{\mathrm{cont}}(G/H, M^H) \xrightarrow{\ \mathrm{Inf}\ } H^1_{\mathrm{cont}}(G, M) \xrightarrow{\ \mathrm{res}\ } H^1_{\mathrm{cont}}(H, M)$$

be the maps that send the class of $(a_{\bar g})$ to the class of $g \mapsto a_{\bar g}$, and the class of a cocycle to the class of its restriction to $H$.

**Theorem.**

1. Inflation has trivial kernel: if $\mathrm{Inf}(x) = 1$, then $x = 1$.
2. $\mathrm{res}(\mathrm{Inf}(x)) = 1$ for every $x \in H^1_{\mathrm{cont}}(G/H, M^H)$.
3. Suppose that the multiplication of $M$ is continuous and that $g \mapsto g(m)$ is continuous for every $m \in M$. Then every $y \in H^1_{\mathrm{cont}}(G, M)$ with $\mathrm{res}(y) = 1$ is $\mathrm{Inf}(x)$ for some $x$.
4. Suppose that $G$ is a topological group. Let $k$ be a commutative ring with a topology and $A$ a topological representation of $G$ over $k$ for which the action $G \times A \to A$ is continuous, and let $A^H$ be the topological representation of $G/H$ on the elements of $A$ fixed by $H$. Then in [continuous cohomology](../../../../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/continuous-cohomology.md) the inflation map $H^1(G/H, A^H) \to H^1(G, A)$ is injective, and its image is the kernel of the restriction map $H^1(G, A) \to H^1(H, A)$.

So, under the hypotheses of part 3, and in particular when $M$ is a topological group on which $G$ acts continuously, the sequence of pointed sets

$$1 \to H^1_{\mathrm{cont}}(G/H, M^H) \xrightarrow{\ \mathrm{Inf}\ } H^1_{\mathrm{cont}}(G, M) \xrightarrow{\ \mathrm{res}\ } H^1_{\mathrm{cont}}(H, M)$$

is exact, also at the first term in the sense of part 1.

## Remarks

The source's claims beyond the statement above. For an abelian topological group $M$ on which a topological group $G$ acts continuously, the sequence of pointed sets is an exact sequence of abelian groups. Examples: $M = \mathrm{GL}_d(C)$, with $G = G_K$ and $H = G_{K_\infty}$ or $H$ open in $G_{K_\infty}$ and normal in $G_K$; and $M = \hat K_\infty(\eta)$, with $G = \operatorname{Gal}(K_\infty/K)$ and $H = \operatorname{Gal}(K_\infty/K')$ for a finite Galois $K'/K$ inside $K_\infty$. Here $K$ is a $p$-adic field, $C$ the completion of $\bar K$, $K_\infty \subset \bar K$ a Galois extension of $K$ with completion $\hat K_\infty$, and $\hat K_\infty(\eta)$ is $\hat K_\infty$ with the action twisted by a continuous character $\eta$ of $\operatorname{Gal}(K_\infty/K)$ with values in $\mathcal O_K^\times$.

## Proof sketch

The proof is a direct manipulation of $1$-cocycles. For part 1, let $a$ be a cocycle of $G/H$ with values in $M^H$ and $m \in M$ with $1 = m^{-1} a_{\bar g} \, g(m)$ for all $g \in G$. For $g \in H$ this gives $g(m) = m$, so $m \in M^H$, and the class of $a$ is trivial. Part 2 holds since $a_{\bar g} = a_{\bar 1} = 1$ for $g \in H$.

For part 3, a cocycle whose restriction to $H$ is cohomologous to the trivial one is cohomologous to a cocycle $b$ with $b_h = 1$ for all $h \in H$; the hypotheses make $b$ continuous. Then $b_{gh} = b_g \, g(b_h) = b_g$, so $b$ is constant on the cosets of $H$, and $h(b_g) = b_{hg} = b_{g \cdot g^{-1}hg} = b_g$, so its values lie in $M^H$. So $b$ comes from a cocycle of $G/H$ with values in $M^H$, which is continuous for the quotient topology.

For part 4, the same computation applies to the description of $H^1$ by continuous $1$-cocycles modulo coboundaries. There inflation is a homomorphism, so it is injective when its kernel is trivial.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.5, p. 44 (restriction and inflation for a closed normal subgroup of a topological group); Proposition 1.113 ((1.82)), p. 44, with its proof, p. 45; used in the proofs of Propositions 4.18 and 4.19, p. 98, and of Proposition 4.46, p. 106 (there with target $H^1(H_K, C(i))^{\Gamma_K}$).
- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: §14.1, p. 234 (the left exact sequence for $\mathrm{GL}_d$ and Serre's conventions for non-abelian $H^1$); proof of Theorem 14.3.4, p. 253 ("the usual proof of inflation-restriction in degree 1 works with continuous 1-cocycles to give a left exact sequence", for $\hat K_\infty(\eta)$).
