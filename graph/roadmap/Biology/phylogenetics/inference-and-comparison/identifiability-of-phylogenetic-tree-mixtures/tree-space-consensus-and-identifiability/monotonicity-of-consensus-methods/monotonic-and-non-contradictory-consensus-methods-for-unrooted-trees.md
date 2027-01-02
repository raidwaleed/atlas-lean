# Monotonic and non-contradictory consensus methods for unrooted trees

An unrooted phylogenetic tree on a finite set $X$ of taxa is given here by the set $\Sigma(T)$ of the sides of its nontrivial splits: a family of subsets $A\subseteq X$ that contains $X\setminus A$ with $A$, in which $A$ and $X\setminus A$ have at least two elements each, and any two members of which are sides of [compatible splits](../../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/compatible.md). The tree $T'$ refines $T$, written $T\preceq T'$, if $\Sigma(T)\subseteq\Sigma(T')$. A split is compatible with $T$ if it is compatible with every split of $T$. Profiles over a nonempty finite set $I$, consensus methods and their properties are defined as in [Monotonic and non-contradictory consensus methods](monotonic-and-non-contradictory-consensus-methods.md), with nontrivial splits in place of clusters. So are strict consensus and loose consensus. For every real $p>50$, *majority-rule consensus* $\mathtt{MR}_p(\mathcal P)$ has as splits the nontrivial splits of at least $p\%$ of the trees $T_i$; for $p>100$ it is the star tree, which has no nontrivial split, for every profile.

**Theorem.**

1. Strict consensus and $\mathtt{MR}_p$, for every real $p>50$, are monotonic and non-contradictory.
2. If $X$ has at least four elements and $I$ at least two, then loose consensus is not monotonic. However, if $T_i\preceq T_i'$ for all $i$ and any two trees of $\mathcal P'=(T'_i)_i$ are comparable by $\preceq$, then $\mathtt{loose}(\mathcal P)\preceq\mathtt{loose}(\mathcal P')$ for $\mathcal P=(T_i)_i$.
3. If $\phi$ is monotonic and unanimous, then $\mathtt{strict}(\mathcal P)\preceq\phi(\mathcal P)$ for every profile $\mathcal P$, and $\phi(\mathcal P)\preceq\mathtt{loose}(\mathcal P)$ for every profile $\mathcal P$ in which every split of every tree is compatible with all trees.
4. If $\phi$ is regular and monotonic, then for every profile $\mathcal P$ every split of $\phi(\mathcal P)$ is compatible with every split of $\mathtt{loose}(\mathcal P)$. Moreover, if two splits of $X$ are both compatible with all trees of $\mathcal P$ but not with each other, then neither of them is a split of $\phi(\mathcal P)$.
5. Every monotonic, non-contradictory consensus method is co-Pareto.
6. If $X$ has at least four elements, there are infinitely many families $(\Phi_k)_{k\ge1}$ of consensus methods, $\Phi_k$ for profiles of $k$ trees, such that every $\Phi_k$ is regular, monotonic and non-contradictory.

## Depends on

- [Monotonic and non-contradictory consensus methods](monotonic-and-non-contradictory-consensus-methods.md): the properties of consensus methods.
- [Compatible splits](../../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/compatible.md)

## Proof depends on

- [Monotonic and non-contradictory consensus methods](monotonic-and-non-contradictory-consensus-methods.md): the theorem for rooted trees.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

The proofs for rooted trees carry over. The key step is that a nontrivial split that is compatible with $T$ and is not a split of $T$ is incompatible with some refinement of $T$.

## Sources

- Mareike Fischer, Michael Hendriksen, "A survey of the monotonicity and non-contradiction of consensus methods and supertree methods", arXiv:2102.04502 (2021), Theorem 3.1, Propositions 3.2 and 3.3, Theorems 3.9 and 3.10, Corollaries 3.13 and 3.15, Theorems 3.16 and 3.18, <https://doi.org/10.48550/arXiv.2102.04502> (not read; unverified).
