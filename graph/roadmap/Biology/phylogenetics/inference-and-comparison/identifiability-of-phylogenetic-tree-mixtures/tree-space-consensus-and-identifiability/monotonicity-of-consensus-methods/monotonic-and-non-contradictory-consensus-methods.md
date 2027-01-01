# Monotonic and non-contradictory consensus methods

**Definitions.** Let $X$ be a finite set of taxa. A rooted phylogenetic tree $T$ on $X$ is given by its set $\mathcal C(T)$ of *clusters*, a [hierarchy](../../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/is-hierarchy.md) on $X$: nonempty subsets of $X$, among them $X$ and every $\{x\}$, any two of which are nested or disjoint. The tree $T'$ *refines* $T$, written $T\preceq T'$, if $\mathcal C(T)\subseteq\mathcal C(T')$. A set $C\subseteq X$ is *compatible* with $T$ if it is nested with or disjoint from every cluster of $T$.

Let $I$ be a nonempty finite set. A *profile* is a family $\mathcal P=(T_i)_{i\in I}$ of trees on $X$, repetitions allowed, and a *consensus method* $\phi$ maps every profile to a tree on $X$.

- $\phi$ is *monotonic* if $T_i\preceq T_i'$ for all $i$ implies $\phi((T_i)_i)\preceq\phi((T_i')_i)$.
- $\phi$ is *non-contradictory* if every cluster of $\phi(\mathcal P)$ is compatible with at least one tree of $\mathcal P$, and *co-Pareto* if every cluster of $\phi(\mathcal P)$ is a cluster of at least one tree of $\mathcal P$, for every profile $\mathcal P$.
- $\phi$ is *unanimous* if it maps a profile of copies of one tree to that tree. It is *regular* if it is unanimous, if reordering a profile by a permutation of $I$ does not change $\phi(\mathcal P)$, and if relabelling the taxa of all trees of a profile by a permutation of $X$ relabels $\phi(\mathcal P)$ in the same way.

The *strict consensus* $\mathtt{strict}(\mathcal P)$ has as clusters the common clusters of all $T_i$. For a real number $p$ with $50 < p\le100$, the *majority-rule consensus* $\mathtt{MR}_p(\mathcal P)$ has as clusters the sets that are clusters of $T_i$ for at least $p\%$ of the indices $i$. The *loose consensus* $\mathtt{loose}(\mathcal P)$, also called semi-strict consensus, has as clusters the clusters of at least one $T_i$ that are compatible with every $T_j$.

**Theorem.**

1. Strict consensus and $\mathtt{MR}_p$, for every real $p$ with $50 < p\le100$, are monotonic and non-contradictory.
2. If $X$ has at least three elements and $I$ at least two, then loose consensus is not monotonic. However, if $T_i\preceq T_i'$ for all $i$ and any two trees of $\mathcal P'=(T'_i)_i$ are comparable by $\preceq$, then $\mathtt{loose}(\mathcal P)\preceq\mathtt{loose}(\mathcal P')$ for $\mathcal P=(T_i)_i$.
3. If $\phi$ is monotonic and unanimous, then $\mathtt{strict}(\mathcal P)\preceq\phi(\mathcal P)$ for every profile $\mathcal P$, and $\phi(\mathcal P)\preceq\mathtt{loose}(\mathcal P)$ for every profile $\mathcal P$ in which every cluster of every tree is compatible with all trees.
4. If $\phi$ is regular and monotonic, then for every profile $\mathcal P$ every cluster of $\phi(\mathcal P)$ is nested with or disjoint from every cluster of $\mathtt{loose}(\mathcal P)$. Moreover, if two subsets of $X$ are both compatible with all trees of $\mathcal P$ but are neither nested nor disjoint, then neither of them is a cluster of $\phi(\mathcal P)$.
5. Every monotonic, non-contradictory consensus method is co-Pareto.

See [Infinitely many families of regular, monotonic and non-contradictory consensus methods on three or more taxa](infinitely-many-regular-monotonic-non-contradictory-consensus-methods.md) for further methods with these properties. See [Adams consensus](adams-consensus.md), [Aho consensus](aho-consensus.md), [Matrix representation with compatibility](matrix-representation-with-compatibility.md) and [Matrix representation with parsimony is not monotonic in general](matrix-representation-with-parsimony-is-not-monotonic.md) for methods that are not monotonic in general, and [Monotonic and non-contradictory consensus methods for unrooted trees](monotonic-and-non-contradictory-consensus-methods-for-unrooted-trees.md) for splits in place of clusters.

## Remarks

- $\mathtt{MR}_{100}$ is strict consensus.
- A monotonic method never contradicts an earlier answer when the trees of the input are resolved further: every cluster of the old consensus tree stays a cluster of the new one.
- Matrix representation with parsimony (MRP) and matrix representation with compatibility (MRC) are supertree methods.

These remarks are not part of the formal statement.

## Proof sketch

(outline; not compared with the source's proof)

The key lemma is that any cluster $c\notin\mathcal C(T)$ that is compatible with $T$ can be contradicted by some refinement $T'$ of $T$. If a monotonic method output a cluster absent from all input trees, refining the inputs to contradict it would force the output to keep a cluster incompatible with every refined input, violating non-contradiction; this proves item 5, and similar refinement arguments give items 3 and 4. Counterexamples on four or five taxa show that Adams, Aho, loose consensus and the matrix-representation methods can produce a consensus tree that a later refinement of the inputs contradicts.

(derived here from the prerequisites; not the source's proof)

The key step is that a nonempty set $C\subseteq X$ that is compatible with $T$ and is not a cluster of $T$ is incompatible with some refinement of $T$. For item 5, suppose that a cluster $C$ of $\phi(\mathcal P)$ is a cluster of no $T_i$. Refine each $T_i$ that is compatible with $C$ to a tree that is not. By monotonicity $C$ is a cluster of the new consensus tree, but it is compatible with no tree of the new profile, so $\phi$ is not non-contradictory.

For item 3, replace every $T_i$ by $\mathtt{strict}(\mathcal P)$, which each $T_i$ refines, or by $\mathtt{loose}(\mathcal P)$, which refines each $T_i$ under the stated condition, and use unanimity. For item 4, if a nonempty set $D$ is compatible with all $T_i$, add it as a cluster to every $T_i$. By item 3, $D$ is a cluster of the consensus tree of the new profile, which refines $\phi(\mathcal P)$, so every cluster of $\phi(\mathcal P)$ is nested with or disjoint from $D$.

For the first part of item 2, let $a,b,c$ be three taxa, let one tree of the profile have the cluster $\{a,b\}$ besides $X$ and the sets $\{x\}$, and let the other trees have only $X$ and the sets $\{x\}$. Loose consensus has the cluster $\{a,b\}$, and it loses it when another tree is refined by $\{a,c\}$.

## Sources

- Mareike Fischer, Michael Hendriksen, "A survey of the monotonicity and non-contradiction of consensus methods and supertree methods", arXiv:2102.04502 (2021), Theorem 3.1 (from earlier work of McMorris and coauthors), Propositions 3.2–3.4 and 3.6, Theorems 3.5 and 3.7–3.10, Corollaries 3.13–3.15, Theorem 3.16 and Lemma 3.17, <https://doi.org/10.48550/arXiv.2102.04502>.
