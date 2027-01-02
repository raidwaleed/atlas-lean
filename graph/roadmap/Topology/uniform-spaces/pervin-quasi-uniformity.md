# Pervin's quasi-uniformity of a topological space

For subsets $U$ and $V$ of $X \times X$ let $U \circ V$ be the set of all pairs $(x, z)$ for which there is a $y$ with $(x, y) \in V$ and $(y, z) \in U$. A *quasi-uniformity* on a set $X$ is a nonempty family $\mathcal{Q}$ of subsets of $X \times X$ such that

1. every member of $\mathcal{Q}$ contains all pairs $(x, x)$ with $x \in X$;
2. if $U \in \mathcal{Q}$ and $U \subseteq V \subseteq X \times X$, then $V \in \mathcal{Q}$, and if $U, V \in \mathcal{Q}$, then $U \cap V \in \mathcal{Q}$;
3. for every $U \in \mathcal{Q}$ there is a $V \in \mathcal{Q}$ with $V \circ V \subseteq U$.

Its topology consists of all $G \subseteq X$ such that for every $x \in G$ there is a $U \in \mathcal{Q}$ with $\{y \in X : (x, y) \in U\} \subseteq G$.

Let $X$ be any topological space. For an open subset $G$ of $X$ let $S_G$ be the set of all $(x, y) \in X \times X$ such that $x \in G$ implies $y \in G$. Let $\mathcal{P}$ be the family of all subsets of $X \times X$ that contain an intersection of finitely many sets $S_G$ with $G$ open. Then $\mathcal{P}$ is a quasi-uniformity on $X$, and its topology is the given topology of $X$.

## Expansion

Each $S_G$ contains all pairs $(x, x)$, and $S_G \circ S_G \subseteq S_G$. The same two properties hold for an intersection of finitely many sets $S_G$; this gives condition 3, and the other conditions are clear. If $G$ is open and $x \in G$, then $\{y : (x, y) \in S_G\} = G$, so $G$ is in the topology of $\mathcal{P}$. Conversely, let $G$ be in this topology and let $x \in G$. Then there are open sets $G_1, \dots, G_n$ such that $G$ contains all $y$ with $(x, y) \in S_{G_1} \cap \dots \cap S_{G_n}$. These $y$ form the intersection of those $G_i$ that contain $x$, which is $X$ if there is none. It is an open set that contains $x$. So $G$ is open. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Pervin's article for the quasi-uniformity of a topological space, compare the definition, in particular the order in the composition and the sides on which neighbourhoods are taken, and the statement with it and give the place.

## Depends on

- [Topological space](../topological-spaces/topological-space.md), for the topology of $X$ and that of a quasi-uniformity
- [Binary relation as a set of ordered pairs](../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/binary-relation.md), for the members of a quasi-uniformity

## Proof depends on

None.

## Sources

- W. J. Pervin, *Quasi-uniformization of topological spaces*, Mathematische Annalen 147 (1962), 316–317 (not read; unverified).
