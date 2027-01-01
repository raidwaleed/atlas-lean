# Independent families of subsets of an infinite cardinal

Let $\kappa$ be an infinite cardinal, regular or singular, identified with the set of the ordinals below its initial ordinal. There is a family $(A_X)_{X \subseteq \kappa}$ of subsets of $\kappa$, with one member for each of the $2^\kappa$ subsets $X$ of $\kappa$, such that for all finite sets $\mathcal{F}$ and $\mathcal{G}$ of subsets of $\kappa$ with $\mathcal{F} \cap \mathcal{G} = \emptyset$ the set

$$
\bigcap_{X \in \mathcal{F}} A_X \ \cap \ \bigcap_{Y \in \mathcal{G}} (\kappa \setminus A_Y)
$$

has cardinality $\kappa$. Here an intersection over the empty set is $\kappa$. In particular $A_X \ne A_Y$ for $X \ne Y$.

## Expansion

Let $P$ be the set of the pairs $(s, T)$, where $s$ is a finite subset of $\kappa$ and $T$ is a set of subsets of $s$. This set has cardinality $\kappa$, so it is enough to find such subsets of $P$ instead of $\kappa$. Put $A_X = \{(s, T) \in P : X \cap s \in T\}$. Let $\mathcal{F}$ and $\mathcal{G}$ be given. There is a finite set $s_0 \subseteq \kappa$ with $X \cap s_0 \ne Y \cap s_0$ for all $X \in \mathcal{F}$ and $Y \in \mathcal{G}$. For every finite $s \supseteq s_0$ the pair $(s, \{X \cap s : X \in \mathcal{F}\})$ lies in $A_X$ for all $X \in \mathcal{F}$ and in no $A_Y$ with $Y \in \mathcal{G}$, and there are $\kappa$ such sets $s$. The axiom of choice is not needed for this argument, because without it the set of the finite sequences in $\kappa$, and so also the set $P$, can be shown to have cardinality $\kappa$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Hausdorff's article for independent families of sets, compare the statement with it, in particular the cardinality of the intersections, and give the place.

## Depends on

- [Cardinals as types up to bijection](../cardinal-arithmetic/cardinal-numbers-and-cardinality/cardinals-as-types-up-to-bijection.md)
- [Finite set](../finite-sets/finite-set.md)

## Proof depends on

None.

## Sources

- F. Hausdorff, "Über zwei Sätze von G. Fichtenholz und L. Kantorovitch", *Studia Mathematica* 6 (1936), 18–19 (not read; unverified).
- T. Jech, *Set Theory*, third millennium edition, Springer Monographs in Mathematics, Springer, 2003 (not read; unverified).
