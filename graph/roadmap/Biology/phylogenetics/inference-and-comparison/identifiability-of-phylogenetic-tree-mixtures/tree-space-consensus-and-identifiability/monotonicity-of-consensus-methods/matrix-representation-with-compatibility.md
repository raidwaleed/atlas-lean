# Matrix representation with compatibility

An unrooted phylogenetic tree on a finite set $X$ of taxa is given here by the set $\Sigma(T)$ of the sides of its nontrivial splits: a family of subsets $A\subseteq X$ that contains $X\setminus A$ with $A$, in which $A$ and $X\setminus A$ have at least two elements each, and any two members of which are sides of [compatible splits](../../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/compatible.md). Let $\mathcal P=(T_i)_{i\in I}$ be a family of such trees on $X$, indexed by a finite set $I$. A *character* of $\mathcal P$ is a pair $(i,A)$ with $i\in I$ and $A\in\Sigma(T_i)$. A set $K$ of characters is called *compatible* if it contains $(i,X\setminus A)$ with $(i,A)$ and if $A$ and $B$ are sides of compatible splits for any two members $(i,A)$, $(j,B)$ of $K$.

A tree $T$ on $X$ is called an *MRC tree* of $\mathcal P$ when there is a compatible set $K$ of characters of $\mathcal P$ with the largest possible number of elements such that $\Sigma(T)=\{A:(i,A)\in K\text{ for some }i\in I\}$.

See [MRC trees are co-Pareto](mrc-trees-are-co-pareto.md) and [Matrix representation with compatibility is not monotonic in general](matrix-representation-with-compatibility-is-not-monotonic.md) for its properties.

## Remarks

Each occurrence of a nontrivial split in an input tree gives two characters, one for each side. A profile can have several MRC trees. These remarks are not part of the definition.

## Sources

- Mareike Fischer, Michael Hendriksen, "A survey of the monotonicity and non-contradiction of consensus methods and supertree methods", arXiv:2102.04502 (2021), Section 2.3, <https://doi.org/10.48550/arXiv.2102.04502> (not read; unverified).
