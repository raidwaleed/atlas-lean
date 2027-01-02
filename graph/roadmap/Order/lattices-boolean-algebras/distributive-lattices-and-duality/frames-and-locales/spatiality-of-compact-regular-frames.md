# Spatiality of compact regular frames

Let $L$ be a frame, that is, a complete lattice in which binary meets distribute over arbitrary joins, with least element $0$ and greatest element $1$; the case $0 = 1$ is allowed. Suppose that $L$ is *compact*, that is, every subset of $L$ with join $1$ has a finite subset with join $1$, and *regular*, that is, every $a \in L$ is the join of all $c \in L$ for which there is a $d \in L$ with $c \wedge d = 0$ and $d \vee a = 1$.

Let $X$ be the set of the maximal elements of $L \setminus \{1\}$, and for $a \in L$ let $U_a = \{m \in X : a \not\le m\}$. Then the sets $U_a$ are the open sets of a compact Hausdorff topology on $X$, and $a \mapsto U_a$ is an isomorphism of ordered sets from $L$ onto this topology, ordered by inclusion.

## Expansion

Since $L$ is compact, the join of a nonempty chain in $L \setminus \{1\}$ is not $1$. So every element other than $1$ lies below some $m \in X$. Every $m \in X$ is prime: if $x \not\le m$ and $y \not\le m$, then $m \vee x = m \vee y = 1$, hence $m \vee (x \wedge y) = 1$ and $x \wedge y \not\le m$. This gives $U_{a \wedge b} = U_a \cap U_b$; moreover $U_1 = X$, and $a \mapsto U_a$ turns arbitrary joins into unions by definition. So the sets $U_a$ form a topology. Let $a \not\le b$. As $L$ is regular, there are $c$ and $d$ with $c \not\le b$, $c \wedge d = 0$ and $d \vee a = 1$. Then $b \vee d \ne 1$, since otherwise $c = c \wedge (b \vee d) = c \wedge b \le b$. Choose $m \in X$ with $b \vee d \le m$. If $a \le m$, then $1 = d \vee a \le m$, which is false; so $m \in U_a$ and $m \notin U_b$. Hence $U_a \subseteq U_b$ only if $a \le b$, and $a \mapsto U_a$ is an isomorphism. Thus $X$ is compact because $L$ is. For $m \ne n$ in $X$ one has $m \not\le n$, so there are $c$ and $d$ with $c \not\le n$, $c \wedge d = 0$ and $d \vee m = 1$. Then $U_c$ and $U_d$ are disjoint, $n \in U_c$ and $m \in U_d$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Johnstone's book for compact regular frames or locales and their points, compare the statement and the form of the axiom of choice that is used with it and give the place.

## Depends on

- [Locales as the opposite of frames](../../../../Topology/categorical-topology/locales-and-the-frame-of-open-sets/locales-as-the-opposite-of-frames.md), for frames
- [Topological space](../../../../Topology/topological-spaces/topological-space.md), for the topology on $X$
- [Compact space](../../../../Topology/topological-spaces/compact-space.md), for the topology on $X$
- [Hausdorff space](../../../../Topology/general-topology/hausdorff-separation/hausdorff-space.md), for the topology on $X$

## Proof depends on

- [A chain-bound criterion for coatoms](../../ideals-galois-connections-and-modular-lattices/a-chain-bound-criterion-for-coatoms/a-chain-bound-criterion-for-coatoms.md), for the elements of $X$ above a given element

## Sources

- P. T. Johnstone, *Stone Spaces*, Cambridge Studies in Advanced Mathematics 3, Cambridge University Press, 1982 (not read; unverified).
