# Sober spaces and $T_D$ spaces among the separation axioms

Let $X$ be a topological space, and write $\overline{A}$ for the closure of $A \subseteq X$.

- $X$ is $T_0$ if for any two different points there is an open set that contains exactly one of them, and $T_1$ if $\{x\}$ is closed for every $x \in X$.
- $X$ is $T_D$ if the set $\overline{\{x\}} \setminus \{x\}$ is closed for every $x \in X$.
- $X$ is *sober* if every irreducible closed subset of $X$ is the closure $\overline{\{x\}}$ of exactly one point $x \in X$. Here a subset $F$ is irreducible if it is nonempty and any two open sets of $X$ that meet $F$ have an intersection that meets $F$.

Then the following hold.

1. Every Hausdorff space is $T_1$ and $T_D$, every $T_1$ space is $T_D$, and every $T_D$ space is $T_0$.
2. Every Hausdorff space is sober, and every sober space is $T_0$.
3. An infinite set whose closed subsets are the finite subsets and the whole set is $T_1$, and hence $T_D$, but it is not sober.
4. The set $\mathbb{N} \cup \{\infty\}$ whose closed subsets are the finite subsets of $\mathbb{N}$ and the whole set is sober, but it is not $T_D$, and hence not $T_1$.

So neither of the properties sober and $T_D$ implies the other.

## Expansion

In a Hausdorff space each point other than $x$ has an open neighbourhood that does not contain $x$, so $\{x\}$ is closed. In a $T_1$ space the set in the definition of $T_D$ is empty. If two different points $x$ and $y$ of any space lie in the same open sets, then they have the same closure, and $\overline{\{x\}} \setminus \{x\}$ contains $y$ but not $x$, so it is not closed. The closure of a point is irreducible, so in a sober space different points have different closures. In a Hausdorff space an irreducible subset has only one point. In the third part the whole space is irreducible and is not the closure of a point. In the fourth part the irreducible closed subsets are the sets $\{n\}$ with $n \in \mathbb{N}$ and the whole space, which is the closure of $\infty$, and $\mathbb{N}$ is not closed. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Aull and Thron for the axiom $T_D$ and its place between $T_0$ and $T_1$, and in the book of Picado and Pultr for the comparison of sober spaces with $T_D$ spaces, compare the statement with them and give the places.

## Depends on

- [Hausdorff space](../../hausdorff-separation/hausdorff-space.md)
- [Closed set](../../../topological-spaces/open-and-closed-sets/closed-set.md)
- [Closure of a subset](../../../topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Intersection test for irreducibility](../../irreducible-sets-and-locally-closed-subsets/irreducible-subsets/intersection-test-for-irreducibility.md)
- [Generic points of irreducible closed sets](../../irreducible-sets-and-locally-closed-subsets/quasi-sober-spaces/generic-points-of-irreducible-closed-sets.md), where the point need not be unique

## Proof depends on

- [A point lies in the closure of a subset of a topological space iff every open set containing the point meets the subset](../../../topological-spaces/closure-neighbourhood-characterization.md)

## Sources

- C. E. Aull and W. J. Thron, *Separation axioms between $T_0$ and $T_1$*, Indagationes Mathematicae 24 (1962), 26–37 (not read; unverified).
- J. Picado and A. Pultr, *Frames and Locales: Topology without points*, Birkhäuser, 2012 (not read; unverified).
