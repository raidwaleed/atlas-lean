# Vertex expansion of the finite quotients of a group with property (T)

Let $\Gamma$ be a discrete group with [Kazhdan's property (T)](../../../../Geometry/geometric-group-theory/kazhdan-property-t/almost-invariant-vectors-and-kazhdan-property-t.md), and let $S$ be a finite subset that generates $\Gamma$. For a normal subgroup $N$ of finite index let $G_N$ be the simple graph with vertex set $\Gamma / N$ in which two different cosets $x$ and $y$ are adjacent if $y = s x$ or $x = s y$ for some $s \in S$. Here $s$ acts on the cosets by $s (g N) = (s g) N$.

Then there is a real number $h > 0$, which depends on $\Gamma$ and $S$ and not on $N$, such that for every normal subgroup $N$ of finite index the graph $G_N$ is a [uniform vertex expander](../expander-graphs/is-uniform-vertex-expander.md) with parameter $h$: every set $A \subseteq \Gamma / N$ with $|A| \le |\Gamma / N| / 2$ has at least $h |A|$ vertices outside $A$ that are adjacent to a vertex of $A$.

Every vertex of $G_N$ has at most $2 |S|$ neighbours. So if $\Gamma$ has normal subgroups of arbitrarily large finite index, the graphs $G_N$ have bounded degree and unbounded order, and they are uniform vertex expanders with the common parameter $h$.

## Expansion

Property (T) gives a number $\kappa > 0$ such that a unitary representation of $\Gamma$ without nonzero invariant vectors has, for each vector $\xi \ne 0$, an element $s \in S$ with $\|\pi(s) \xi - \xi\| \ge \kappa \|\xi\|$. To pass from a Kazhdan pair with an arbitrary finite set to $S$, write the elements of that set as words in $S$ and its inverses; if none of these words is longer than $m \ge 1$, the constant is divided by at most $m$. Apply this to the functions on $\Gamma / N$ with sum zero, on which $\Gamma$ acts by translation; an invariant function is constant, so with sum zero it vanishes. For a nonempty set $A$ with $|A| \le |\Gamma / N| / 2$ take $\xi = 1_A - |A| / |\Gamma / N|$. Then $\|\xi\|^2 \ge |A| / 2$ and $\|\pi(s) \xi - \xi\|^2 = 2 |s A \setminus A|$, and the points of $s A \setminus A$ are neighbours of $A$ outside $A$. So $h = \kappa^2 / 4$ is possible. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Lubotzky for the expanders from finite quotients of a group with property (T), compare the statement, the kind of expansion and the convention for the graphs with it and give the place.

## Depends on

- [Almost-invariant vectors and Kazhdan's property (T) for locally compact groups](../../../../Geometry/geometric-group-theory/kazhdan-property-t/almost-invariant-vectors-and-kazhdan-property-t.md)
- [Uniform vertex expander](../expander-graphs/is-uniform-vertex-expander.md)
- [External neighbourhood](../expander-graphs/external-neighbor-set.md)

## Proof depends on

None.

## Sources

- G. A. Margulis, "Explicit constructions of concentrators", *Problems of Information Transmission* 9 (1973), 325–332 (not read; unverified).
- A. Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*, Birkhäuser, 1994 (not read; unverified).
