# Cycles and trees in the components of a self-map

Let $A$ be a set, finite or infinite, and $f \colon A \to A$ a map. Write $f^n$ for the $n$-th iterate of $f$, with $f^0$ the identity. A *component* of $f$ is a class of the equivalence relation on $A$ in which $x$ and $y$ are related if $f^m(x) = f^n(y)$ for some integers $m, n \ge 0$. If $A$ is empty, there is no component. An element $x \in A$ is *cyclic* if $f^n(x) = x$ for some $n \ge 1$.

Let $K$ be a component of $f$, and let $Z$ be the set of the cyclic elements in $K$.

1. Suppose that $Z$ is not empty. Then $Z$ is a single cycle: for each $z \in Z$, if $p \ge 1$ is the least integer with $f^p(z) = z$, then $z, f(z), \dots, f^{p-1}(z)$ are $p$ different elements, and $Z$ is the set of these elements. For each $x \in K$ there is an integer $h \ge 0$ with $f^h(x) \in Z$; let $c(x)$ be the element $f^h(x)$ for the least such $h$. For $z \in Z$ put $T_z = \{ x \in K : c(x) = z \}$. Then $z$ is the only cyclic element of $T_z$, one has $f(x) \in T_z$ and $f(x) \ne x$ for every $x \in T_z$ with $x \ne z$, and the simple graph with the vertex set $T_z$ and the edges $\{ x, f(x) \}$ for $x \in T_z$ with $x \ne z$ is a tree.
2. Suppose that $Z$ is empty. Then $f(x) \ne x$ for every $x \in K$, and the simple graph with the vertex set $K$ and the edges $\{ x, f(x) \}$ for $x \in K$ is a tree.

## Expansion

The image under $f$ of a cyclic element is cyclic, and every element of the forward orbit of a cyclic element $z$ has $z$ in its own forward orbit. So two cyclic elements of one component lie in the forward orbits of each other. This gives the first claims of item 1. In the graph on $T_z$ the edges give a walk from each vertex $x$ through its iterates to $z$, and in the graph of item 2 they give walks from any two vertices to a common iterate, so both graphs are connected. Suppose that one of these graphs had a cycle with $k$ vertices, and so with $k$ edges. Each edge is $\{ x, f(x) \}$ for a vertex $x$ of the cycle, and each vertex gives at most one edge in this way. So every vertex $x$ of the cycle gives exactly one edge of it, and $f$ maps the finite set of these $k$ vertices into itself. Then a vertex of the cycle is a cyclic element. In item 2 there is no such element. In item 1 it would be $z$, but $z$ gives no edge in this way. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Jakubíková-Studenovská and Pócs for the description of the connected components of a monounary algebra, compare the statement with it and give the place.

## Depends on

- [Definition of iteration of a self-map](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/iteration-of-a-self-map/definition-of-iteration-of-a-self-map.md)
- [Grand orbit equivalence relation](../../../../Dynamics/topological-symbolic-dynamics/preperiodic-points-and-grand-orbits/grand-orbit-setoid.md), for the relation whose classes are the components
- [Tree (undirected simple graph)](../../../../GraphTheory/paths-cycles-connectivity/trees/tree.md)

## Proof depends on

- [Applying an iterate at a sum of indices](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/iteration-of-a-self-map/applying-an-iterate-at-a-sum-of-indices.md)

## Related topics

- [Functional graphs: transient depth, cycles and canonical cycle representatives](../../../../GraphTheory/directed-graphs/functional-graphs/functional-graph-transient-depth-and-cycles.md)

## Sources

- D. Jakubíková-Studenovská and J. Pócs, *Monounary Algebras*, P. J. Šafárik University, Košice, 2009 (not read; unverified).
