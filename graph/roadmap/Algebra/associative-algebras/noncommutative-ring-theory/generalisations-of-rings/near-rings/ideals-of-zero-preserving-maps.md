# Ideals of the near-ring of zero-preserving maps of a group

Let $N$ be a [right near-ring](near-rings-of-maps-of-a-group.md): $(N, +)$ is a group, not assumed to be abelian, the multiplication is associative, and $(a + b)c = ac + bc$ for all $a, b, c \in N$. An *ideal* of $N$ is a [normal subgroup](../../../../../GroupTheory/group-basics/normal-subgroup.md) $I$ of $(N, +)$ such that

$$
in \in I \quad \text{and} \quad n(m + i) - nm \in I \qquad \text{for all } i \in I \text{ and } m, n \in N.
$$

The near-ring $N$ is *simple* if $N \ne \{0\}$ and $\{0\}$ and $N$ are its only ideals.

Let $(G, +)$ be a group with at least two elements, finite or infinite and not assumed to be abelian, and let $M_0(G)$ be the near-ring of the maps $f \colon G \to G$ with $f(0) = 0$, with the pointwise addition and the composition $(fg)(x) = f(g(x))$ as multiplication. Then $M_0(G)$ is simple.

## Expansion

Let $I$ be an ideal of $M_0(G)$ that contains a map $i$ with $i(a) = b \ne 0$. If $A$ is a set of nonzero elements of $G$ and $t$ is the map with the value $a$ on $A$ and $0$ elsewhere, then $it \in I$ has the value $b$ on $A$ and $0$ elsewhere. Let $h \in M_0(G)$. Suppose first that $G$ is finite. For $x \ne 0$ take $A = \{x\}$ and a map $n \in M_0(G)$ with $n(b) = h(x)$. The second condition on ideals, with $m = 0$, shows that $n(it) \in I$. This map has the value $h(x)$ at $x$ and $0$ elsewhere, and $h$ is a sum of such maps. Suppose now that $G$ is infinite. There is a subset $T$ of $G$ with as many elements as $G$ such that $T$ and $T + b$ are disjoint and $0 \notin T + b$: by transfinite recursion one chooses $|G|$ pairwise disjoint pairs $(t, t + b)$ that do not contain $0$, because at each stage fewer than $|G|$ elements $t$ are excluded, and $T$ consists of the first entries. Let $m \in M_0(G)$ map the nonzero elements of $G$ injectively into $T$, let $A$ be the set of all nonzero elements of $G$, and let $n \in M_0(G)$ be the map with $n(m(x) + b) = h(x)$ for $x \ne 0$ and with the value $0$ at all other elements. Then $n(m + it) - nm = h$, so $h \in I$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Berman and Silverman and in Pilz's book for the simplicity of the near-ring of zero-preserving maps, compare the statement, the definition of an ideal and the side of the distributive law with them and give the places.

## Depends on

- [Near-rings of maps of a group into itself](near-rings-of-maps-of-a-group.md)
- [Group](../../../../../GroupTheory/group-basics/group.md)
- [Normal subgroup](../../../../../GroupTheory/group-basics/normal-subgroup.md)

## Proof depends on

None.

## Sources

- G. Berman and R. J. Silverman, "Simplicity of near-rings of transformations", *Proceedings of the American Mathematical Society* 10 (1959), 456–459 (not read; unverified).
- G. Pilz, *Near-Rings: The Theory and Its Applications*, North-Holland Mathematics Studies 23, North-Holland, 1977 (not read; unverified).
