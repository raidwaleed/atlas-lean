# Sabidussi's characterisation of Cayley graphs by regular groups of automorphisms

Let $G$ be a group, finite or infinite. For a subset $S \subseteq G \setminus \{1\}$ with $S = S^{-1}$, let $\mathrm{Cay}(G, S)$ be the simple graph with vertex set $G$ in which $x$ and $y$ are adjacent exactly when $x^{-1} y \in S$. Let $\Gamma$ be a simple graph with a nonempty vertex set $V$, finite or infinite, and let $\mathrm{Aut}(\Gamma)$ be its automorphism group.

Then $\Gamma$ is isomorphic to $\mathrm{Cay}(G, S)$ for some $S \subseteq G \setminus \{1\}$ with $S = S^{-1}$ if and only if $\mathrm{Aut}(\Gamma)$ has a subgroup that is isomorphic to $G$ and acts regularly on $V$: for all $u, v \in V$ exactly one element of the subgroup sends $u$ to $v$.

## Expansion

The left translations $x \mapsto gx$ are automorphisms of $\mathrm{Cay}(G, S)$, and they form a group isomorphic to $G$ that acts regularly on the vertices. Conversely, let $G$ act regularly on $V$ by automorphisms of $\Gamma$, fix a vertex $v_0$, and let $S$ be the set of the $g \in G$ for which $g v_0$ is adjacent to $v_0$. Then $g \mapsto g v_0$ is an isomorphism from $\mathrm{Cay}(G, S)$ to $\Gamma$, because $x v_0$ and $y v_0$ are adjacent exactly when $v_0$ and $x^{-1} y v_0$ are. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Godsil and Royle's book for the characterisation of Cayley graphs by regular subgroups of the automorphism group, compare the statement with it, infinite groups included, and give the place.

## Depends on

- [Cayley digraph](../part-01/directed-cayley-graph.md)

## Proof depends on

None.

## Sources

- C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer, 2001, [doi:10.1007/978-1-4613-0163-9](https://doi.org/10.1007/978-1-4613-0163-9) (not read; unverified).
- G. Sabidussi, "On a class of fixed-point-free graphs", *Proceedings of the American Mathematical Society* 9 (1958), 800–804 (not read; unverified).
