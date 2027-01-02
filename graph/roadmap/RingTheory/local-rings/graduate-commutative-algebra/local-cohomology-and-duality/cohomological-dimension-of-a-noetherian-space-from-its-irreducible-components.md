# Cohomological dimension of a Noetherian space from its irreducible components

Let $X$ be a Noetherian topological space, meaning that every descending chain of closed sets
stabilizes. Suppose that the Krull dimension of $X$ is finite. For every sheaf $F$ of abelian
groups on $X$ and every integer $i \ge 0$,

$$
H^i(X,F) = 0 \quad\text{if } i > \dim X.
$$

The same bound holds on every open subspace $U$ for every sheaf of abelian groups on $U$,
with $\dim U$ in place of $\dim X$. On the empty space all these groups vanish, including in
degree zero.

## Depends on

- [Krull dimension from chains of irreducible closed sets](../../../../Topology/general-topology/krull-dimension-of-topological-spaces/lengths-of-irreducible-closed-chains.md)
- [Cohomology of an abelian sheaf](../../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cohomology-of-an-abelian-sheaf/statement.md)

## Proof depends on

- [The direct image functor on sheaves](../../../../Topology/sheaves-on-spaces/direct-and-inverse-images-of-sheaves/the-direct-image-functor-on-sheaves.md)
- [The Godement sheaf is flasque](../../../../Topology/sheaves-on-spaces/flasque-sheaves/godement-sheaf-is-flasque.md)
- [Flasque sheaves are acyclic](../../../../Topology/sheaves-on-spaces/flasque-sheaves/subsingleton-sheaf-h-succ-of-is-flasque.md)
- [Global sections of an acyclic sheaf resolution](../../../../Topology/sheaves-on-spaces/direct-and-inverse-images-of-sheaves/sections-of-an-acyclic-sheaf-resolution.md)

## Sources

- The bound is derived here using the linked conventions for dimension and sheaf cohomology.
- Reference for Grothendieck's vanishing theorem for sheaves: The Stacks Project, version
  a04446e (28 July 2026), Proposition 20.20.7 (not read; unverified).
