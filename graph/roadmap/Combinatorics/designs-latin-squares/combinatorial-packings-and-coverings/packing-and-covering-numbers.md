# Packing designs, covering designs and their numbers

Let $v$, $k$ and $t$ be integers with $v \ge k \ge t \ge 1$, and let $V$ be a set with $v$ elements. Let $\mathcal{B}$ be a set of subsets of $V$ with exactly $k$ elements each, called *blocks*. The blocks are different from each other, and $\mathcal{B}$ may be empty.

- $\mathcal{B}$ is a *packing design* with parameters $(v, k, t)$ if every subset of $V$ with exactly $t$ elements is contained in at most one block.
- $\mathcal{B}$ is a *covering design* with parameters $(v, k, t)$ if every subset of $V$ with exactly $t$ elements is contained in at least one block.

The *packing number* $D(v, k, t)$ is the largest number of blocks of a packing design with parameters $(v, k, t)$. The *covering number* $C(v, k, t)$ is the smallest number of blocks of a covering design with parameters $(v, k, t)$.

The maximum and the minimum exist, because $V$ has finitely many subsets, the empty set of blocks is a packing design, and the set of all subsets with $k$ elements is a covering design. The two numbers depend on $v$, $k$ and $t$ and not on the choice of $V$.

## Expansion

- Source-check: look in the survey of Mills and Mullin for the definitions of packings, coverings and their numbers, compare the definitions with them, in particular whether a block may be repeated, and give the place.

## Depends on

- [Uniform hypergraphs](../../extremal-set-theory/uniform-hypergraphs/is-uniform.md)

## Proof depends on

None.

## Related topics

- [Keevash's existence theorem for Steiner systems](../existence-of-steiner-systems/steiner-systems-exist-for-large-n-holds.md)
- [Turán number](../../extremal-set-theory/hypergraph-turan/tur-n-systems/turan-number.md)

## Sources

- W. H. Mills and R. C. Mullin, *Coverings and packings*, in: J. H. Dinitz and D. R. Stinson (eds.), *Contemporary Design Theory: A Collection of Surveys*, Wiley, 1992, 371–399 (not read; unverified).
