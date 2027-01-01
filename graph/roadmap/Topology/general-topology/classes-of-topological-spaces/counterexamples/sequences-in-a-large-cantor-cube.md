# Sequences in the Cantor cube indexed by the subsets of the natural numbers

Let $\mathcal{P}(\mathbb{N})$ be the set of all subsets of $\mathbb{N}$, and let $C = \{0, 1\}^{\mathcal{P}(\mathbb{N})}$ be the set of all functions $\mathcal{P}(\mathbb{N}) \to \{0, 1\}$ with the product topology, where $\{0, 1\}$ has the discrete topology. A space is *sequentially compact* if every sequence in it has a subsequence that converges to a point of the space.

Then $C$ is a compact Hausdorff space that is not sequentially compact. More precisely, let $x_n \in C$, for $n \in \mathbb{N}$, be the function with $x_n(A) = 1$ if $n \in A$ and $x_n(A) = 0$ if $n \notin A$. Then no subsequence of $(x_n)_{n \in \mathbb{N}}$ converges in $C$.

## Expansion

By Tychonoff's theorem $C$ is compact, and as a product of Hausdorff spaces it is Hausdorff. Let $n_0 < n_1 < \dots$ be natural numbers, and let $A = \{n_0, n_2, n_4, \dots\}$. Then $x_{n_k}(A)$ is $1$ for even $k$ and $0$ for odd $k$. If the subsequence $x_{n_0}, x_{n_1}, \dots$ converged in $C$, its values at $A$ would converge in $\{0, 1\}$, and so they would be constant from some index on, which they are not. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the books of Steen and Seebach and of Engelking for uncountable products that are compact and not sequentially compact, compare the statement with them and give the places.

## Depends on

- [Compact space](../../../topological-spaces/compact-space.md)
- [Hausdorff space](../../hausdorff-separation/hausdorff-space.md)
- [Product topology](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)

## Proof depends on

- [Tychonoff's theorem](../../../compactness/tychonoff-theorem.md)
- [Products of Hausdorff spaces are Hausdorff](../../hausdorff-separation/products-hausdorff.md)

## Related topics

- [In a pseudometrizable space, compact sets are exactly the sequentially compact sets](../../../topological-spaces/compact-iff-sequentially-compact.md)

## Sources

- L. A. Steen and J. A. Seebach, *Counterexamples in Topology*, second edition, Springer-Verlag, 1978 (not read; unverified).
- R. Engelking, *General Topology*, revised and completed edition, Heldermann Verlag, 1989 (not read; unverified).
