# Irreducibility of finitely supported product actions on an incomplete tensor product

Let $(H_k)_{k\ge1}$ be separable complex Hilbert spaces, let $\Omega_k\in H_k$ be unit vectors, and let $H=\bigotimes_{k\ge1}(H_k,\Omega_k)$ be the incomplete infinite tensor product, spanned densely by the product vectors $\bigotimes_k x_k$ with $x_k\in H_k$ and $x_k=\Omega_k$ for all but finitely many $k$. For each $k$ let $\mathcal S_k$ be a set of unitary operators on $H_k$ that is closed under taking adjoints and acts irreducibly: the only closed subspaces of $H_k$ invariant under every $u\in\mathcal S_k$ are $\{0\}$ and $H_k$. Let $G$ be the set of sequences $u=(u_k)_{k\ge1}$ with $u_k\in\mathcal S_k\cup\{I_{H_k}\}$ for every $k$ and $u_k=I_{H_k}$ for all but finitely many $k$.

1. For every $u\in G$ there is exactly one unitary operator $\pi(u)$ on $H$ with $\pi(u)\bigotimes_k x_k=\bigotimes_k u_kx_k$ for every product vector $\bigotimes_k x_k$.
2. The operators $\pi(u)$, $u\in G$, act irreducibly on $H$: the only closed subspaces of $H$ invariant under every $\pi(u)$ are $\{0\}$ and $H$.

## Depends on

- [Incomplete infinite tensor product of Hilbert spaces along unit vectors](../../../../hilbert-spaces/separable-hilbert-spaces/product-and-sum-models-for-hilbert-tensors/incomplete-infinite-tensor-product-along-unit-vectors.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Proof depends on

- [Bounded Borel functions preserve commutation](../../../spectral-theory/partial-hilbert-operators/bounded-commutants-and-the-borel-calculus/bounded-borel-functions-preserve-commutation.md)
- [Von Neumann's double commutant theorem](../../../../operator-algebras/von-neumann-algebras/von-neumann-bicommutant-theorem/von-neumann-double-commutant-tfae.md)
- [Kaplansky density theorem](../../../../operator-algebras/von-neumann-algebras/kaplansky-density-theorem/kaplansky-density-theorem.md)
- [Completed tensor map of two bounded operators](../../../../hilbert-spaces/hilbert-tensor-products/map-lcompletion.md)

## Expansion

Both items are derived here. A good expansion matches them with a published account of product representations on incomplete infinite tensor products, with an exact locator, and splits off the single-factor step that an irreducible set of unitaries closed under adjoints has only the scalar operators in its commutant.

## Sources

- John von Neumann, "On infinite direct products", *Compositio Mathematica* 6 (1939), 1–77, credited for the incomplete infinite tensor product only (not read; unverified). The statements above are derived here.
