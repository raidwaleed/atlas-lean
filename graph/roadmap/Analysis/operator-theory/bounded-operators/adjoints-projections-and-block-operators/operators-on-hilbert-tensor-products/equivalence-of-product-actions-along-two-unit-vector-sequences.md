# Equivalence criterion for product actions along two sequences of unit vectors

Let $(H_k)_{k\ge1}$ be separable complex Hilbert spaces. For each $k$ let $\mathcal S_k$ be a set of unitary operators on $H_k$ that is closed under taking adjoints and acts irreducibly (the only closed subspaces of $H_k$ invariant under every $u\in\mathcal S_k$ are $\{0\}$ and $H_k$), and let $G$ be the set of sequences $u=(u_k)_{k\ge1}$ with $u_k\in\mathcal S_k\cup\{I_{H_k}\}$ for every $k$ and $u_k=I_{H_k}$ for all but finitely many $k$. Let $(\Omega_k)_{k\ge1}$ and $(\Omega'_k)_{k\ge1}$ be two sequences of unit vectors with $\Omega_k,\Omega'_k\in H_k$. On the incomplete infinite tensor products $H=\bigotimes_{k\ge1}(H_k,\Omega_k)$ and $H'=\bigotimes_{k\ge1}(H_k,\Omega'_k)$, let $\pi(u)$ and $\pi'(u)$ be the unitary operators acting on product vectors by $\bigotimes_k x_k\mapsto\bigotimes_k u_kx_k$.

Some unitary operator $W:H\to H'$ satisfies $W\pi(u)=\pi'(u)W$ for every $u\in G$ if and only if

$$
\sum_{k\ge1}\bigl(1-|\langle\Omega_k,\Omega'_k\rangle|\bigr)<\infty .
$$

The condition involves only the absolute values $|\langle\Omega_k,\Omega'_k\rangle|$: for every real sequence $(\theta_k)$, the sequences $(\Omega_k)$ and $(e^{i\theta_k}\Omega_k)$ give unitarily equivalent actions. When every $\langle\Omega_k,\Omega'_k\rangle$ is nonzero, the series diverges exactly when $\prod_{k\le n}|\langle\Omega_k,\Omega'_k\rangle|\to0$ as $n\to\infty$.

## Depends on

- [Incomplete infinite tensor product of Hilbert spaces along unit vectors](../../../../hilbert-spaces/separable-hilbert-spaces/product-and-sum-models-for-hilbert-tensors/incomplete-infinite-tensor-product-along-unit-vectors.md)
- [Irreducibility of finitely supported product actions on an incomplete tensor product](irreducible-product-action-on-an-incomplete-tensor-product.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Proof depends on

- [Bounded Borel functions preserve commutation](../../../spectral-theory/partial-hilbert-operators/bounded-commutants-and-the-borel-calculus/bounded-borel-functions-preserve-commutation.md)
- [Von Neumann's double commutant theorem](../../../../operator-algebras/von-neumann-algebras/von-neumann-bicommutant-theorem/von-neumann-double-commutant-tfae.md)
- [Kaplansky density theorem](../../../../operator-algebras/von-neumann-algebras/kaplansky-density-theorem/kaplansky-density-theorem.md)
- [Completed tensor map of two bounded operators](../../../../hilbert-spaces/hilbert-tensor-products/map-lcompletion.md)

## Expansion

The criterion is derived here. A good expansion matches it with a published account of von Neumann's weak equivalence of reference sequences, with an exact locator, and splits off the two directions: the strong vanishing of the finite-stage projections onto $\Omega_1\otimes\cdots\otimes\Omega_n$ on $H'$ when the series diverges, and the construction of the intertwining unitary when it converges.

## Sources

- John von Neumann, "On infinite direct products", *Compositio Mathematica* 6 (1939), 1–77, credited for the incomplete infinite tensor product only (not read; unverified). The criterion above is derived here.
