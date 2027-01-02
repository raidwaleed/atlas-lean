# Laplacian Schur complements are Laplacians and preserve terminal effective resistances

Let $G=(V,E,w)$ be a finite connected undirected multigraph with positive real edge weights and Laplacian $L$. Parallel edges and loops are allowed. Loops contribute zero to the Laplacian. For a nonempty proper set $T$ of terminals, put $N=V\setminus T$ and write

$$
S=\mathrm{SC}(L,T)=L_{TT}-L_{TN}L_{NN}^{-1}L_{NT}
$$

for the [Schur complement onto the terminals](schur-complement-onto.md). Use [effective resistance](../../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/effective-resistance-and-electrical-networks/effective-resistance.md) with the reciprocal of zero conductance taken as zero, in particular when the two terminals coincide.

**Terminal graph.** There exists a finite connected multigraph $G_T$ on $T$ with positive real edge weights and Laplacian $S$ such that for all $u,v\in T$,

$$
R_{\mathrm{eff}}^{G}(u,v)=R_{\mathrm{eff}}^{G_T}(u,v).
$$

**Minimum energy.** For every $x\in\mathbb R^T$, writing $(x,y)$ for the vector equal to $x$ on $T$ and $y$ on $N$, the minimum is attained and satisfies

$$
x^\top S x=\min_{y\in\mathbb R^N}(x,y)^\top L(x,y).
$$

**Sparsifier bounds.** Let $0 < \varepsilon < 1$. For every finite multigraph $H$ on $T$ with nonnegative real edge weights whose Laplacian satisfies the [spectral vertex sparsifier](is-spectral-vertex-sparsifier.md) inequalities $(1-\varepsilon)S\preceq L_H\preceq(1+\varepsilon)S$ in the positive semidefinite order, and all $u,v\in T$,

$$
\frac{R_{\mathrm{eff}}^G(u,v)}{1+\varepsilon}\le R_{\mathrm{eff}}^H(u,v)\le\frac{R_{\mathrm{eff}}^G(u,v)}{1-\varepsilon}.
$$

For every such $H$ and every demand $b\in\mathbb R^T$ with $\sum_{t\in T} b_t=0$, let $\tilde b$ extend $b$ by zero on $N$. Writing $A^+$ for the Moore–Penrose inverse of $A$, the electrical energies satisfy

$$
\frac{\tilde b^\top L^+\tilde b}{1+\varepsilon}\le b^\top L_H^+ b\le\frac{\tilde b^\top L^+\tilde b}{1-\varepsilon}.
$$

## Proof sketch

Ignore loops and sum parallel weights, writing $w_{av}$ for the total weight between distinct vertices and $\deg_w(v)=\sum_{a\ne v}w_{av}$. Eliminating one non-terminal vertex $v$ by Gaussian elimination replaces its star by a weighted clique on its neighbours (edge $\{a, b\}$ of weight $w_{av}w_{bv}/\deg_w(v)$), which is again a Laplacian of a connected graph; iterating over $N$ gives $\mathrm{SC}(L, T)$. The variational identity follows by minimizing the quadratic form over $y$, whose minimizer is $y = -L_{NN}^{-1}L_{NT}x$, i.e. harmonic extension. Connectivity follows by grounding: deleting the row and column of one terminal $t_0$ from $L$ leaves a positive-definite matrix, since $G$ is connected, and its Schur complement onto $T \setminus \{t_0\}$, which is $\mathrm{SC}(L, T)$ with the row and column of $t_0$ deleted, is positive definite by the block-matrix lemma, so the kernel of $\mathrm{SC}(L, T)$ is spanned by the all-ones vector. Effective resistance between distinct terminals is the inverse of the minimal energy of a unit potential difference, so it is determined by the quadratic form on $T$. Finally, $(1-\varepsilon)\mathrm{SC}(L, T) \preceq L_H \preceq (1+\varepsilon)\mathrm{SC}(L, T)$ with $\varepsilon < 1$ forces both matrices to have the same kernel, and inverting on its complement reverses the bounds (here $\dagger$ denotes the Moore–Penrose inverse), $\frac{1}{1+\varepsilon}\mathrm{SC}(L, T)^{\dagger} \preceq L_H^{\dagger} \preceq \frac{1}{1-\varepsilon}\mathrm{SC}(L, T)^{\dagger}$, which gives the bounds: for a zero-sum demand $b$, harmonic extension of a solution of $Sx=b$ solves $L(x,y)=\tilde b$, so $b^\top S^+b=\tilde b^\top L^+\tilde b$. Coincident terminals have resistance zero by convention.

## Remarks

The source's claims beyond the statement above.

Durfee, Gao, Goranci, and Peng give $1-\varepsilon$ and $1+\varepsilon$ as the lower and upper factors for terminal effective resistance, respectively, in Lemma 2.5 (not read; unverified).

## Sources

- Rasmus Kyng, Sushant Sachdeva, "Approximate Gaussian Elimination for Laplacians: Fast, Sparse, and Simple", FOCS (2016), arXiv:1605.02353 (not read; unverified).
- David Durfee, Yu Gao, Gramoz Goranci, Richard Peng, "Fully Dynamic Spectral Vertex Sparsifiers and Applications", STOC (2019), arXiv:1906.10530v1, Fact 2.2 and Lemma 2.5 (not read; unverified).
