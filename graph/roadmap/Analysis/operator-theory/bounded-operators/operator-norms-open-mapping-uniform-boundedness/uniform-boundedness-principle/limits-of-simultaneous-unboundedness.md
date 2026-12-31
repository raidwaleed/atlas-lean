# On the scalar field, two operator rows with unbounded norms can have no common subsequence of divergence, and in a Banach space of dimension at least two, uncountably many families with unbounded norms can have no common vector of unboundedness

Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$.

**Examples.**

1. On $X=\mathbb K$, for $n\ge1$ let $T_{1,n}x=nx$ when $n$ is even and $T_{1,n}x=0$ when $n$ is odd, and let $T_{2,n}x=nx$ when $n$ is odd and $T_{2,n}x=0$ when $n$ is even. Each row has unbounded operator norms, and every $x\neq0$ has $\limsup_n|T_{m,n}x|=\infty$ for $m=1,2$. But for no $x\in\mathbb K$ is there a sequence of indices $n_1<n_2<\cdots$ with $|T_{1,n_j}x|\to\infty$ and $|T_{2,n_j}x|\to\infty$.
2. Let $X$ be a Banach space over $\mathbb K$ of dimension at least two. For each $y\in X\setminus\{0\}$ there is a nonzero bounded linear functional on $X$ that vanishes at $y$. Choose one such functional $\varphi_y$ for each $y$, in any way, and let $\mathcal T_y=\{n\varphi_y:n\ge1\}$. Each family $\mathcal T_y$ has unbounded operator norms and common kernel $\ker\varphi_y$, uncountably many of these families are distinct, and no $x\in X$ has $\sup_{n\ge1}|n\varphi_y(x)|=\infty$ for every $y\neq0$.

See [Bounded linear operator between normed spaces, and its operator norm](../bounded-linear-operator.md) for the operator norm.

## Proof sketch

In the first example, a positive index is even or odd, so at each index one of the two values $T_{1,n}x$, $T_{2,n}x$ is $0$. On the indices where a row does not vanish, its norms are $n$ and its values have absolute value $n|x|$, which gives the first two claims.

In the second example, let $y\neq0$ and let $z$ be a vector outside the line spanned by $y$. This line is closed, and [Normalized closed-subspace separator with exact norm](../../../../banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/exists-annihilating-apply-eq-one-norm-eq.md) gives a bounded linear functional that vanishes at $y$ and takes the value $1$ at $z$. Now let the $\varphi_y$ be chosen. A vector $x\neq0$ lies in $\ker\varphi_x$, and $0$ lies in every kernel, so no vector has unbounded images in every family, and the kernels cover $X$. Each kernel is a proper closed subspace and has empty interior. By the [Baire category theorem for completely pseudometrizable spaces](../../../../../Topology/general-topology/baire-category-theorem.md) countably many of them do not cover $X$. So there are uncountably many distinct kernels, and families with distinct kernels are distinct.

## Sources

- Derived here.
