# Countable dense tests on a compact metric space

Let $(K,d)$ be a compact metric space. The space $C(K,\mathbb R)$ of real continuous functions on $K$ is separable in the uniform norm. Moreover, there is a countable dense set $D\subseteq C(K,\mathbb R)$ such that for every $f\in C(K,\mathbb R)$ and every $\varepsilon>0$ there is a $g\in D$ with

$$
\|f-g\|_\infty=\sup_{x\in K}|f(x)-g(x)|<\varepsilon.
$$

The space $K$ may be empty. Then every $f\in C(K,\mathbb R)$ has uniform norm zero, and the supremum over the empty set is read as zero.

See [Compact space](../../../../Topology/topological-spaces/compact-space.md), [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md) and [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md) for the notions used here.

## Proof sketch

If $K$ is empty, then $C(K,\mathbb R)$ has exactly one element. Let $K$ be nonempty. For every integer $m\ge1$, [compactness](../../../../Topology/compactness/compact-subsets/finite-subcover.md) gives finitely many points $x_1,\dots,x_N$ of $K$ whose open balls $B_i$ of radius $1/m$ about $x_i$ cover $K$. If $B_i\ne K$, let $w_i(y)$ be the distance from $y$ to $K\setminus B_i$; if $B_i=K$, put $w_i=1$. Each $w_i$ is continuous, since [the distance to a set is 1-Lipschitz](../../../../Topology/metric-spaces/distance-to-a-set.md), and it is positive on $B_i$ and zero outside $B_i$. The sum $w=w_1+\dots+w_N$ is therefore positive on $K$, and the functions $\varphi_i=w_i/w$ are continuous and nonnegative, have sum one, and vanish outside $B_i$. Let $D$ be the set of all sums $\sum_i q_i\varphi_i$ with rational $q_i$, for all $m\ge1$. It is countable. One can also use, in place of the balls $B_i$, smaller balls that still cover $K$ and whose closures lie inside the balls $B_i$, again with the weight one for a ball equal to $K$; then the closed support of each $\varphi_i$ lies inside $B_i$.

Let $f\in C(K,\mathbb R)$ and $\varepsilon>0$. By uniform continuity there is an $m\ge1$ such that $|f(y)-f(z)|<\varepsilon/2$ whenever $d(y,z)<1/m$. For this $m$ choose rational $q_i$ with $|f(x_i)-q_i|<\varepsilon/2$, and put $g=\sum_i q_i\varphi_i$. If $\varphi_i(y)>0$, then $d(y,x_i)<1/m$ and $|f(y)-q_i|<\varepsilon$. Hence $|f(y)-g(y)|\le\sum_i\varphi_i(y)|f(y)-q_i|<\varepsilon$ for every $y\in K$. The supremum of $|f-g|$ is attained on the nonempty compact space $K$, so it is less than $\varepsilon$.

## Sources

- Changyu Guo, notes on *Introduction to Geometric Measure Theory*, University of Fribourg, 26 December 2018, [§2.7, Theorem 2.52 and proof, pp. 24–25](https://homeweb.unifr.ch/wengerst/pub/GMT2019/IntroGMT.pdf#page=24), separability assertion.
- Mathlib, [`ContinuousMap.instSeparableSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/SecondCountableSpace.lean#L110-L112) for the compact-open topology on maps from a locally compact second-countable space to a second-countable space; [`ContinuousMap.tendsto_iff_tendstoUniformly`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/CompactConvergence.lean#L333-L338) for uniform convergence on a compact domain.
