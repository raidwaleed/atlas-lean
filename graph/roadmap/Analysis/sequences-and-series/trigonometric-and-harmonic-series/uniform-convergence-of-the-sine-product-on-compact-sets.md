# Uniform convergence of the sine product on compact sets

Let $K$ be a compact subset of $\mathbb C$. For each finite subset $F$ of the positive integers put

$$
Q_F(z)=\prod_{n\in F}\left(1-\frac{z^2}{n^2}\right).
$$

There is a function $Q:\mathbb C\to\mathbb C$ such that for every $\varepsilon>0$ there is a finite set $F_0$ of positive integers with

$$
|Q_F(z)-Q(z)|<\varepsilon
$$

for all finite $F\supseteq F_0$ and all $z\in K$. The compact set need not avoid zero or any of the other integers.

## Sources

- Mathlib, [`multipliableUniformlyOn_euler_sin_prod_on_compact`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Cotangent.lean#L122-L127) in `Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent`. The index $n$ is $j+1$ in [`sineTerm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Cotangent.lean#L82).
- Mathlib, [`MultipliableUniformlyOn.exists`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/UniformOn.lean#L52-L56) and [`hasProdUniformlyOn_iff_tendstoUniformlyOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/UniformOn.lean#L65-L68) for the finite-subset formulation of uniform convergence.
