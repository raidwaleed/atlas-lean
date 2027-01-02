# The epsilon-delta test for continuity at a point

Let $(X,d_X)$ and $(Y,d_Y)$ be pseudometric spaces. A map $f:X\to Y$
is continuous at $a\in X$ if and only if for every $\varepsilon>0$ there
is a $\delta>0$ such that for all $x\in X$,

$$
d_X(x,a)<\delta\quad\Longrightarrow\quad d_Y(f(x),f(a))<\varepsilon.
$$

## Sources

- Mathlib, [`Metric.continuousAt_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L874-L876).
