# Evaluating a nodal polynomial

Let $R$ be a commutative ring with identity and $x:I\to R$ a family indexed by a set $I$. For a finite subset $S\subseteq I$, put $N_S(X)=\prod_{j\in S}(X-x(j))$ in $R[X]$. At any $a\in R$ its value is

$$
N_S(a)=\prod_{j\in S}(a-x(j)).
$$

No distinctness assumption on the nodes is needed. Both products for $S=\varnothing$ are empty products, with value $1$ in their respective rings.

## Sources

- Mathlib, [`Lagrange.eval_nodal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Lagrange.lean#L565-L566).
