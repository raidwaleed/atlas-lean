# Certifying a positive natural ceiling

Let $R$ be a semiring with a linear order and a [natural-valued floor and ceiling](../../../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/natural-valued-floor-and-ceiling/statement.md). Write $\bar k$ for the image in $R$ of a natural number $k$. For $x\in R$, the natural ceiling $\lceil x\rceil_+$ is the least natural number $k$ with $x\le\bar k$.

For every positive integer $m$,

$$
\lceil x\rceil_+=m\quad\Longleftrightarrow\quad \overline{m-1} < x\le\bar m.
$$

## Sources

- Mathlib, `Nat.ceil_eq_iff`, [Semiring, line 190](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Floor/Semiring.lean#L190 "Nat.ceil_eq_iff").
