# A derivative within a set persists on subsets

Let $K$ be a nontrivially normed field, $F$ a [normed vector space](../../../banach-spaces/normed-spaces/normed-space.md) over $K$,
$f:K\to F$, $x\in K$, $v\in F$ and $S\subseteq T\subseteq K$.
If $v$ is [a derivative of $f$ at $x$ within $T$](derivative-vector-within-a-set.md),
then $v$ is a derivative of $f$ at $x$ within $S$.

The point $x$ need not lie in either set. The claim concerns the given
vector $v$ and does not require uniqueness of the derivative on $S$.

## Sources

- The mathlib Community, *mathlib4*, [`HasDerivWithinAt.mono`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Basic.lean#L370-L372).
