# A product identity for adjacent binomial coefficients

For all nonnegative integers $n$ and $k$,

$$
\binom{n}{k+1}(k+1)=\binom{n}{k}(n-k).
$$

Here $n-k$ is natural-number subtraction, equal to zero for $k>n$.
A binomial coefficient with lower index greater than $n$ is zero.
The identity requires no division and includes $k=n$.

## Sources

- Mathlib, [`Nat.choose_succ_right_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Basic.lean#L212-L215).
