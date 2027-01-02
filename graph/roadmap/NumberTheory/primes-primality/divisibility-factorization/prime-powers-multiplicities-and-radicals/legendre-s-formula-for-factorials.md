# Legendre's formula for the exponent of a prime in a factorial

Let $p$ be a prime and let $N$ and $b$ be
natural numbers with $\lfloor \log_p N \rfloor < b$, where $\lfloor \log_p N \rfloor$ is taken to
be $0$ when $N = 0$. Then the exponent of $p$ in $N!$ equals
$\sum_{j=1}^{b-1} \lfloor N / p^j \rfloor$. The terms with $p^j > N$ are zero, so this is the sum over all $j \ge 1$.

## Sources

- Mathlib: [`Nat.factorization_factorial`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Factorization.lean#L42 "Nat.factorization_factorial").
