# The Liouville function as a sum over square divisors

For every positive integer $n$,

$$
\lambda(n)=\sum_{\substack{d\ge1\\ d^2\mid n}}\mu\!\left(\frac{n}{d^2}\right),
$$

where $\lambda(n)=(-1)^{\Omega(n)}$ is the Liouville function and $\mu$ the [Möbius function](../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md). Equivalently, $\lambda=\mu*\mathbf 1_{\square}$ as a Dirichlet convolution, where $\mathbf 1_{\square}$ is the indicator of the positive squares.

## Depends on

- [Möbius function](../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md): the function $\mu$.

## Proof depends on

- The Dirichlet convolution $(f*g)(n)=\sum_{de=n}f(d)g(e)$ (Mathlib, `ArithmeticFunction.mul_apply`) of multiplicative functions is multiplicative, and two multiplicative functions agreeing on prime powers are equal (Mathlib, `ArithmeticFunction.IsMultiplicative.mul`, `ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers`); $\lambda$ and $\mu$ are multiplicative (Mathlib, `ArithmeticFunction.isMultiplicative_liouville`, `ArithmeticFunction.isMultiplicative_moebius`). So is $\mathbf 1_{\square}$: $n\ge1$ is a square exactly when every exponent in its factorization is even, and for $\gcd(m,n)=1$ the factorizations of $m$ and $n$ have disjoint prime supports and add (Mathlib, `Nat.factorization_mul_of_coprime`), so $mn$ is a square exactly when $m$ and $n$ are (plain text, for the even-exponent criterion).
- At $p^a$: $\lambda(p^a)=(-1)^a$ (Mathlib, `ArithmeticFunction.liouville_apply`, `ArithmeticFunction.cardFactors_apply_prime_pow`), the divisors of $p^a$ are the $p^i$, $i\le a$ (Mathlib, `Nat.divisors_prime_pow`), and $p^i$ is a square exactly when $i$ is even, so the convolution is $\sum_{2j\le a}\mu(p^{a-2j})$, in which only $a-2j\in\{0,1\}$ contributes (Mathlib, `ArithmeticFunction.moebius_apply_prime_pow`): it is $\mu(1)=1$ for even $a$ and $\mu(p)=-1$ for odd $a$.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
