# Quadratic systems from one polynomial equation by product variables

Let $p\in\mathbb Z[x_1,\dots,x_n]$ be a polynomial with $s$ nonzero monomials whose coefficients have absolute value at most $a$. There are $N\in\mathbb N$, new variables $z_1,\dots,z_N$ and polynomials $q_0,q_1,\dots,q_N\in\mathbb Z[x_1,\dots,x_n,z_1,\dots,z_N]$, all computed from $p$, such that:

- each $q_j$ with $j\ge1$ is $z_j-vv'$ for two variables $v,v'$ among the $x_i$ and $z_1,\dots,z_{j-1}$;
- $q_0$ has degree at most $1$, at most $s$ nonzero monomials, and the coefficients of $p$;
- for every $x\in\mathbb N^n$, $p(x)=0$ exactly when there is $z\in\mathbb N^N$ with $q_0(x,z)=\dots=q_N(x,z)=0$, and then $z$ is unique.

In particular every $q_j$ has degree at most $2$, at most $\max(s,2)$ monomials and coefficients of absolute value at most $\max(a,1)$, and $N$ depends only on $p$.

## Depends on

None.

## Proof depends on

- A polynomial is the finite sum of its monomials, and evaluating a monomial gives the coefficient times the product of the powers (Mathlib, `MvPolynomial.as_sum`, `MvPolynomial.eval_eq`, `MvPolynomial.eval_monomial`).
- The equations are evaluated in $\mathbb Z$ after casting the natural assignment. Then $z_j-vv'=0$ gives $(z_j:\mathbb Z)=(v:\mathbb Z)(v':\mathbb Z)=((vv':\mathbb N):\mathbb Z)$, hence $z_j=vv'$ in $\mathbb N$ (Mathlib, `sub_eq_zero`, `Nat.cast_mul`, `Nat.cast_inj`); by induction on the number of factors of a monomial, its last product variable equals the monomial (plain text).
- Distinct monomials do not merge in $q_0$: each monomial of degree at least $2$ gets its own product variables, the monomials of degree $1$ are distinct variables $x_i$, and the constant monomial is $1$, so $q_0=\sum_Ma_MZ_M$ has one term for each monomial of $p$, with its coefficient (plain text).

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
