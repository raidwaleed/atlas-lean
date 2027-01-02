# Seidel–Stern theorem for continued fractions with positive elements

Let $b_0$ be a real number, and let $a_n > 0$ and $b_n > 0$ be real numbers for $n \ge 1$. Let $A_n$ and $B_n$, for $n \ge -1$, be the [numerators and denominators](convergents-and-their-determinant-formula.md) of the continued fraction

$$
b_0 + \cfrac{a_1}{b_1 + \cfrac{a_2}{b_2 + \cfrac{a_3}{b_3 + \cdots}}} ,
$$

that is, $A_{-1} = 1$, $A_0 = b_0$, $B_{-1} = 0$, $B_0 = 1$, and $A_n = b_n A_{n-1} + a_n A_{n-2}$ and $B_n = b_n B_{n-1} + a_n B_{n-2}$ for $n \ge 1$. By induction $B_n > 0$ for every $n \ge 0$. Define positive numbers $c_n$ by

$$
c_0 = 1 , \qquad c_n = \frac{1}{a_n c_{n-1}} \qquad (n \ge 1) .
$$

Then the sequence $(A_n / B_n)_{n \ge 0}$ has a limit in $\mathbb{R}$ if and only if

$$
\sum_{n=1}^{\infty} c_n b_n = \infty .
$$

In particular, if $a_n = 1$ for every $n \ge 1$, then $c_n = 1$ for every $n$, and the condition is $\sum_{n \ge 1} b_n = \infty$.

## Expansion

*Step 1: reduction to partial numerators $1$.* Put $d_n = c_n b_n > 0$ for $n \ge 1$, and let $A'_n$ and $B'_n$ be the numerators and denominators of the continued fraction with the same $b_0$, partial numerators $1$ and partial denominators $d_n$. Put $C_n = c_1 c_2 \cdots c_n$, with $C_0 = 1$. Then $A'_n = C_n A_n$ and $B'_n = C_n B_n$ for every $n \ge 0$. This is clear for $n = 0$. For $n = 1$ we have $c_1 a_1 = 1$, so $C_1 A_1 = c_1 b_1 b_0 + c_1 a_1 = d_1 b_0 + 1 = A'_1$ and $C_1 B_1 = c_1 b_1 = B'_1$. For $n \ge 2$ we have $C_n a_n = C_{n-2} c_{n-1} c_n a_n = C_{n-2}$, so

$$
C_n A_n = c_n b_n C_{n-1} A_{n-1} + C_{n-2} A_{n-2} = d_n A'_{n-1} + A'_{n-2} = A'_n
$$

by induction, and in the same way $C_n B_n = B'_n$. Hence $A'_n / B'_n = A_n / B_n$ for every $n \ge 0$, and it is enough to prove the theorem when $a_n = 1$ for every $n \ge 1$. Then $c_n = 1$ and $d_n = b_n$.

*Step 2: if $\sum_{n \ge 1} b_n < \infty$, there is no limit.* By the Stern–Stolz divergence theorem $(A_n / B_n)$ has no limit in $\mathbb{C} \cup \{\infty\}$, so it has none in $\mathbb{R}$.

*Step 3: if $\sum_{n \ge 1} b_n = \infty$, there is a limit.* We have $B_0 = 1$, $B_1 = b_1$ and $B_n = b_n B_{n-1} + B_{n-2} > B_{n-2}$ for $n \ge 2$. So $B_n \ge \beta$ for every $n \ge 0$, where $\beta = \min(1, b_1) > 0$. Put $u_n = B_{n-1} B_n$ for $n \ge 0$. Then $u_0 = 0$, and for $n \ge 1$

$$
u_n - u_{n-1} = B_{n-1} (B_n - B_{n-2}) = b_n B_{n-1}^2 \ge \beta^2 b_n > 0 .
$$

So $(u_n)$ is strictly increasing, and $u_n \ge \beta^2 (b_1 + \cdots + b_n) \to \infty$. By the determinant formula,

$$
\frac{A_n}{B_n} = b_0 + \sum_{k=1}^{n} \Bigl( \frac{A_k}{B_k} - \frac{A_{k-1}}{B_{k-1}} \Bigr) = b_0 + \sum_{k=1}^{n} \frac{(-1)^{k-1}}{u_k} \qquad (n \ge 0) .
$$

The numbers $1 / u_k$, $k \ge 1$, decrease to $0$, so $\sum_{k \ge 1} |1/u_k - 1/u_{k+1}| = 1/u_1 < \infty$, and the partial sums of $\sum_k (-1)^{k-1}$ are $0$ or $1$. By Dirichlet's test the series converges, and so does $(A_n / B_n)$.

This is the proof, and it is not part of the statement.

- Source-check: look in Lorentzen and Waadeland's book for the Seidel–Stern theorem, compare the statement with it, the positivity conditions on the elements included, and give the place.

## Depends on

- [Convergents of a continued fraction and their determinant formula](convergents-and-their-determinant-formula.md)

## Proof depends on

- [Stern–Stolz divergence theorem for partial numerators $1$ and absolutely summable partial denominators](stern-stolz-divergence-theorem.md)
- [Dirichlet's test for series](../convergence/exists-tendsto-sum-range-mul-of-bounded.md)

## Sources

- L. Lorentzen and H. Waadeland, *Continued Fractions with Applications*, Studies in Computational Mathematics 3, North-Holland, 1992 (not read; unverified).
- H. S. Wall, *Analytic Theory of Continued Fractions*, Van Nostrand, 1948 (not read; unverified).
