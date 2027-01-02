# Stern–Stolz divergence theorem for partial numerators $1$ and absolutely summable partial denominators

Let $b_0, b_1, b_2, \dots$ be complex numbers with $\sum_{n \ge 1} |b_n| < \infty$. Let $A_n$ and $B_n$, for $n \ge -1$, be the [numerators and denominators](convergents-and-their-determinant-formula.md) of the continued fraction

$$
b_0 + \cfrac{1}{b_1 + \cfrac{1}{b_2 + \cfrac{1}{b_3 + \cdots}}} ,
$$

that is, $A_{-1} = 1$, $A_0 = b_0$, $B_{-1} = 0$, $B_0 = 1$, and $A_n = b_n A_{n-1} + A_{n-2}$ and $B_n = b_n B_{n-1} + B_{n-2}$ for $n \ge 1$. Then the limits

$$
P = \lim_{m \to \infty} A_{2m} , \quad Q = \lim_{m \to \infty} B_{2m} , \quad P' = \lim_{m \to \infty} A_{2m+1} , \quad Q' = \lim_{m \to \infty} B_{2m+1}
$$

exist in $\mathbb{C}$, and

$$
P' Q - P Q' = 1 .
$$

Consequently the continued fraction diverges, also when the value $\infty$ is admitted: for every $n \ge 0$ the numbers $A_n$ and $B_n$ are not both zero, and if $A_n / B_n$ is read as $\infty$ when $B_n = 0$, then the sequence $(A_n / B_n)_{n \ge 0}$ has no limit in the Riemann sphere $\mathbb{C} \cup \{\infty\}$.

## Expansion

*The limits exist.* Let $X_n$ stand for $A_n$ or for $B_n$, and put $M_n = \max(|X_n|, |X_{n-1}|)$ for $n \ge 0$. For $n \ge 1$ we have $|X_n| \le |b_n| |X_{n-1}| + |X_{n-2}| \le (1 + |b_n|) M_{n-1}$, so $M_n \le (1 + |b_n|) M_{n-1}$. Hence, for every $n \ge 0$,

$$
M_n \le M_0 \prod_{k=1}^{n} (1 + |b_k|) \le C , \qquad C = M_0 \exp \Bigl( \sum_{k \ge 1} |b_k| \Bigr) .
$$

So $|X_n - X_{n-2}| = |b_n X_{n-1}| \le C |b_n|$ for $n \ge 1$. The series $\sum_{m \ge 1} (X_{2m} - X_{2m-2})$ and $\sum_{m \ge 1} (X_{2m+1} - X_{2m-1})$ therefore converge absolutely. Their partial sums are $X_{2m} - X_0$ and $X_{2m+1} - X_1$, so $(X_{2m})$ and $(X_{2m+1})$ converge in $\mathbb{C}$.

*The identity.* The determinant formula with all partial numerators $1$ is $A_{n-1} B_n - A_n B_{n-1} = (-1)^n$. For $n = 2m + 1$ it says that $A_{2m+1} B_{2m} - A_{2m} B_{2m+1} = 1$, and $m \to \infty$ gives $P' Q - P Q' = 1$.

*Divergence.* By the determinant formula $A_n$ and $B_n$ are not both zero. By the identity $(P, Q) \ne (0, 0)$ and $(P', Q') \ne (0, 0)$. If complex numbers $x_m$, $y_m$, not both zero, satisfy $x_m \to x$ and $y_m \to y$ with $(x, y) \ne (0, 0)$, then $x_m / y_m \to x / y$ in the Riemann sphere, where a quotient with denominator $0$ is read as $\infty$. For $y \ne 0$ this holds because $y_m \ne 0$ for all large $m$. For $y = 0$ we have $x \ne 0$, so $x_m \ne 0$ for all large $m$ and $y_m / x_m \to 0$. So $A_{2m} / B_{2m} \to P / Q$ and $A_{2m+1} / B_{2m+1} \to P' / Q'$. If $(A_n / B_n)$ had a limit in the Riemann sphere, then $P / Q = P' / Q'$. If this common value is finite, then $P Q' = P' Q$; if it is $\infty$, then $Q = Q' = 0$, and again $P Q' = P' Q$. This contradicts the identity.

This is the proof, and it is not part of the statement.

- Source-check: look in Lorentzen and Waadeland's book for the Stern–Stolz theorem, compare the statement with it, in particular what it calls divergence, and give the place.

## Depends on

- [Convergents of a continued fraction and their determinant formula](convergents-and-their-determinant-formula.md)

## Proof depends on

- [Exponential bound on products](../../../Probability/nonparametric-survival/censored-data-and-the-kaplan-meier-estimator/product-integrals-and-the-functional-delta-metho/abs-prod-one-add-le.md)
- [Absolute summability in a complete seminormed group](../convergence/convergence-tests/summable-norms-imply-summability/absolute-summability-in-a-complete-seminormed-gr.md): for the two series of differences.

## Sources

- L. Lorentzen and H. Waadeland, *Continued Fractions with Applications*, Studies in Computational Mathematics 3, North-Holland, 1992 (not read; unverified).
