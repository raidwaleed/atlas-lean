# Asymptotic conditional tail expectation allocation for regularly varying risks

Let $X = (X_1, \dots, X_d)$ be a random vector with nonnegative components and marginal distribution functions $F_1, \dots, F_d$, $\bar F_1 = 1 - F_1$, such that

$$H_F(x) = \lim_{t \to \infty} \frac{P(X_1 > t x_1, \dots, X_d > t x_d)}{\bar F_1(t)}$$

exists for all $x \in [0, \infty]^d \setminus \{0\}$ and $H_F$ is non-degenerate. Let $\mu$ be the measure on $[0, \infty]^d \setminus \{0\}$ with $\mu((x_1, \infty] \times \dots \times (x_d, \infty]) = H_F(x)$ to which $P\bigl((X_1/t, \dots, X_d/t) \in \cdot\bigr)/\bar F_1(t)$ converges vaguely on $[0, \infty]^d \setminus \{0\}$ as $t \to \infty$; non-degenerate means that $H_F$ is not identically zero, so $\mu \ne 0$. Suppose $\bar F_1$ is regularly varying with index $-\alpha$, $\alpha > 1$: $\bar F_1(tx)/\bar F_1(t) \to x^{-\alpha}$ as $t \to \infty$ for every $x > 0$. Then $\mu$ is homogeneous, $\mu(cA) = c^{-\alpha}\mu(A)$ for $c > 0$. Hence it puts no mass on the points with an infinite coordinate, since $\mu(x : x_k > M) = M^{-\alpha}\mu(x : x_k > 1) \to 0$ as $M \to \infty$. It also puts no mass on any level set $\{x : x_k = z\}$ with $z > 0$ or $\{x : \sum_i x_i = c\}$ with $c > 0$, since uncountably many disjoint scaled copies of such a set lie in a set of finite measure. Finally $\mu(x : \sum_i x_i > 1) > 0$, because otherwise homogeneity would give $\mu(x : \sum_i x_i > c) = 0$ for every $c > 0$ and so $\mu = 0$. Let $S_d = X_1 + \dots + X_d$ and $\operatorname{VaR}_q[Y] = \inf\{y : P(Y \le y) \ge q\}$. Then for every $1 \le k \le d$, as $q \uparrow 1$,

$$E[X_k \mid S_d > \operatorname{VaR}_q[S_d]] \sim C_k\, \operatorname{VaR}_q[S_d],$$

where

$$C_k = \frac{\frac{1}{\alpha - 1}\, \mu(x : x_k > 1) + \int_0^1 \mu\bigl(x : x_k > z,\ \sum_{i=1}^d x_i > 1\bigr)\, dz}{\mu\bigl(x : \sum_{i=1}^d x_i > 1\bigr)}.$$

## Depends on

None. The statement uses only distribution functions and limits.

## Proof depends on

No proof is written here yet.

## Sources

- A. V. Asimit, E. Furman, Q. Tang and R. Vernic, "Asymptotics for risk capital allocations based on conditional tail expectation", *Insurance: Mathematics and Economics* 49(3):310–324, 2011, <https://doi.org/10.1016/j.insmatheco.2011.05.002>, Section 1 (VaR), Section 2.1, Assumption 2.1, (2.2), the vague limit (2.3) with the measure (2.4) and the remark after (2.4) on the non-degeneracy assumption, and Theorem 2.1.
