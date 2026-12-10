# Binet formula for the $r$-Lucas polynomials (one double zero)

Let $K$ be a field of
characteristic zero, let $r \ge 1$ and $s$ be natural numbers, and let $x, y, \alpha \in K$ with
$\alpha \ne 0$. Suppose that $t^{r+1} - x t^r - y = (t - \alpha)^2 \tilde P(t)$ in $K[t]$, where
$\tilde P(t) = \prod_{k=1}^{r-1} (t - \beta_k)$ for pairwise distinct
$\beta_1, \dots, \beta_{r-1} \in K$, all different from $\alpha$. Then for every $n \ge 0$ the
$r$-Lucas polynomials of type $s$ satisfy

$$V^{(r,s)}_n(x, y) = \frac{\alpha^{n+r-1}}{\tilde P(\alpha)} \left( n \, \frac{r-s}{r} + r +
\frac{s}{r} - \alpha \, \frac{r-s}{r} \, \frac{\tilde P'(\alpha)}{\tilde P(\alpha)} \right) +
\sum_{k=1}^{r-1} \frac{\beta_k^n ((s+1) \beta_k - s x)}{(r+1) \beta_k - r x}.$$

The statement over an arbitrary field of characteristic zero is proved here.

The condition $\alpha \ne 0$ can't be dropped. For $r = 2$, $x = s = 1$ and $y = 0$, the polynomial
is $t^3 - t^2 = t^2 (t - 1)$, with the double zero $0$ and the simple zero $1$. At $n = 0$ the
formula then gives $1$, but $V^{(2,1)}_0(1, 0) = s + 1 = 2$. Besides $r = 2$, $y = 0$, the condition
rules out only the case $r = 1$, $x = y = 0$. In the paper's setting it always holds: there
$\alpha = rx/(r+1)$ and $x \ne 0$. The paper takes $1 \le s \le r$; the formula here holds for every
natural number $s$.

## Sources

- Sadjia Abbad and Hacène Belbachir, *The r-Fibonacci Polynomial and Its Companion Sequences Linked with Some Classical Sequences*, INTEGERS 25 (2025), Article A38, Theorem 1.
