# Restarted GMRES for real matrices with positive definite symmetric part

Let $A$ be a real $n \times n$ matrix, $n \ge 1$, whose symmetric part $\tfrac12 (A + A^{\mathsf T})$ is positive definite, let $\mu > 0$ be the smallest eigenvalue of the symmetric part and let $\|A\|_2$ be the spectral norm of $A$. Then $A$ is invertible and $\mu \le \|A\|_2$.

Let $b, x^{(0)} \in \mathbb{R}^n$ and let $m \ge 1$ be an integer, the restart length. For $j \ge 0$ let $x^{(j+1)}$ be an $m$-th [GMRES iterate](is-gmresiterate.md) for $A x = b$ with initial guess $x^{(j)}$. Then, for every $j \ge 0$,

$$\|b - A x^{(j)}\|_2 \le \Bigl( 1 - \frac{\mu^2}{\|A\|_2^2} \Bigr)^{jm/2} \|b - A x^{(0)}\|_2,$$

where a zeroth power is $1$, also if its base is $0$. In particular, $x^{(j)}$ converges to $A^{-1} b$ as $j \to \infty$.

## Expansion

Put $\alpha = \mu / \|A\|_2^2$. For every vector $v$, expanding the square gives $\|(I - \alpha A) v\|_2^2 \le (1 - \mu^2 / \|A\|_2^2) \|v\|_2^2$. The polynomial $(1 - \alpha t)^m$ has degree $m$ and the value $1$ at $0$. So the residual after a cycle is at most as long as $(I - \alpha A)^m$ applied to the residual before the cycle, and each cycle multiplies the bound by $(1 - \mu^2 / \|A\|_2^2)^{m/2}$, which is less than $1$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Saad's book for the convergence of restarted GMRES for positive definite matrices and in the article of Eisenstat, Elman and Schultz for the bound on one step, compare the statement with them and give the places.

## Depends on

- [GMRES iterate](is-gmresiterate.md)

## Proof depends on

- [The GMRES polynomial bound](rss-le-of-is-gmresiterate.md)

## Related topics

- [Elman field-of-values convergence bound for nonsymmetric GMRES](../../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/projection-methods-for-linear-systems/elman-field-of-values-gmres-bound.md)

## Sources

- Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003 (not read; unverified).
- S. C. Eisenstat, H. C. Elman, and M. H. Schultz, Variational iterative methods for nonsymmetric systems of linear equations, *SIAM J. Numer. Anal.* 20 (1983), 345–357 (not read; unverified).
