# Convergence of Richardson's iteration

Let $A$ be a real $n \times n$ matrix, $n \ge 1$, whose complex eigenvalues are all real, with smallest eigenvalue $\lambda_{\min}$ and largest $\lambda_{\max}$, and for $\alpha > 0$ consider Richardson's iteration

$$x_{k+1} = x_k + \alpha (b - A x_k),$$

the [splitting iteration](splitting-iteration.md) with iteration matrix $G_\alpha$, on real vectors, where $G_\alpha = I - \alpha A$ for every real $\alpha$. Write $\rho(G_\alpha)$ for the largest modulus of a complex eigenvalue of $G_\alpha$. For every real $\alpha$,

$$\rho(G_\alpha) = \max\{|1 - \alpha\lambda_{\min}|, |1 - \alpha\lambda_{\max}|\} .$$

Suppose that $\lambda_{\min} > 0$. For $\alpha > 0$ the iteration converges for every right-hand side $b$ and every starting vector $x_0$ exactly when $\alpha < 2/\lambda_{\max}$. Over all $\alpha > 0$, the value $\rho(G_\alpha)$ is smallest at $\alpha_{\mathrm{opt}} = 2/(\lambda_{\min} + \lambda_{\max})$, where

$$\rho(G_{\alpha_{\mathrm{opt}}}) = \frac{\lambda_{\max} - \lambda_{\min}}{\lambda_{\max} + \lambda_{\min}} .$$

If $\lambda_{\min} < 0 < \lambda_{\max}$, then $\rho(G_\alpha) > 1$ for every $\alpha > 0$.

## Sources

- Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd edition, SIAM, 2003, Section 4.2.1, Example 4.1, equations (4.31)–(4.32), and the computation of $\alpha_{\mathrm{opt}}$ and $\rho_{\mathrm{opt}}$ that follows it. <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>
