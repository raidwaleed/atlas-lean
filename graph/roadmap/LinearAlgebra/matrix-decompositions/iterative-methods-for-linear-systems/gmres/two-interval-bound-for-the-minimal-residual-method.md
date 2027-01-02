# Two-interval bound for the minimal residual method

Let $a \ge b > 0$ and $d \ge c > 0$ be real numbers with $a - b = d - c$. Let $A$ be a real symmetric $n \times n$ matrix, $n \ge 1$, all of whose eigenvalues lie in

$$[-a, -b] \cup [c, d].$$

Let $f, x_0 \in \mathbb{R}^n$ and $r_0 = f - A x_0$. For $k \ge 0$ let $x_k$ be a $k$-th iterate of the minimal residual method for $A x = f$ with initial guess $x_0$, that is, a [GMRES iterate](is-gmresiterate.md): $x_k$ minimizes the Euclidean norm $\|f - A x\|_2$ over all $x \in x_0 + \mathcal{K}_k(A, r_0)$, where $\mathcal{K}_k(A, r_0)$ is the [Krylov subspace](../conjugate-gradient-method/krylov.md) spanned by $r_0, A r_0, \dots, A^{k-1} r_0$. Then

$$\|f - A x_k\|_2 \le 2 \Bigl( \frac{\sqrt{ad} - \sqrt{bc}}{\sqrt{ad} + \sqrt{bc}} \Bigr)^{\lfloor k/2 \rfloor} \|r_0\|_2,$$

where a zeroth power is $1$, also if its base is $0$.

## Expansion

The polynomial $u(t) = t\,(t + b - c)$ vanishes at $0$, and because the two intervals have the same length, it maps each of them into $[bc, ad]$. Let $m = \lfloor k/2 \rfloor$. If $bc < ad$, the normalized Chebyshev bound gives a polynomial $q$ of degree at most $m$ with $q(0) = 1$ whose absolute value on $[bc, ad]$ is at most $2$ times the $m$-th power in the statement. If $bc = ad$, take $q = 1$ for $m = 0$ and $q(s) = 1 - s / (bc)$ for $m \ge 1$. The polynomial $q(u(t))$ has degree at most $k$ and the value $1$ at $0$, so the residual of $x_k$ is at most as long as $q(u(A)) r_0$. The matrix is symmetric, so the length of $q(u(A)) r_0$ is at most $\|r_0\|_2$ times the maximum of $|q(u(t))|$ over the eigenvalues $t$ of $A$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Greenbaum's book for the bound on the residual of the minimal residual method for an indefinite matrix with eigenvalues in two intervals of equal length, compare the statement with it and give the place.

## Depends on

- [GMRES iterate](is-gmresiterate.md)
- [Krylov subspace](../conjugate-gradient-method/krylov.md)

## Proof depends on

- [The GMRES polynomial bound](rss-le-of-is-gmresiterate.md)
- [Polynomial action bound for symmetric matrices](polynomial-action-bound-for-symmetric-matrices.md)
- [Normalized Chebyshev bound on a positive interval](../../../../Analysis/approximation-theory/minimax-property-of-the-chebyshev-polynomials/normalized-chebyshev-bound-on-a-positive-interval.md)

## Sources

- A. Greenbaum, *Iterative Methods for Solving Linear Systems*, SIAM, 1997 (not read; unverified).
- C. C. Paige and M. A. Saunders, Solution of sparse indefinite systems of linear equations, *SIAM Journal on Numerical Analysis* 12 (1975), 617–629 (not read; unverified).
