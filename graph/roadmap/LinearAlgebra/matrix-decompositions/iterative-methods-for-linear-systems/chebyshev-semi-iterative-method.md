# Chebyshev semi-iterative method for symmetric positive definite systems

Let $A$ be a real symmetric $n \times n$ matrix, $n \ge 1$, all of whose eigenvalues lie in an interval $[a, c]$ with $0 < a < c$. Let $b, x_0 \in \mathbb{R}^n$, let $x^* = A^{-1} b$, and put

$$\theta = \frac{c + a}{2}, \qquad \delta = \frac{c - a}{2}, \qquad \sigma = \frac{c + a}{c - a} > 1.$$

Let $\rho_0 = 1 / \sigma$ and $\rho_k = 1 / (2\sigma - \rho_{k-1})$ for $k \ge 1$; all these numbers are defined and lie in $(0, 1)$. The Chebyshev semi-iterative method computes, with $r_k = b - A x_k$,

$$x_1 = x_0 + \frac{1}{\theta}\, r_0, \qquad x_{k+1} = x_k + \rho_k \rho_{k-1} (x_k - x_{k-1}) + \frac{2 \rho_k}{\delta}\, r_k \quad (k \ge 1).$$

For $k \ge 0$ let $T_k$ be the [Chebyshev polynomial of the first kind](../../../Algebra/orthogonal-polynomials/chebyshev-polynomials-of-the-first-kind/chebyshev-t.md) and put

$$P_k(t) = \frac{1}{T_k(\sigma)}\, T_k\Bigl( \frac{c + a - 2t}{c - a} \Bigr).$$

Then, for every $k \ge 0$:

1. $x^* - x_k = P_k(A)\, (x^* - x_0)$.
2. $P_k$ has degree $k$ and $P_k(0) = 1$. Among all real polynomials $p$ of degree at most $k$ with $p(0) = 1$, the maximum of $|p(t)|$ over $t \in [a, c]$ is smallest for $p = P_k$ and for no other $p$. The smallest value is $1 / T_k(\sigma)$.
3. With $\kappa = c / a$, in the Euclidean norm,

    $$\|x^* - x_k\|_2 \le \frac{1}{T_k(\sigma)}\, \|x^* - x_0\|_2 \le 2 \Bigl( \frac{\sqrt{\kappa} - 1}{\sqrt{\kappa} + 1} \Bigr)^k \|x^* - x_0\|_2.$$

## Expansion

One has $\rho_k = T_k(\sigma) / T_{k+1}(\sigma)$, and the three-term recurrence of the Chebyshev polynomials turns into the recurrence of the method for the vectors $P_k(A)(x^* - x_0)$. This gives the first claim. For $k \ge 1$, $P_k$ takes the values $(-1)^j / T_k(\sigma)$ at the $k + 1$ points $t_j = \theta - \delta \cos(j \pi / k)$ of $[a, c]$, $0 \le j \le k$. Let $p$ have degree at most $k$ and $p(0) = 1$, and let $|p|$ be at most $1 / T_k(\sigma)$ on $[a, c]$. Lagrange interpolation at these points writes $0 = P_k(0) - p(0)$ as a sum of terms of one sign, so $P_k - p$ vanishes at all $k + 1$ points and is $0$. For $k = 0$ the constant $1$ is the only polynomial that is allowed. The third claim follows from the first, since a polynomial in a symmetric matrix has norm at most the maximum of its absolute value on the eigenvalues. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Saad's book for Chebyshev acceleration and in the article of Golub and Varga for the semi-iterative method, compare the recurrence, the optimal polynomial and the bound with them and give the places.

## Depends on

- [Chebyshev polynomial of the first kind](../../../Algebra/orthogonal-polynomials/chebyshev-polynomials-of-the-first-kind/chebyshev-t.md)

## Proof depends on

- [Degree of a Chebyshev polynomial of the first kind](../../../Algebra/orthogonal-polynomials/chebyshev-polynomials-of-the-first-kind/nat-degree-t.md)
- [Chebyshev polynomials are bounded by one on \[−1, 1\]](../../../Algebra/orthogonal-polynomials/chebyshev-polynomials-of-the-first-kind/abs-eval-t-real-le-one.md)
- [The Chebyshev polynomial at the image of the origin under the map of an interval onto \[−1, 1\]](../../../Analysis/approximation-theory/minimax-property-of-the-chebyshev-polynomials/chebyshev-value-at-the-image-of-the-origin.md)
- [Polynomial action bound for symmetric matrices](gmres/polynomial-action-bound-for-symmetric-matrices.md)

## Sources

- Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003 (not read; unverified).
- G. H. Golub and R. S. Varga, Chebyshev semi-iterative methods, successive overrelaxation iterative methods, and second order Richardson iterative methods, *Numerische Mathematik* 3 (1961), 147–168 (not read; unverified).
