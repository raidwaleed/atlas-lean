# Continuation of the Gauss hypergeometric function to the slit plane

Let $a, b, c \in \mathbb{C}$ with $c \notin \{0, -1, -2, \dots\}$. Write $(x)_n = x(x+1)\cdots(x+n-1)$ for the rising factorial, with $(x)_0 = 1$. The Gauss hypergeometric series is

$$
F(a, b; c; z) = {}_2F_1(a, b; c; z) = \sum_{n \ge 0} \frac{(a)_n (b)_n}{(c)_n\, n!}\, z^n ,
$$

the case $p = 2$, $q = 1$ of the [generalized hypergeometric function](generalized-hypergeometric-series/generalized-hypergeometric-value.md).

**Theorem.** The series converges for $|z| < 1$, and its sum on that disc has a holomorphic continuation to the slit plane $\mathbb{C} \setminus [1, \infty)$.

## Remarks

The source's claims beyond the statement above. This continuation, also written $F(a, b; c; z)$, is the principal branch of the hypergeometric function: the first source defines the function by the Gauss series on the disc $|z| < 1$ and by analytic continuation elsewhere, and calls the branch obtained by introducing a cut from $1$ to $+\infty$ on the real axis the principal branch. The first source also notes that $F(a, b; c; z)$ in general does not exist when $c$ is a nonpositive integer, which is why such $c$ are excluded here.

## Proof sketch

Suppose first that $\operatorname{Re} b > 0$ and $\operatorname{Re}(c - b) > 0$. For $|z| < 1$, expand $(1 - zt)^{-a}$ in its binomial series and integrate term by term against the beta weight. This gives

$$
F(a, b; c; z) = \frac{1}{\mathrm{B}(b, c - b)} \int_0^1 t^{b - 1} (1 - t)^{c - b - 1} (1 - zt)^{-a}\, dt ,
$$

where $\mathrm{B}$ is the beta function and the power $(1 - zt)^{-a}$ is principal. For $z \notin [1, \infty)$ and $0 \le t \le 1$ the number $1 - zt$ is not in $(-\infty, 0]$, so the right side is defined on the slit plane. It is holomorphic there, by differentiation under the integral sign.

The general case follows from two relations for $|z| < 1$, which are proved by comparing coefficients:

$$
F(a, b; c; z) = F(a, b; c + 1; z) + \frac{ab\,z}{c(c + 1)}\, F(a + 1, b + 1; c + 2; z),
$$

$$
F(a, b; c; z) = F(a, b + 1; c; z) - \frac{a z}{c}\, F(a + 1, b + 1; c + 1; z).
$$

If the two functions on the right side of a relation have holomorphic continuations to the slit plane, so has the left side. The functions on the right side of the first relation have a value of $\operatorname{Re}(c - b)$ that is larger by $1$, and a value of $\operatorname{Re} b$ that is not smaller. So repeated use of it removes the condition on $c - b$ when $\operatorname{Re} b > 0$. Both functions on the right side of the second relation have a value of $\operatorname{Re} b$ that is larger by $1$, and repeated use of it removes the condition on $b$. The third parameter never becomes $0$ or a negative integer.

## Sources

- NIST Digital Library of Mathematical Functions, Release 1.2.8 of 2026-09-15, §15.2(i) and §15.2(ii), <https://dlmf.nist.gov/15.2>.
- M. Abramowitz and I. A. Stegun (eds.), *Handbook of Mathematical Functions*, National Bureau of Standards Applied Mathematics Series 55, 1964, 15.1.1, p. 556 (convergence for $|z| < 1$).
- The proofs the first source refers to: for §15.2(i), G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999, §2.1; for §15.2(ii), F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997 (a reprint, with corrections, of the Academic Press edition of 1974), Chapter 5, Theorem 9.1, and N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical Physics*, John Wiley & Sons, 1996, §5.1.
