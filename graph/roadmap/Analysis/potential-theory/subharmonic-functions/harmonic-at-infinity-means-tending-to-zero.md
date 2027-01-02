# A harmonic function outside a ball, in dimension at least three, is harmonic at infinity if and only if it tends to zero at infinity

Let $n \ge 3$ and $R > 0$, and let $u : \{x \in \mathbb{R}^n : |x| > R\} \to \mathbb{R}$ be [harmonic](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md). Its [Kelvin transform](../fundamental-solutions-of-the-laplacian/kelvin-transform-preserves-harmonicity.md)

$$Ku(x) = |x|^{2-n}\, u\!\left(\frac{x}{|x|^2}\right), \qquad 0 < |x| < \frac1R,$$

is harmonic. Call $u$ *harmonic at infinity* if there is a harmonic function $v$ on the ball $\{|x| < 1/R\}$ that agrees with $Ku$ on $\{0 < |x| < 1/R\}$. Then $u$ is harmonic at infinity if and only if

$$\lim_{|x| \to \infty} u(x) = 0.$$

In that case $\lim_{|x| \to \infty} |x|^{n-2}\, u(x) = v(0)$.

## Expansion

For $0 < |y| < 1/R$ put $x = y/|y|^2$. Then $|x| = 1/|y| > R$ and $y = x/|x|^2$, and the definition of $Ku$ gives

$$u(x) = |y|^{n-2}\, Ku(y), \qquad |x|^{n-2}\, u(x) = Ku(y).$$

The map $y \mapsto x$ is a bijection from $\{0 < |y| < 1/R\}$ onto $\{|x| > R\}$, and $y \to 0$ if and only if $|x| \to \infty$.

If $u(x) \to 0$ as $|x| \to \infty$, then $|y|^{n-2}\, Ku(y) \to 0$ as $y \to 0$. Since $Ku$ is harmonic on $\{0 < |y| < 1/R\}$ and $n \ge 3$, it extends to a harmonic function on $\{|y| < 1/R\}$ by the theorem on isolated singularities.

Conversely, let $v$ be a harmonic function on $\{|y| < 1/R\}$ that agrees with $Ku$ for $y \ne 0$. Since $v$ is continuous at $0$, $Ku(y) \to v(0)$ as $y \to 0$. By the second formula $|x|^{n-2}\, u(x) \to v(0)$ as $|x| \to \infty$, and by the first formula $u(x) \to 0$, because $n \ge 3$. This proof is not part of the statement.

- Source-check: look in the book of Axler, Bourdon and Ramey for the characterisation of the functions that are harmonic at infinity, compare the statement with it and give the place.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [The Kelvin transform preserves harmonicity](../fundamental-solutions-of-the-laplacian/kelvin-transform-preserves-harmonicity.md)

## Proof depends on

- [An isolated singularity of a harmonic function in dimension at least three is removable if the function grows more slowly than the Newtonian kernel](removal-of-an-isolated-harmonic-singularity-in-space.md)

## Sources

- S. Axler, P. Bourdon and W. Ramey, *Harmonic Function Theory*, 2nd ed., Graduate Texts in Mathematics 137, Springer, 2001 (not read; unverified).
