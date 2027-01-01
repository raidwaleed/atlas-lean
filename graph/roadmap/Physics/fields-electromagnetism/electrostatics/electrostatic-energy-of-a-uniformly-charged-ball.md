# Electrostatic energy of a uniformly charged ball

Let $\epsilon_0 > 0$, $R > 0$ and $Q \in \mathbb R$. Let the charge density $\rho$ on $\mathbb R^3$ be the constant $\rho_0 = 3Q/(4\pi R^3)$ on $\overline B(0, R)$ and $0$ outside, with Coulomb potential

$$\phi(x) = \frac{1}{4\pi\epsilon_0} \int_{\mathbb R^3} \frac{\rho(y)}{|x - y|}\, dy$$

and field $E = -\nabla\phi$. Then

$$U = \frac12 \int_{\mathbb R^3} \rho\, \phi \, dV = \frac{\epsilon_0}{2} \int_{\mathbb R^3} |E|^2\, dV = \frac35\, \frac{Q^2}{4\pi\epsilon_0 R} .$$

Of the field energy, $Q^2/(40\pi\epsilon_0 R)$ lies in the open ball $|x| < R$ and $Q^2/(8\pi\epsilon_0 R)$ in the region $|x| > R$.

The same energy is the sum of the costs of bringing up successive shells from infinity. Put $Q_r = Q r^3/R^3$, so that $dQ_r/dr = 4\pi\rho_0 r^2$. For $0 < r \le R$ the energy of the ball of radius $r$ with charge $Q_r$ has derivative $\frac{Q_r}{4\pi\epsilon_0 r}\,\frac{dQ_r}{dr}$ in $r$, and

$$\int_0^R \frac{Q_r}{4\pi\epsilon_0 r}\,\frac{dQ_r}{dr}\, dr = U = \frac{4\pi\rho_0^2 R^5}{15\epsilon_0} .$$

As $R \downarrow 0$ with $Q \ne 0$ fixed, $U \to \infty$.

## Remarks

The source's claims beyond the statement above. In this sense a point charge has infinite electrostatic self-energy. This is not part of the formal statement.

## Proof sketch

Insert the interior potential $\phi = Q(3 - r^2/R^2)/(8\pi\epsilon_0 R)$ and integrate in spherical shells: $\int_0^R (3 - r^2/R^2)\, 4\pi r^2\, dr = 16\pi R^3/5$. For the field form, integrate $|E|^2$ over $r < R$ and $r > R$ separately. The shell-by-shell form integrates $4\pi\rho_0^2 r^4/(3\epsilon_0)$ from $0$ to $R$.

The proof uses [Electric field of a uniformly charged ball](field-of-a-uniformly-charged-ball.md).

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 8-1, Eqs. (8.4)–(8.7); free online edition, California Institute of Technology, [Chapter 8](https://www.feynmanlectures.caltech.edu/II_08.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 28-1 (the infinite energy of a point charge); free online edition, California Institute of Technology, [Chapter 28](https://www.feynmanlectures.caltech.edu/II_28.html).
