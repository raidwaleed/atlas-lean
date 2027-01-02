# Blasius contour-integral force and pitching-moment theorem

Let $K \subset \mathbb{C}$ be a compact body bounded by a positively oriented (counterclockwise) piecewise-$C^1$ simple closed curve $C = \partial K$, parametrized by $\gamma : [0,1] \to \mathbb{C}$. For a continuous function $f$ on $C$, $\oint_C f(z)\,dz$ denotes $\int_0^1 f(\gamma(t))\,\gamma'(t)\,dt$, and integrals in $dx$ and $dy$ along $C$ are read in the same way.

Let $\rho > 0$ be a constant fluid density. Let $W(z) = u(x,y) - iv(x,y)$, with $z = x + iy$, be the complex velocity and $p$ the real-valued pressure of a steady two-dimensional inviscid incompressible irrotational flow with zero body force, and assume:

- $W$ is holomorphic on $\mathbb{C} \setminus K$, and $W$ and $p$ are continuous on $(\mathbb{C} \setminus K) \cup C$;
- Bernoulli's law $p + \frac{1}{2}\rho|W|^2 = p_0$ holds on $\mathbb{C} \setminus K$ with a real constant $p_0$;
- $C$ is a streamline: $\operatorname{Im}\big(W(\gamma(t))\,\gamma'(t)\big) = 0$ at every $t \in (0,1)$ at which $\gamma'(t)$ exists, that is, $u\,dy - v\,dx = 0$ along $C$.

The net pressure force $(F_x, F_y)$ on $K$ and the counterclockwise pitching moment $M_0$ about the origin $z = 0$ are the integrals

$$
F_x = -\oint_C p\,dy, \qquad F_y = \oint_C p\,dx, \qquad M_0 = \oint_C p\,(x\,dx + y\,dy).
$$

**Theorem (Blasius).** Under these assumptions,

$$
F_x - i F_y = \frac{i\rho}{2}\oint_C W(z)^2\,dz, \qquad M_0 = \operatorname{Re}\!\left(-\frac{\rho}{2}\oint_C z\,W(z)^2\,dz\right).
$$

## Remarks

Because $W(z)^2$ and $z W(z)^2$ are holomorphic on $\mathbb{C} \setminus K$, Cauchy's theorem allows deforming $C$ to any positively oriented closed contour $C'$ enclosing $K$ in $\mathbb{C} \setminus K$ without changing $(F_x, F_y)$ or $M_0$. That is, the two contour integrals keep their values when $C$ is replaced by any piecewise-$C^1$ closed contour $C'$ in $\mathbb{C} \setminus K$ with winding number $1$ about every point of $K$; $C'$ need not be simple.

This is a general two-dimensional aerodynamic force theorem valid for arbitrary smooth closed profiles (not restricted to circles or Joukowski airfoils), enabling lift computation from far-field Laurent coefficients alone. Indeed, for a circle $C'$ about $0$ that encloses $K$ the two integrals are $2\pi i$ times the coefficients of $z^{-1}$ and $z^{-2}$, respectively, in the Laurent series of $W(z)^2$ outside this circle.

## Related results

- [The Bernoulli head is constant along a streamline](../bernoulli-s-theorem-along-a-streamline/bernoulli-along-streamline.md)
- [Complex velocity potential for steady two-dimensional irrotational incompressible flow](../rotational-fluid-motion/complex-velocity-potential-for-planar-irrotational-flow.md)
- [Blasius force](ideal-airfoil-models/blasius-force.md), for the contour integral over a circle
- [General Kutta–Joukowski circulation lift theorem](kutta-joukowski-lift-theorem.md), for the force and the circulation

## Proof sketch

(outline; not compared with the source's proof)

Along the counterclockwise contour $C$, the inward normal force element into the body is $(dF_x, dF_y) = p(-dy, dx)$, so $dF_x - i dF_y = -i p\,d\bar z$. Substituting Bernoulli's pressure $p = p_0 - \frac{1}{2}\rho W\overline{W}$ kills the constant $p_0$ around the closed curve and gives, up to the term $-i p_0\,d\bar z$, whose integral is $0$, $dF_x - i dF_y = \frac{i\rho}{2}W\overline{W}\,d\bar z$. Because $C$ is a streamline, $W\,dz$ is purely real along $C$, hence $\overline{W}\,d\bar z = W\,dz$, yielding $F_x - i F_y = \frac{i\rho}{2}\oint_C W(z)^2\,dz$. Similarly, $dM_0 = p(x\,dx + y\,dy) = \operatorname{Re}(p\,z\,d\bar z)$ yields the pitching-moment integral.

## Sources

- H. Blasius, "Funktionentheoretische Methoden in der Hydrodynamik", *Zeitschrift für Mathematik und Physik* 58, 90–110 (1910).
- G. K. Batchelor, *An Introduction to Fluid Dynamics* (Cambridge University Press, 1967), Chapter 6, pp. 406–415, [Cambridge Core](https://doi.org/10.1017/CBO9780511800955).
- L. M. Milne-Thomson, *Theoretical Hydrodynamics*, 5th ed. (Macmillan, 1968), Section 6.41.
