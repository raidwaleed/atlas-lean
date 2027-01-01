# Small-amplitude equations of the Foucault pendulum

To first order in the swing amplitude, a pendulum on the rotating Earth moves horizontally according to $\ddot x = -\omega_0^2x + 2\Omega_z\dot y$, $\ddot y = -\omega_0^2y - 2\Omega_z\dot x$, where $\omega_0 = \sqrt{g/\ell}$ for effective gravity $g$ and cable length $\ell$, and $\Omega_z = \Omega\sin\lambda$ is the local vertical component of the Earth's angular velocity. The statement below bounds the remainders of these equations.

**Model.** A point mass $m > 0$ hangs from a fixed point on an inextensible massless cable of length $\ell > 0$ at latitude $\lambda \in [-\pi/2, \pi/2]$. In the local frame fixed to the Earth ($x$ east, $y$ north, $z$ up, origin at the equilibrium position), the point of suspension is $p = (0, 0, \ell)$, and the mass stays on the lower branch

$$
z = \ell - \sqrt{\ell^2 - x^2 - y^2}
$$

of the sphere of radius $\ell$ about $p$. The Earth rotates with constant angular velocity $\boldsymbol\Omega = \Omega(0, \cos\lambda, \sin\lambda)$, $\Omega > 0$. The position $\mathbf r = (x, y, z)$ satisfies

$$
m\ddot{\mathbf r} = -mg\,(0, 0, 1) - \frac{T}{\ell}(\mathbf r - p) - 2m\,\boldsymbol\Omega \times \dot{\mathbf r},
$$

where the real number $T$, which may depend on time, is the cable tension and the last term is the Coriolis force of the [rotating-frame acceleration decomposition](rotating-acceleration-decomposition.md). The centrifugal term is absorbed into the constant effective gravity $g > 0$, which defines the local vertical. Let $\omega_0 = \sqrt{g/\ell}$.

**Statement.** There is an absolute constant $C > 0$ with the following property. Let $\varepsilon \le 1/2$, and suppose that at all times near a time $t$ the position is twice differentiable, the equation of motion holds, and $|x|, |y| \le \varepsilon\ell$ and $|\dot x|, |\dot y| \le \varepsilon\omega_0\ell$ (so $\varepsilon \ge 0$). Then at time $t$:

1. The vertical displacement and velocity satisfy $|z| \le C\varepsilon^2\ell$ and $|\dot z| \le C\varepsilon^2\omega_0\ell$. Moreover $|\ddot z| \le C'\varepsilon^2\omega_0^2\ell$, where $C' > 0$ depends only on $\Omega$, $m$, $\ell$ and $g$, not on $\lambda$, $\varepsilon$ or the motion.
2. The tension is $T = mg(1 + \alpha + \beta)$ with $|\alpha| \le C\varepsilon^2$ and $|\beta| \le C\varepsilon\,\Omega/\omega_0$.
3. The equations of motion are

    $$
    \ddot x = -\omega_0^2x + 2\Omega\sin\lambda\,\dot y + R_x, \qquad \ddot y = -\omega_0^2y - 2\Omega\sin\lambda\,\dot x + R_y,
    $$

    $$
    \ddot z = -g + \frac{T}{m\ell}(\ell - z) + 2\Omega\cos\lambda\,\dot x,
    $$

    with $R_x = -d\,x - 2\Omega\cos\lambda\,\dot z$, $R_y = -d\,y$ and $d = T/(m\ell) - \omega_0^2$. The remainders satisfy

    $$
    |R_x|, |R_y| \le C\big(\varepsilon^3\omega_0^2\ell + \varepsilon^2\Omega\,\omega_0\ell\big),
    $$

    while $|\omega_0^2x|, |\omega_0^2y| \le C\varepsilon\,\omega_0^2\ell$ and $|2\Omega\sin\lambda\,\dot x|, |2\Omega\sin\lambda\,\dot y| \le C\varepsilon\,\Omega\,\omega_0\ell$.
4. In complex form, $\zeta = x + iy$ satisfies $\ddot\zeta + 2i\Omega\sin\lambda\,\dot\zeta + \omega_0^2\zeta = R_x + iR_y$.

The constant $C$ is the same for all $\Omega$, $m$, $\ell$, $g$, $\lambda$, $\varepsilon$ and all motions. The Coriolis coefficient $2\Omega\sin\lambda$ of the horizontal equations is $0$ at the equator ($\lambda = 0$) and $\pm 2\Omega$ at the poles ($\lambda = \pm\pi/2$).

## Remarks

The horizontal component $\Omega\cos\lambda$ of the angular velocity enters only through the vertical Coriolis force $2m\Omega\cos\lambda\,\dot x$ and the $\dot z$ term $-2\Omega\cos\lambda\,\dot z$ of $R_x$. The vertical force is of first order in the amplitude, but its effect on the horizontal equations, through the tension, is of higher order, like that of the $\dot z$ term. This describes part 3 in words and is not part of the formal statement.

The model has no air drag and no suspension effects. The amplitude-dependent precession of an elliptical spherical-pendulum orbit is not described by the first-order equations; it is contained in the remainders. This is not part of the formal statement.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

The horizontal part of $-2\boldsymbol\Omega \times \dot{\mathbf r}$ is $2\Omega\sin\lambda\,(\dot y, -\dot x) - 2\Omega\cos\lambda\,(\dot z, 0)$ and its vertical part is $2\Omega\cos\lambda\,\dot x$, and the horizontal tension components are exactly $-Tx/\ell$ and $-Ty/\ell$. This gives the three equations and the formulas for $R_x$ and $R_y$. The formula for $z$ and its derivative give the bounds for $z$ and $\dot z$. Differentiating $|\mathbf r - p|^2 = \ell^2$ twice gives $(\mathbf r - p)\cdot\ddot{\mathbf r} = -|\dot{\mathbf r}|^2$, and the equation of motion then yields

$$
T = mg\Big(1 - \frac{z}{\ell}\Big) + \frac{m}{\ell}|\dot{\mathbf r}|^2 - \frac{2m}{\ell}(\mathbf r - p)\cdot(\boldsymbol\Omega \times \dot{\mathbf r}).
$$

The first two terms differ from $mg$ by $O(\varepsilon^2)mg$, and the last one is $O(\varepsilon\,\Omega/\omega_0)mg$. Hence $d = \omega_0^2(\alpha + \beta)$ has the size needed for the remainders. In the vertical equation the Coriolis terms of first order in $\varepsilon$ cancel, which leaves $\ddot z = O\big(\varepsilon^2(\omega_0^2 + \Omega\,\omega_0)\ell\big)$.

The proof uses [Algebraic decomposition of the acceleration in a rotating frame](rotating-acceleration-decomposition.md).

## Sources

- L. Foucault, *Démonstration physique du mouvement de rotation de la Terre au moyen du pendule*, Comptes rendus hebdomadaires des séances de l'Académie des sciences 32, 135–138 (1851).
- R. Fitzpatrick, *Newtonian Dynamics*, lecture notes for PHY 336K, University of Texas at Austin, section ["Foucault Pendulum"](https://farside.ph.utexas.edu/teaching/336k/lectures/node59.html), Eqs. (438)–(445).

## Related topics

- [Precession of the Foucault pendulum's plane of oscillation](foucault-pendulum-precession.md)
