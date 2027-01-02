# Torricelli's theorem for the speed at a jet surface

An inviscid liquid of constant density $\rho>0$ issues through a small orifice under uniform gravity of magnitude $g>0$. Maintain a fixed reservoir level so that the flow is steady. The reservoir's free surface has much greater area than the outlet, so neglect its speed. Let $x_3$ be the upward coordinate, with the reservoir's free surface at $x_3=0$, and take the gravitational potential $g x_3$, which is zero at this level. Let $u:\mathbb R^3\to\mathbb R^3$ be the velocity field and $p:\mathbb R^3\to\mathbb R$ the pressure.

Let $\gamma:(a,b)\to\mathbb R^3$, with $-\infty\le a<b\le\infty$, be a streamline, that is, $\gamma'(t)=u(\gamma(t))$ for $a<t<b$. Assume that $u$ and $p$ are differentiable at each point $\gamma(t)$ and that the steady Euler equation holds there:

$$
(u\cdot\nabla)u=-\frac1\rho\nabla p-g\,e_3,
$$

where $e_3$ is the upward unit vector. Take surface data as limits from within the liquid, along the streamline, with the same atmospheric pressure $P$ on the liquid side of both the reservoir surface and the jet surface, and with the speed of the reservoir surface neglected:

- as $t\to a$, towards the reservoir surface, $p(\gamma(t))\to P$, $|u(\gamma(t))|\to0$ and $\gamma_3(t)\to0$;
- as $t\to b$, towards a point of the jet surface at depth $h>0$, $p(\gamma(t))\to P$, $|u(\gamma(t))|\to q$ and $\gamma_3(t)\to-h$.

Then, in this approximation, the speed $q$ at this point is

$$
q=\sqrt{2gh}.
$$

## Remarks

The source's claims beyond the statement above. Consider a point on the jet surface at depth $h>0$ measured downwards from the maintained level. Assume classical Euler flow along the issuing surface streamline through this point, with upstream Bernoulli head $P/\rho$ from the reservoir surface. Take surface data as limits from within the liquid. In this approximation the speed $q$ at the point is

$$
q=\sqrt{2gh}.
$$

This is the case of a streamline that runs along the free surface: with $u$ and $p$ taken from within the liquid, the Bernoulli head is constant along it too.

Lamb explains why multiplying this speed by the opening area need not give the volume discharge: at the orifice, the flow crosses obliquely near the rim, and at a common elevation the interior pressure is higher and the speed lower than at the jet surface (Art. 24, p. 24, first paragraph). See [mass discharge at the vena contracta](vena-contracta-mass-discharge.md).

The declaration also takes real numbers $g$ and $h$ of any sign, asks only for the product of the Euler equation with $u$ at the points of the streamline, and takes the two limits along any two proper filters on $\mathbb R$ that have $(a,b)$ as a member.

## Related results

- [The Bernoulli head is constant along a streamline](bernoulli-along-streamline.md)
- [Uniform gravitational potential](../../viscous-flow/laminar-flow-ports/grav-potential.md) (upward coordinate $x_3=-h$)

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Art. 21, (4), and Art. 22, (5), p. 21; Art. 24, (1)–(2), p. 23 and discussion on p. 24.
