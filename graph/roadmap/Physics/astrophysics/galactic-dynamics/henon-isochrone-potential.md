# Hénon's isochrone potential: density and period of the radial motion

Let $G, M, b > 0$. For $x \in \mathbb R^3$ put $s(x) = \sqrt{|x|^2 + b^2}$ and

$$
\Phi(x) = -\frac{GM}{b + s(x)}, \qquad \rho(x) = \frac{M\,b\,\bigl(b + 2 s(x)\bigr)}{4\pi\, s(x)^3\,\bigl(b + s(x)\bigr)^2} .
$$

Then:

1. $\Delta\Phi = 4\pi G\rho$ on $\mathbb R^3$, $\Phi(x) \to 0$ as $|x| \to \infty$, and $\int_{\mathbb R^3} \rho(x)\,dx = M$;
2. let $q : \mathbb R \to \mathbb R^3$ be a twice differentiable solution of $\ddot q = -\nabla\Phi(q)$, let $E = \tfrac12 |\dot q|^2 + \Phi(q)$ be its energy, which does not depend on time, and suppose that $E < 0$ and that $|q(t)|$ is not constant in $t$. Then the function $t \mapsto |q(t)|$ is periodic, and its least positive period is

$$
T = \frac{2\pi\,GM}{(-2E)^{3/2}} .
$$

## Remarks

The formula for $T$ contains neither $b$ nor the angular momentum $q \times \dot q$. This is not part of the statement.

## Expansion

*Item 1.* Put $r = |x|$ and $s = \sqrt{r^2 + b^2}$. For $r > 0$,

$$
r^2\,\frac{d\Phi}{dr} = \frac{GM r^3}{s\,(b + s)^2}, \qquad \frac{1}{r^2}\frac{d}{dr}\Bigl(r^2\,\frac{d\Phi}{dr}\Bigr) = GM\,\frac{3 s^2 (b + s) - r^2 (b + 3s)}{s^3 (b + s)^3} = GM\,\frac{b\,(b + 2s)}{s^3 (b + s)^2} = 4\pi G\rho,
$$

where $r^2 = (s - b)(s + b)$ was used. The functions $\Delta\Phi$ and $\rho$ are continuous on $\mathbb R^3$, so the equation holds at $x = 0$ as well. The mass in the ball of radius $r$ is $M r^3 / (s (b + s)^2)$, which tends to $M$ as $r \to \infty$.

*Item 2.* Write $r$ for $|q(t)|$ and $s$ for $s(q(t)) = \sqrt{r^2 + b^2}$, so that $s \dot s = q \cdot \dot q$. The equation of motion and the formula for the energy give

$$
\frac{d}{dt}(s \dot s) = |\dot q|^2 - r\,\frac{d\Phi}{dr} = 2E + \frac{2GM}{b + s} - \frac{GM\,(s - b)}{s\,(b + s)} = 2E + \frac{GM}{s} .
$$

Put $k = \sqrt{-2E}$ and introduce a new variable $\theta$ by $d\theta/dt = k/s$. In this variable the equation becomes

$$
\frac{d^2 s}{d\theta^2} + s = \frac{GM}{k^2},
$$

so $s = m - h\cos\theta$ with $m = GM/k^2$ and a constant $h \ge 0$, if the zero of $\theta$ is chosen suitably. Hence $s$ is bounded, so $d\theta/dt = k/s$ is bounded below by a positive number, and $\theta$ increases through all real numbers as $t$ does. As $|q(t)|$ is not constant, $h > 0$, and $s$ as a function of $\theta$ has the least period $2\pi$. When $\theta$ increases by $2\pi$, the time increases by

$$
\frac1k \int_0^{2\pi} (m - h\cos\theta)\,d\theta = \frac{2\pi m}{k} = \frac{2\pi\,GM}{k^3} = T .
$$

So $s$ is periodic in $t$ with period $T$. It takes its least value $m - h$ exactly at the times when $\theta$ is a multiple of $2\pi$, and these are the times $t_0 + nT$ with an integer $n$ and a fixed $t_0$, so $T$ is its least period. The function $|q| = \sqrt{s^2 - b^2}$ has the same periods as $s$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Binney and Tremaine's book for the isochrone potential, its density and the radial period of its orbits, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Binney and S. Tremaine, Galactic Dynamics, 2nd edition, Princeton University Press, 2008. ISBN 978-0-691-13027-9 (not read; unverified).
