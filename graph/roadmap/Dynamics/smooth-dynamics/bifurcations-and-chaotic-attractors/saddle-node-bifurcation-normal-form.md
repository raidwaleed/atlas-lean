# Saddle-node bifurcation normal form

Let $U \subseteq \mathbb{R}^2$ be an open neighborhood of $(0, 0)$ and let $f : \mathbb{R}^2 \to \mathbb{R}$ be twice continuously differentiable on $U$, with $f(0, 0) = 0$, $f_x(0, 0) = 0$, $f_\mu(0, 0) \ne 0$, and $f_{xx}(0, 0) \ne 0$. Nothing is assumed about $f$ outside $U$. Near $(0, 0)$, the equilibria of $\dot{x} = f(x, \mu)$ form a smooth fold producing two opposite-stability equilibria on one side of $\mu = 0$ and none on the other.

## Conventions

A solution of $\dot{x} = f(x, \mu)$ is a function $p$ on $[0, \infty)$ with $p'(t) = f(p(t), \mu)$ for every $t \ge 0$. A solution on $[0, T]$ satisfies the equation for $0 \le t \le T$. At the ends of these intervals the derivative is one-sided.

An equilibrium $a$ is [Lyapunov stable](../stability-of-equilibria/is-lyapunov-stable.md) if for every $\eta > 0$ there is $\rho > 0$ such that every solution with $|p(0) - a| < \rho$ satisfies $|p(t) - a| < \eta$ for all $t \ge 0$. It is locally asymptotically stable if it is Lyapunov stable and, for some $r > 0$, every solution with $|p(0) - a| < r$ tends to $a$ as $t \to \infty$.

## Statement

Under the hypotheses above, there exist $\delta > 0$, $\varepsilon > 0$, and a function $\varphi$ such that the box $(-\delta, \delta) \times (-\varepsilon, \varepsilon)$ lies in $U$, $\varphi$ is twice continuously differentiable on $(-\delta, \delta)$ with values in $(-\varepsilon, \varepsilon)$,

$$
\varphi(0) = 0, \qquad \varphi'(0) = 0, \qquad \varphi''(0) = -\frac{f_{xx}(0, 0)}{f_\mu(0, 0)} \ne 0,
$$

and for all $(x, \mu) \in (-\delta, \delta) \times (-\varepsilon, \varepsilon)$, we have $f(x, \mu) = 0$ if and only if $\mu = \varphi(x)$. Any function $\psi : \mathbb{R} \to \mathbb{R}$ with this last property, for the same $\delta$ and $\varepsilon$, agrees with $\varphi$ on $(-\delta, \delta)$, whether or not it is smooth. Define the fold orientation sign

$$
\sigma = -\operatorname{sgn}\!\left(\frac{f_{xx}(0, 0)}{f_\mu(0, 0)}\right) \in \{-1, +1\}.
$$

1. For $\mu \in (-\varepsilon, \varepsilon)$ with $\sigma \mu < 0$, the equation $f(x, \mu) = 0$ has no solution in $(-\delta, \delta)$.
2. For $\mu = 0$, the unique equilibrium in $(-\delta, \delta)$ is $x = 0$, which is semistable: attracting on one side and repelling on the other. That is, for some $r > 0$ one of these two holds.

    - Every solution with $p(0) \in [0, r)$ tends to $0$ as $t \to \infty$, and for every $x_0 \in (-r, 0)$ there are $T > 0$ and a solution on $[0, T]$ with $p(0) = x_0$ and $p(T) = -r$.
    - Every solution with $p(0) \in (-r, 0]$ tends to $0$ as $t \to \infty$, and for every $x_0 \in (0, r)$ there are $T > 0$ and a solution on $[0, T]$ with $p(0) = x_0$ and $p(T) = r$.

3. There is $\varepsilon_1 \in (0, \varepsilon]$ such that, for $\mu \in (-\varepsilon_1, \varepsilon_1)$ with $\sigma \mu > 0$, there are exactly two equilibria $x_-(\mu) < 0 < x_+(\mu)$ in $(-\delta, \delta)$. Both are hyperbolic, that is $f_x \ne 0$ there. One has $f_x < 0$ and is locally asymptotically stable; the other has $f_x > 0$ and is not Lyapunov stable.

The sign of $f_x$ along the curve is

$$
\operatorname{sgn}\bigl(f_x(x, \varphi(x))\bigr) = \operatorname{sgn}\bigl(x\, f_{xx}(0, 0)\bigr) \qquad (0 < |x| < \delta).
$$

## Proof sketch

Since $f(0, 0) = 0$ and $f_\mu(0, 0) \ne 0$, the implicit function theorem solves $f(x, \mu) = 0$ uniquely as $\mu = \varphi(x)$ on a small rectangle $(-\delta, \delta) \times (-\varepsilon, \varepsilon)$. Differentiating $f(x, \varphi(x)) = 0$ twice gives $\varphi'(0) = 0$ and $\varphi''(0) = -f_{xx}(0, 0) / f_\mu(0, 0) \ne 0$, so $\varphi$ has a strict local extremum at $x = 0$ and is strictly monotone on each side nearby. Expanding $f_x(x, \varphi(x)) = f_{xx}(0, 0) x + o(x)$ determines the sign of the linearization on each branch, and the scalar sign criteria yield stability and instability. For instability, solutions starting between the branches arbitrarily close to the repeller stay between the branches and approach the attractor. At $\mu=0$, the leading term $\tfrac12 f_{xx}(0,0)x^2$ gives the same direction of motion on both sides.

## Sources

- J. Guckenheimer and P. Holmes, [*Nonlinear Oscillations, Dynamical Systems, and Bifurcations of Vector Fields*](https://doi.org/10.1007/978-1-4612-1140-2), Springer, 1983, Section 3.4, Theorem 3.4.1 (Sotomayor's saddle-node criterion, pp. 148–150).
- Yu. A. Kuznetsov, [*Elements of Applied Bifurcation Theory*](https://doi.org/10.1007/978-1-4757-3978-7), 3rd ed., Springer, 2004, Chapter 3 (topological normal form of the fold bifurcation).
