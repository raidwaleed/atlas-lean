# Fixed points and stability of health in the antigenicity HIV model

**Setting.** Consider the single-antigenicity, dimensionless HIV model with healthy lymphocytes $T$, infected lymphocytes $U$, infectious virions $V$ and non-infectious virions $W$:

$$\frac{dT}{dt} = \beta(1 - T) - \frac{T}{\tau} J\Big(\frac{V}{T}\Big) + \omega (V + W) T, \qquad \frac{dU}{dt} = \frac{T}{\tau} J\Big(\frac{V}{T}\Big) - \alpha U,$$

$$\frac{dV}{dt} = a\theta U - \zeta V T, \qquad \frac{dW}{dt} = a(1-\theta) U - \zeta W T,$$

with positive parameters, $0 < \theta < 1$, and a concave saturating infection function $J$ with $J(0) = 0$, $J'(0) = 1$, $J(\infty) = 1$. Define

$$\eta = a\omega - \alpha\zeta, \qquad \rho = \frac{\alpha\zeta\tau}{a\theta}, \qquad \overline{V} = \frac{\beta a\theta}{a\omega - \alpha\zeta}.$$

The state $(T, U, V, W) = (1, 0, 0, 0)$ is called **health**; a fixed point with $V > 0$ is called **seropositivity**.

**Proposition (fixed points).**

- If $\eta > 0$: the fixed points are health and one seropositivity state when $\rho < 1$, and health only when $\rho \ge 1$.
- If $\eta = 0$: every fixed point has $T = 1$; besides health there is exactly one seropositivity fixed point when $\rho < 1$, its $V$ the positive root of $J(V) = \rho V$, and none when $\rho > 1$. This corrects Proposition 14 of the source, which prints that for $\eta = 0$ health is the only fixed point (its proof reads "If $\eta=0$, then $\bar V=\infty$. There is no solution"); for example $a = \omega = \alpha = \zeta = \beta = 1$, $\theta = 1/2$, $\tau = 1/4$, $J = \tanh$ give $\eta = 0$, $\rho = 1/2$ and the seropositivity fixed point $T = 1$, $V^\ast \approx 1.91501$.
- If $\eta < 0$: health is always a fixed point, and the seropositivity fixed points are the states with $T = 1/(1 + V/|\overline{V}|)$ and $V > 0$ a root of $J\big(V(1 + V/|\overline{V}|)\big) = \rho V$. There is at least one when $\rho < 1$ and none when $\rho > \big(1 + \sqrt{1 + 4/|\overline{V}|}\big)/2$; in between, their number depends on $J$ and $\overline{V}$, not on $\rho$ alone. For example, take $a = \omega = \zeta = 1$, $\alpha = \beta = 2$ and $\theta = 1/2$, so that $\eta = -1$, $\overline{V} = -1$ and $\rho = 4\tau$. With $J(x) = x/(1 + |x|)$ there is exactly one seropositivity fixed point when $\rho < 1$ and none when $\rho \ge 1$. With the concave piecewise-linear $J$ equal to $x$ on $[0, 1/10]$, to $x/20 + 19/200$ on $[1/10, 181/10]$ and to $1$ beyond (and to $x/(1 + |x|)$ for $x < 0$), $\rho = 1/5$ gives three, at $V = (3 \pm \sqrt{7/5})/2$ and $V = 5$. So for $\eta < 0$ there is neither always exactly one seropositivity fixed point when $\rho < 1$ nor a threshold $L > 1$ with two of them for all $1 < \rho < L$.

**Theorem (stability of health).** If $\rho > 1$, health is locally asymptotically stable. If $\rho < 1$, the linearization at health has exactly one positive eigenvalue, and its eigenvector is admissible (pointing into the non-negative orthant), so health is unstable along a biologically meaningful direction.

Thus $1/\rho = a\theta/(\alpha\zeta\tau)$ plays the role of a basic reproduction number: it is the number of infectious virions produced per virion over one infection cycle at the healthy lymphocyte level.

## Depends on

- [Biological consistency and global existence of the antigenicity HIV model](biological-consistency-and-global-existence-of-the-antigenicity-hiv-model.md)

## Expansion

At a fixed point, $(1-\theta)V = \theta W$ and $U = \zeta V T/(a\theta)$, so the $U$-equation gives $J(V/T) = \rho V$ and the $T$-equation becomes $\beta(1 - T) + \eta VT/(a\theta) = 0$. For $\eta = 0$ this forces $T = 1$, and, for $\rho \ne 1$, $J(V) = \rho V$ has a positive root iff $\rho < 1$ (concavity with $J'(0) = 1$ and boundedness of $J$), unique because a concave $J$ with $J(0) = 0$ that agreed with $\rho V$ on an interval would be linear on $[0, V]$, giving $J'(0) = \rho$. For $\eta \ne 0$, eliminating gives $T = 1/(1 - V/\overline{V})$ and the scalar equation

$$J\Big(V\,\frac{\overline{V} - V}{\overline{V}}\Big) = \rho V.$$

For $\eta > 0$ the left side is a concave hump symmetric about $\overline{V}/2$ with slope $1$ at $V = 0$, so a positive root exists exactly when the line $\rho V$ starts below it, i.e. $\rho < 1$. For $\eta < 0$ the equation reads $G(V) = \rho$ with $G(V) = J\big(V(1 + V/|\overline{V}|)\big)/V$. $G$ is continuous on $(0,\infty)$ and tends to $1$ as $V \to 0^+$ because $J'(0) = 1$. Since $J(x) \le x$ and $J(x) \le 1$ for $x \ge 0$, also $G(V) \le \min\big(1 + V/|\overline{V}|, 1/V\big)$. Hence a root exists for $\rho < 1$, and none exists for $\rho$ above the largest value of that minimum, $\big(1 + \sqrt{1 + 4/|\overline{V}|}\big)/2$. Between these values $G$ need not be monotone or unimodal, so the number of roots depends on $J$, as the two examples show. At health the characteristic polynomial factors as

$$P(\lambda) = (\zeta + \lambda)(\beta + \lambda)\Big(\frac{a\theta}{\tau}(\rho - 1) + (\alpha + \zeta)\lambda + \lambda^2\Big),$$

whose quadratic factor has positive discriminant $(\alpha - \zeta)^2 + 4a\theta/\tau$; its constant term changes sign at $\rho = 1$.

## Sources

- F. Dubois, H. V. J. Le Meur and C. Reiss, "Mathematical modeling of antigenicity for HIV dynamics", MathS In Action 3 (2010), no. 1, 1–35; arXiv:0810.2988: Proposition 14 (fixed points, Section 4-3) and Theorem 15 (stability of the health state, Section 4-4-1). <https://doi.org/10.48550/arXiv.0810.2988>. Published version: MathematicS In Action 3(1) (2010), 1–35, <https://doi.org/10.5802/msia.3>; locators above refer to the arXiv version.
