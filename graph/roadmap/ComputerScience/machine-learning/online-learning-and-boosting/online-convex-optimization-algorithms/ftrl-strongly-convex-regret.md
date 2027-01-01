# Regret bound for FTRL with a strongly convex regularizer

Let $K$ be a convex subset of a real normed space, let $\mu > 0$, and let $\psi$ be $\mu$-strongly convex on $K$ with respect to the norm of the space: for all $y, z \in K$ and $a, b \ge 0$ with $a + b = 1$,

$$
\psi(ay + bz) \le a\,\psi(y) + b\,\psi(z) - \frac{\mu}{2}\,ab\,\|y - z\|^2.
$$

Let the losses $\ell_0, \ell_1, \ldots$ be convex on $K$, and let $x_0, x_1, \ldots$ be a run of [follow the regularized leader](follow-the-regularized-leader.md) (FTRL) on $K$ with regularizer $\psi$ and losses $(\ell_t)$. Suppose that real numbers $L_0, L_1, \ldots$ satisfy $\ell_t(x_t) - \ell_t(y) \le L_t\|x_t - y\|$ for every $t$ and every $y \in K$ (for example $\ell_t$ is $L_t$-Lipschitz on $K$). Then for every $u \in K$ and every integer $T \ge 0$,

$$
\sum_{t \lt T}(\ell_t(x_t) - \ell_t(u)) \le \psi(u) - \psi(x_0) + \sum_{t \lt T}\frac{L_t^2}{2\mu}.
$$

For the regularizer $R/\eta$ with a tuned $\eta > 0$ see [Tuned regret bound for FTRL with a strongly convex regularizer](tuned-regret-bound-for-ftrl.md).

## Remarks

The norm is arbitrary, so the bound covers $\ell_1$, $\ell_2$ or any other geometry, with $L_t$ playing the role of a dual-norm gradient bound.

The plain stability term $\ell_t(x_t) - \ell_t(x_{t+1})$ of the [be-the-leader bound](ftrl-be-the-leader-lemma.md) can equal $L_t^2/\mu$, for example at $t = 0$ for $\psi(x) = \mu x^2/2$ and $\ell_0(x) = -L x$ on $K = \mathbb{R}$, with $L_0 = L > 0$: then $x_0 = 0$ and $x_1 = L/\mu$.

These remarks are not part of the formal statement.

## Proof sketch

Write $F_t = \psi + \sum_{s \lt t}\ell_s$, so $x_t$ minimizes the $\mu$-strongly convex $F_t$ over $K$. Telescoping over the rounds gives the identity

$$
\sum_{t \lt T}(\ell_t(x_t) - \ell_t(u)) = \psi(u) - \psi(x_0) + \sum_{t \lt T}\big(F_{t+1}(x_t) - F_{t+1}(x_{t+1})\big) + F_T(x_T) - F_T(u),
$$

and $F_T(x_T) - F_T(u) \le 0$. Strong convexity of $F_t$ at its minimizer gives $F_t(x_t) - F_t(x_{t+1}) \le -\frac{\mu}{2}\|x_t - x_{t+1}\|^2$, so

$$
F_{t+1}(x_t) - F_{t+1}(x_{t+1}) \le L_t\|x_t - x_{t+1}\| - \frac{\mu}{2}\|x_t - x_{t+1}\|^2 \le \frac{L_t^2}{2\mu}.
$$

## Background

- [Be-the-leader: FTRL regret is at most regularizer range plus stability](ftrl-be-the-leader-lemma.md)

## Sources

- Francesco Orabona, "A Modern Introduction to Online Learning", lecture notes, 2019.
- Elad Hazan, "Introduction to Online Convex Optimization", MIT Press, 2022.
