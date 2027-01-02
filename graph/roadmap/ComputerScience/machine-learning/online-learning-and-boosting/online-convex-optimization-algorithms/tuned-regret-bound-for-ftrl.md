# Tuned regret bound for FTRL with a strongly convex regularizer

Let $K$ be a convex subset of a real normed space, let $\sigma, D, L > 0$, and let $T \ge 1$ be an integer. Let $R : K \to \mathbb{R}$ be $\sigma$-strongly convex on $K$ with respect to the norm of the space, that is, for all $y, z \in K$ and $a, b \ge 0$ with $a + b = 1$,

$$
R(ay + bz) \le a\,R(y) + b\,R(z) - \frac{\sigma}{2}\,ab\,\|y - z\|^2,
$$

and suppose that $R(y) - R(z) \le D^2$ for all $y, z \in K$. Let the losses $\ell_0, \ell_1, \ldots$ be convex on $K$, and let $x_0, x_1, \ldots$ be a run of [follow the regularized leader](follow-the-regularized-leader.md) (FTRL) on $K$ with losses $(\ell_t)$ and regularizer

$$
\psi = \frac{R}{\eta}, \qquad \eta = \frac{D}{L}\sqrt{\frac{2\sigma}{T}}.
$$

Suppose that $\ell_t(x_t) - \ell_t(y) \le L\|x_t - y\|$ for every $t$ and every $y \in K$ (for example every $\ell_t$ is $L$-Lipschitz on $K$). Then for every $u \in K$,

$$
\sum_{t \lt T}(\ell_t(x_t) - \ell_t(u)) \le \frac{D^2}{\eta} + \frac{\eta L^2T}{2\sigma} = DL\sqrt{\frac{2T}{\sigma}}.
$$

The statement is derived here.

## Proof sketch

The regularizer $\psi$ is $\mu$-strongly convex on $K$ with $\mu = \sigma/\eta$. The bound of the page [Regret bound for FTRL with a strongly convex regularizer](ftrl-strongly-convex-regret.md), with $L_t = L$, is $\psi(u) - \psi(x_0) + TL^2/(2\mu)$. Here $\psi(u) - \psi(x_0) = (R(u) - R(x_0))/\eta \le D^2/\eta$ and $TL^2/(2\mu) = \eta L^2T/(2\sigma)$. This $\eta$ balances the two terms: each of $D^2/\eta$ and $\eta L^2T/(2\sigma)$ equals $DL\sqrt{T/(2\sigma)}$.

## Expansion

- Compare the statement with the tuned bounds in the sources below, and give their places.

## Depends on

- [Follow the regularized leader](follow-the-regularized-leader.md)

## Proof depends on

- [Regret bound for FTRL with a strongly convex regularizer](ftrl-strongly-convex-regret.md): the bound before $\eta$ is chosen.

## Sources

- Francesco Orabona, "A Modern Introduction to Online Learning", lecture notes, 2019 (not read; unverified).
- Elad Hazan, "Introduction to Online Convex Optimization", MIT Press, 2022 (not read; unverified).
