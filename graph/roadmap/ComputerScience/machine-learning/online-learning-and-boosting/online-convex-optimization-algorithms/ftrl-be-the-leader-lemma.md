# Be-the-leader: FTRL regret is at most regularizer range plus stability

Let $K$ be a subset of a set $E$, and let $\psi$ and $\ell_0, \ell_1, \ldots$ be real-valued functions on $E$. Let $x_0, x_1, \ldots$ be a run of [follow the regularized leader](follow-the-regularized-leader.md) (FTRL) on $K$ with regularizer $\psi$ and losses $(\ell_t)$: for every $t$, the point $x_t$ lies in $K$ and minimizes $\psi + \sum_{s \lt t}\ell_s$ over $K$. Then for every $u \in K$ and every integer $T \ge 0$,

$$
\sum_{t \lt T}(\ell_t(x_t) - \ell_t(u)) \le \psi(u) - \psi(x_0) + \sum_{t \lt T}\big(\ell_t(x_t) - \ell_t(x_{t+1})\big).
$$

## Proof sketch

Show by induction on $T$ that, for every $u \in K$,

$$
\sum_{t \lt T}\ell_t(x_{t+1}) \le \sum_{t \lt T}\ell_t(u) + \psi(u) - \psi(x_0).
$$

In words: the hypothetical sequence $x_1, x_2, \ldots$, which plays the leader including the current loss, has total loss at most that of $u$ plus $\psi(u) - \psi(x_0)$.

For $T = 0$ this holds since $x_0$ minimizes $\psi$ over $K$. For the step from $T$ to $T+1$, apply the bound for $T$ to the point $x_{T+1}$ and add $\ell_T(x_{T+1})$ to both sides. The right side is then the value of $\psi + \sum_{s \le T}\ell_s$ at $x_{T+1}$, minus $\psi(x_0)$. Since $x_{T+1}$ minimizes this function over $K$, its value there is at most its value at $u$. The stated inequality follows by adding $\sum_{t \lt T}\big(\ell_t(x_t) - \ell_t(x_{t+1})\big)$ to both sides.

## Sources

- Elad Hazan, "Introduction to Online Convex Optimization", MIT Press, 2022.
- Francesco Orabona, "A Modern Introduction to Online Learning", lecture notes, 2019.
