# Zinkevich's regret bound for projected online gradient descent

Let $K$ be a subset of a real inner product space $E$, and let $D,G\in\mathbb R$.
Suppose $\|x-y\|\le D$ for all $x,y\in K$.
Let $Q:E\to K$ be a [Pythagorean projection](online-convex-optimization-and-projected-ogd.md), meaning that

$$
\|Q(y)-z\|\le \|y-z\|\qquad(y\in E,\ z\in K).
$$

For each round $t=0,1,\ldots$, let the loss $f_t:E\to\mathbb R$ and the map $g_t:E\to E$ satisfy, for all $x,y\in K$,

$$
f_t(x)+\langle g_t(x),y-x\rangle\le f_t(y),\qquad \|g_t(x)\|\le G.
$$

Fix a starting point $x_0\in K$, a comparator $u\in K$ and an integer $T\ge 1$.
For each step schedule below, define the iterates and the regret by

$$
x_{t+1}=Q\bigl(x_t-\eta_t g_t(x_t)\bigr),\qquad
R_T(u)=\sum_{t=0}^{T-1}\bigl(f_t(x_t)-f_t(u)\bigr).
$$

1. With $\eta_t=1/\sqrt{t+1}$, the regret satisfies $R_T(u)\le D^2\sqrt{T}/2+(\sqrt{T}-1/2)G^2$.
2. If $D>0$ and $G>0$, the constant step $\eta_t=D/(G\sqrt{T})$ gives $R_T(u)\le GD\sqrt{T}$.

## Proof sketch

The iterates stay in $K$ because $Q$ takes values there.
The subgradient inequality bounds $f_t(x_t)-f_t(u)$ by $\langle g_t(x_t),x_t-u\rangle$.
Apply the projection inequality with $z=u$, expand the square and use $\|g_t(x_t)\|\le G$ to get

$$
2\eta_t\langle g_t(x_t),x_t-u\rangle
\le \|x_t-u\|^2-\|x_{t+1}-u\|^2+\eta_t^2 G^2.
$$

Divide by $2\eta_t$ and sum over $0\le t < T$.
For either schedule the weights $1/(2\eta_t)$ are positive and nondecreasing, so the distance terms telescope to at most $D^2/(2\eta_{T-1})$.
For the first schedule, use $\sum_{t=0}^{T-1}1/\sqrt{t+1}\le 2\sqrt{T}-1$.
For the second, $D^2/(2\eta_{T-1})=T\eta_0 G^2/2=GD\sqrt{T}/2$.

## Sources

- Martin Zinkevich, "Online Convex Programming and Generalized Infinitesimal Gradient Ascent", Proceedings of the Twentieth International Conference on Machine Learning (ICML), 2003.
- Elad Hazan, "Introduction to Online Convex Optimization", MIT Press, 2022.
