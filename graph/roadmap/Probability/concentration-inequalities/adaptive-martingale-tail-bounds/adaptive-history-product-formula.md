# Product formula for the law of an adaptive history

Let $(K_t)_{0 \le t < n}$ be a [step kernel](finite-horizon-adaptive-discrete-process.md) on a set $\alpha$: for every $t < n$ and every history $h \in \alpha^t$, $K_t(h)$ is a discrete probability distribution on $\alpha$. For $0 \le k \le n$ let $P_k$ be the [law of the history](../adaptive-event-count/history-law.md) of length $k$ that it generates. Then for every $(x_0, \dots, x_{k-1}) \in \alpha^k$

$$
P_k(x_0, \dots, x_{k-1}) = \prod_{t=0}^{k-1} K_t(x_0, \dots, x_{t-1})(x_t).
$$

For $k = 0$ the product is empty, and the empty history has probability $1$.

## Sources

Derived here.
