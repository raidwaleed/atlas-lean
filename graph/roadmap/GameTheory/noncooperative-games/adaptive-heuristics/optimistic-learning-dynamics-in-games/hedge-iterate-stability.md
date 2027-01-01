# Stability of Optimistic Hedge iterates

Let $\eta \ge 0$, let $\ell^0, \ell^1, \ell^2, \dots \in [0, 1]^n$ be loss vectors, and let $x^1 \in \mathbb{R}^n$ have positive coordinates with sum $1$. Let $x^2, x^3, \dots$ be given by the update of [Optimistic Hedge](optimistic-hedge-in-games.md) with step size $\eta$: for every $t \ge 1$ and every action $a \in \{1, \dots, n\}$,

$$
x^{t+1}(a) = \frac{x^t(a) \exp\bigl(-\eta\,(2\ell^t(a) - \ell^{t-1}(a))\bigr)}{\sum_{b=1}^n x^t(b) \exp\bigl(-\eta\,(2\ell^t(b) - \ell^{t-1}(b))\bigr)}.
$$

**Theorem.** For every $t \ge 1$ and every action $a$, $x^t(a) > 0$ and

$$
\exp(-3\eta) \le \frac{x^{t+1}(a)}{x^t(a)} \le \exp(3\eta).
$$

Consecutive iterates also have coordinatewise ratios bounded by $\exp(6\eta)$ in both directions: for every $t \ge 1$,

$$
\max\left\{ \left\lVert \frac{x^{t}}{x^{t+1}} \right\rVert_\infty,\ \left\lVert \frac{x^{t+1}}{x^{t}} \right\rVert_\infty \right\} \le \exp(6\eta).
$$

## Proof sketch

By induction on $t$, the coordinates of $x^t$ are positive and have sum $1$. Each exponent $-\eta(2\ell^t(a) - \ell^{t-1}(a))$ lies in $[-2\eta, \eta]$, so the unnormalized factor of every action lies in $[e^{-2\eta}, e^{\eta}]$, and so does the normalizer, which is the $x^t$-average of these factors. Hence every ratio $x^{t+1}(a)/x^t(a)$ lies in $[e^{-3\eta}, e^{3\eta}] \subseteq [e^{-6\eta}, e^{6\eta}]$.

## Sources

- C. Daskalakis, M. Fishelson, N. Golowich, "Near-Optimal No-Regret Learning in General Games", NeurIPS 2021, arXiv:2108.06924, update (1) and the proof of Lemma 4.2.

The source states the bound $\exp(6\eta)$ for Optimistic Hedge in a game. The bound $\exp(3\eta)$, and the extension to any loss vectors in $[0, 1]^n$, any first strategy with positive coordinates and $\eta = 0$, are derived here.
