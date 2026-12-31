# Martingales of a finite-horizon adaptive discrete process

Let $(K_t)_{0 \le t < n}$ be a [step kernel](finite-horizon-adaptive-discrete-process.md) on a set $\alpha$. For $0 \le k \le n$ let $P_k$ be the law of the history of length $k$ that it generates. Let $(X_k)_{0 \le k \le n}$ be a history-indexed process, that is, a family of functions $X_k : \alpha^k \to \mathbb{R}$. It is called a *martingale* along $(K_t)$ when it is both a [supermartingale](finite-horizon-adaptive-discrete-process.md) and a [submartingale](adaptive-discrete-submartingale.md) along $(K_t)$. So for every $k < n$ and every history $h \in \alpha^k$ with $P_k(h) > 0$ the series below converges absolutely and

$$
\sum_{x \in \alpha} K_k(h)(x)\, X_{k+1}(h, x) = X_k(h).
$$

Here $(h, x)$ denotes the history $h$ extended by $x$.

## Sources

- K. Azuma, "Weighted Sums of Certain Dependent Random Variables", Tohoku Mathematical Journal 19(3), 1967.
- D. A. Freedman, "On Tail Probabilities for Martingales", The Annals of Probability 3(1), 1975.

## Related topics

- [Finite-horizon adaptive discrete process and its supermartingales](finite-horizon-adaptive-discrete-process.md)
- [Submartingales of a finite-horizon adaptive discrete process](adaptive-discrete-submartingale.md)
