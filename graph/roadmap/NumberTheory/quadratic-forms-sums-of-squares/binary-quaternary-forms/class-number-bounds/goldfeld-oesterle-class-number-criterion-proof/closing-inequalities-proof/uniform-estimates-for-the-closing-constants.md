# Uniform estimates for the closing constants

Let $M > 0$. For a fundamental discriminant $-d$ with $d > 4$ and $h = h(-d)$, let $U$ be
[Oesterlé's parameter](../split-primes-below-parameter.md) and $V = (d/4)^{1/h}$, and let $P$ be any set of distinct primes with at most
$\log_2 h + 1$ elements.

**Lemma.** As $\lambda \to +\infty$, uniformly in $d$, $h$ and $P$ subject to $d \ge e^{\lambda h}$, the quantities
$h/U$, $(h/\sqrt U)(|\log(dM/U)| + 3)^4$, $h/\sqrt d$, $V^{-1/4} \log V$, $(1 + U^{-1/2})^{2 \log_2 h} - 1$,
$(\log d)^{-1} \log \prod_{p \in P} (1 - p^{-1/4})^{-2}$ and $(\log d)^{-1} \sum_{p \in P} p^{-1/2} \log p/(1 - p^{-1})$ tend to $0$.

## Proof sketch

$d \ge e^{\lambda h}$ gives $\log V \ge \lambda - \log 4/h$ and $\log U \ge (\log d - \log 4)/(2(\sqrt{h/2}+1))$ by the defining parameter bound, so $U$ grows
faster than any power of $h$ and of $\log d$. For the last two, the $i$-th element of $P$ in increasing order is at least
$i + 1$, so the product and the sum are $\exp(O((\log(2h))^{3/4}))$ and $O((\log(2h))^{1/2} \log\log(4h))$, which are $o(\log d)$ as
$\log d \ge \lambda h$.

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84,
  exposé 631, Astérisque 121–122 (1985), 309–323, §3.5 (pp. 318–319),
  [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/): "on vérifie aisément" (p. 319).
