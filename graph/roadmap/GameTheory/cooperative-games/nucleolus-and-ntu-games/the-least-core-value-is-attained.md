# The least-core value is attained

The largest excess of a proper nonempty coalition attains its minimum over the efficient payoff vectors, so the least core is nonempty.

**Theorem.** Let $v$ be a [transferable-utility game](../shapley-value/coop-game.md) on a finite set $N$ of at least two players, so that $v(\emptyset) = 0$. For an efficient payoff vector $x \in \mathbb{R}^N$, one with $\sum_{i \in N} x_i = v(N)$, let $\mu_v(x)$ be the [largest excess](largest-excess.md) $v(S) - \sum_{i \in S} x_i$ of a proper nonempty coalition $S$. Then:

1. some efficient $x^*$ has $\mu_v(x^*) \le \mu_v(y)$ for every efficient $y$, so $\mu_v$ has a minimum over the efficient payoff vectors, the least-core value $\varepsilon_0(v)$;
2. hence the [least core](least-core.md), the set of such $x^*$, is nonempty.

## Proof sketch

Argument given here; not taken from the source. Choose an efficient $x^0$ (for example, divide the grand worth equally) and put $c=\mu_v(x^0)$. On the efficient sublevel set $\mu_v(x)\le c$, the singleton constraints imply $x_i\ge v(\{i\})-c$ for each $i$. Efficiency and the lower bounds for the other players then bound $x_i$ from above as well. Each singleton is proper because $|N|\ge2$. This nonempty sublevel set is closed and bounded in finite-dimensional real space, hence compact by Heine–Borel. A finite nonempty maximum of affine functions is continuous, so it attains its minimum there. Every efficient point outside that sublevel has a larger value. With one player there is no proper nonempty coalition and no such maximum.

## Sources

- [Benedek, Fliege and Nguyen, *Finding and verifying the nucleolus of cooperative games*](https://doi.org/10.1007/s10107-020-01527-9), §§1 and 2.1, pp. 136, 138: efficiency, excess, the minimax value and existence.
- [Li and Conitzer, *Cooperative Game Solution Concepts That Maximize Stability under Noise*](https://doi.org/10.1609/aaai.v29i1.9300), Definition 1, pp. 979–980: the uniform additive relaxation, including nonpositive slack.
