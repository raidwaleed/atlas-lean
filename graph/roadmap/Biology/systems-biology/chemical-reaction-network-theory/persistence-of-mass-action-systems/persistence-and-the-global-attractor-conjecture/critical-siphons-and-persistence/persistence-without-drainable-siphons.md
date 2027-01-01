# Persistence of reaction networks without drainable siphons

Let $G$ be a reaction network with a finite set $S$ of species and finitely many reactions $y_r \to y'_r$, whose complexes $y_r, y'_r$ are vectors in $\mathbb{R}^S$ with nonnegative coordinates. A set $T \subseteq S$ is a *siphon* when every reaction whose product complex has a nonzero coefficient at some species of $T$ has a reactant complex with a nonzero coefficient at some species of $T$. It is *drainable* when some finite sequence of steps $y_r + w \to y'_r + w$, with a reaction $r$ and a vector $w \ge 0$ that may change from step to step, leads from a vector $y$ to a vector $y'$ with $(y' - y)_i < 0$ for all $i \in T$.

Suppose that no nonempty siphon of $G$ is drainable. Then $G$ is *persistent*, in the following sense. Let $k_r > 0$ be any rate constants, and let $x : [0, \infty) \to \mathbb{R}^S$ be any curve with nonnegative coordinates that starts at a point $x(0)$ with all coordinates positive and satisfies

$$
\dot x(t) = \sum_r k_r\, x(t)^{y_r} (y'_r - y_r) \qquad \text{for all } t \ge 0,
$$

with a one-sided derivative at $t = 0$, where $x^y = \prod_{s \in S} x_s^{y_s}$ with real exponents and $0^0 = 1$. Then every limit of $x(t_n)$ along a sequence $t_n \to \infty$ has all coordinates positive.

See [Minimal critical siphons are drainable or self-replicable in networks with nonnegative complexes](minimal-critical-siphons-are-drainable-or-self-replicable.md) for the relation between drainable and critical sets.

## Remarks

A drainable set is critical, so in particular a network with nonnegative complexes, finitely many species and finitely many reactions that has no nonempty critical siphon is persistent. This is not part of the formal statement.

## Proof sketch

Suppose that $x(t_n) \to z$ with $t_n \to \infty$, and that the set $T$ of the species with $z_s = 0$ is nonempty. On short time intervals around $t_n$ the curve is bounded with bounded derivative, so a subsequence of the shifted curves $t \mapsto x(t_n + t)$ converges to a solution on some interval $[-\delta, \delta]$ that is at $z$ at time $0$ and has nonnegative coordinates. A coordinate $i \in T$ of this solution is minimal at time $0$, so its derivative there vanishes. The terms of this derivative are nonnegative, since a reaction that consumes $i$ has rate zero at $z$. So every reaction that produces a species of $T$ has rate zero at $z$ and hence consumes a species of $T$: the set $T$ is a siphon. For $n$ large, $x(t_n) - x(0)$ is negative on $T$, and it equals $\sum_r a_r (y'_r - y_r)$ with $a_r = \int_0^{t_n} k_r\, x(t)^{y_r}\,dt \ge 0$. Such a combination that is negative on $T$ can be replaced by one with integer coefficients, which a pathway realises, so $T$ is drainable, against the hypothesis.

## Sources

- Abhishek Deshpande and Manoj Gopalkrishnan, "Autocatalysis in Reaction Networks", Bulletin of Mathematical Biology 76 (2014), 2570–2595, <https://doi.org/10.1007/s11538-014-0024-x>; numbering as in arXiv:1309.3957: Definitions 3.1 and 6.1, Theorem 6.2 and Remark 6.3.

## Related topics

- [Persistence of weakly reversible networks without critical siphons](../catalysis-and-critical-siphons-in-reaction-networks/persistence-without-critical-siphons.md)
