# Coalescence time of coupling from the past

Take the nonempty finite set $S$, the finite set of seeds with weights $p(a) \ge 0$ of sum $1$, the maps $f_a : S \to S$, and the weight $p(w)$ and the composite $F_w$ of a word $w$ of seeds as in [Propp-Wilson coupling from the past](coupling-from-the-past-exact-sampling.md). For $n \ge 0$ let

$$
r_n = \sum_{w :\, |w| = n,\ F_w \text{ not constant}} p(w).
$$

Suppose that $r_m < 1$ for some $m \ge 1$. Then, with $r_m^0 = 1$,

$$
r_{km} \le r_m^{\,k} \quad\text{for every integer } k \ge 0,
$$

the series $\sum_{n \ge 0} r_n$ converges, and

$$
\sum_{n \ge 0} r_n \le \frac{m}{1 - r_m}.
$$

## Remarks

Let $A_1, A_2, \dots$ be independent seeds with law $p$, and let $T^\ast$ be the least $n \ge 0$ for which $F_{(A_1, \dots, A_n)}$ is constant. Then $r_n$ is the probability that $T^\ast > n$, and $\sum_{n \ge 0} r_n$ is the mean of $T^\ast$. The bound is on the number of seeds, not on the work of testing whether a composite is constant. This is not part of the formal statement.

## Related topics

- [Stationary vectors under coalescence from the past](stationary-vectors-under-coalescence-from-the-past.md)
- [Monotone coupling from the past](monotone-coupling-from-the-past.md)
