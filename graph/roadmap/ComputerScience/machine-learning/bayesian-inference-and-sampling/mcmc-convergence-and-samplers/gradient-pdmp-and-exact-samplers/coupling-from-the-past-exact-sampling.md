# Propp-Wilson coupling from the past

Let $S$ be a nonempty finite set and $D$ a finite set of seeds. Every seed $a \in D$ has a weight $p(a) \ge 0$, with $\sum_{a \in D} p(a) = 1$, and a map $f_a : S \to S$. Drawing a seed $a$ with probability $p(a)$ and moving from $x$ to $f_a(x)$ gives a Markov chain on $S$ with the transition matrix

$$
P(x, y) = \sum_{a \in D :\, f_a(x) = y} p(a).
$$

For a word $w = (a_1, \dots, a_n)$ of seeds, $n \ge 0$, put

$$
p(w) = p(a_1) \cdots p(a_n), \qquad F_w = f_{a_1} \circ f_{a_2} \circ \cdots \circ f_{a_n},
$$

where the empty word has weight $1$ and the identity as its map. The seed $a_1$ is the newest one and its map acts last; a longer word adds older seeds on the right. A word of length $n \ge 1$ *coalesces first at its full length* if $F_w$ is constant and the map of its first $n - 1$ seeds is not. The empty word does so if $S$ has only one element. For $y \in S$ let

$$
\mu(y) = \sum_{n \ge 0} \ \sum_{w \in W_n(y)} p(w),
$$

where $W_n(y)$ is the set of the words of length $n$ that coalesce first at their full length and whose map has the constant value $y$.

**Theorem.** Suppose that for some $m \ge 1$ the words $w$ of length $m$ with constant $F_w$ have positive total weight. Then the series $\mu(y)$ converges for every $y \in S$, $\mu$ is a probability distribution on $S$, it is stationary, $\mu P = \mu$, and

$$
\lim_{n \to \infty} P^n(x, y) = \mu(y) \qquad \text{for all } x, y \in S.
$$

See [Stationary vectors under coalescence from the past](stationary-vectors-under-coalescence-from-the-past.md) for the uniqueness of the stationary distribution, [Coalescence time of coupling from the past](coalescence-time-of-coupling-from-the-past.md) for the number of seeds that are needed, and [Monotone coupling from the past](monotone-coupling-from-the-past.md) for maps that preserve an order.

## Remarks

*The algorithm.* Let $A_1, A_2, \dots$ be independent seeds with law $p$, and let $T^\ast$ be the least $n \ge 0$ for which $F_{(A_1, \dots, A_n)}$ is constant. Under the hypothesis of the theorem $T^\ast$ is finite almost surely, and $\mu$ is the law of the constant value of $F_{(A_1, \dots, A_{T^\ast})}$. So this value is an exact sample from the stationary distribution $\mu$. This is not part of the formal statement.

*Doubling.* If $F_w$ is constant, then the map of every word that extends $w$ by older seeds is constant with the same value. So a search along the lengths $1, 2, 4, \dots$ that keeps the seeds already drawn returns the same value as the search along all lengths. This is not part of the formal statement.

*General seeds.* Let $U$ be a random variable and $\phi$ an update function such that $\phi(x, U)$ is an $S$-valued random variable for every $x \in S$. The map $x \mapsto \phi(x, U)$ takes values in the finite set of the maps from $S$ to $S$. With this set as $D$ and the law of the random map as $p$, independent copies of $U$ are covered by the theorem. If almost surely some composite $F_{(A_1, \dots, A_n)}$ of these random maps is constant, then the hypothesis holds for some $m$. This is not part of the formal statement.

*Running forward.* A run that adds each new map on the left, $f_{a_n} \circ \cdots \circ f_{a_1}$, and stops when the composite is first constant can give a biased sample. On $S = \{0, 1\}$ take the map that sends both states to $0$ and the map that exchanges the two states, each with weight $\tfrac12$. The composite becomes constant when the map to $0$ is drawn for the first time, so the forward run always returns $0$, but the stationary distribution gives $1$ the mass $\tfrac13$. The forward run can also be exact: with the two constant maps, each with weight $\tfrac12$, it stops after one step with a fair bit, and this is the stationary law. Going back in time with the same randomness is what makes the output exact in every case, under the hypothesis of the theorem. This is not part of the formal statement.

## Proof sketch

(outline; not compared with the source's proof)

Write $F_{-T}^0$ for the composite $F_{(A_1, \dots, A_T)}$ of the first $T$ independent seeds, and $\pi$ for the stationary distribution $\mu$. Once $F_{-T}^0$ is constant it stays constant for larger $T$, and $F_{-T}^0(x)$ converges in distribution to $\pi$ for each $x$, so the coalesced value has law $\pi$.

## Sources

- J. G. Propp and D. B. Wilson, *Exact sampling with coupled Markov chains and applications to statistical mechanics*, Random Structures and Algorithms 9(1–2) (1996), 223–252, <https://doi.org/10.1002/(SICI)1098-2418(199608/09)9:1/2%3C223::AID-RSA14%3E3.0.CO;2-O>.
