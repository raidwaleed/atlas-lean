# Monotone coupling from the past

Let $S$ be a finite partially ordered set with a least element $\hat0$ and a greatest element $\hat1$, $\hat0 \ne \hat1$, and let $\ell \ge 1$ be the largest integer for which there are $x_0 < x_1 < \cdots < x_\ell$ in $S$. Take a finite set of seeds with weights $p(a) \ge 0$ of sum $1$, maps $f_a : S \to S$, the transition matrix $P$ and the composites $F_w$ as in [Propp-Wilson coupling from the past](coupling-from-the-past-exact-sampling.md). Suppose that every $f_a$ preserves the order, that is, $x \le y$ implies $f_a(x) \le f_a(y)$, and that $P$ is irreducible and aperiodic.

A composite $F_w$ also preserves the order, so all its values lie between $F_w(\hat0)$ and $F_w(\hat1)$. Hence $F_w$ is constant if and only if $F_w(\hat0) = F_w(\hat1)$, and it is enough to follow two states.

Let $A_1, A_2, \dots$ be independent seeds with law $p$, and let $T^\ast$ be the least $n$ for which $F_{(A_1, \dots, A_n)}$ is constant. Let $t_{\mathrm{mix}}$ be the total-variation mixing time of $P$ at $\varepsilon = \tfrac14$ with respect to its stationary distribution.

**Theorem.** There is a constant $C$, the same for all such $S$, seeds, weights and maps, with

$$
\mathbb{E}[T^\ast] \le C \, t_{\mathrm{mix}} \max\{1, \log \ell\}.
$$

## Remarks

*General seeds.* Let $U$ be a random variable and $\phi$ an update function such that $\phi(x, U)$ is an $S$-valued random variable for every $x \in S$ and $\phi(\cdot, u)$ is monotone for each $u$. The maps $\phi(\cdot, u)$ lie in the finite set of the order-preserving maps from $S$ to $S$. With this set as the set of seeds and the law of $\phi(\cdot, U)$ as weights, the test on two states holds for independent copies of $U$, and if the chain is irreducible and aperiodic, the theorem does too.

*One state.* If $S$ has only one element, then $\hat0 = \hat1$, every composite is constant and $T^\ast = 0$.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

For $x \in S$ let $h(x)$ be the largest $k$ for which there are $x_0 < \cdots < x_k = x$ in $S$. Then $h$ is strictly increasing with values in $\{0, \dots, \ell\}$. For the random word $w = (A_1, \dots, A_n)$ this gives

$$
\Pr[T^\ast > n] = \Pr[F_w(\hat0) \ne F_w(\hat1)] \le \mathbb{E}[h(F_w(\hat1)) - h(F_w(\hat0))] \le \ell\, \bar d(n),
$$

where $\bar d(n)$ is the largest total-variation distance between two rows of $P^n$. As $\bar d(k\, t_{\mathrm{mix}}) \le 2^{-k}$, some $n$ of order $t_{\mathrm{mix}} \max\{1, \log \ell\}$ has $\Pr[T^\ast > n] \le \tfrac12$. The bound on the mean of the coalescence time then gives $\mathbb{E}[T^\ast] \le 2n$.

## Depends on

- [Propp-Wilson coupling from the past](coupling-from-the-past-exact-sampling.md)
- [Distance to stationarity and total-variation mixing time](../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/mixing-time-bounds/coupling-and-total-variation-mixing/distance-to-stationarity-and-mixing-time.md)

## Proof depends on

- [Coalescence time of coupling from the past](coalescence-time-of-coupling-from-the-past.md)
- [Basic inequalities for total-variation mixing](../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/mixing-time-bounds/coupling-and-total-variation-mixing/total-variation-mixing-inequalities.md)

## Sources

- J. G. Propp and D. B. Wilson, *Exact sampling with coupled Markov chains and applications to statistical mechanics*, Random Structures and Algorithms 9(1–2) (1996), 223–252, <https://doi.org/10.1002/(SICI)1098-2418(199608/09)9:1/2%3C223::AID-RSA14%3E3.0.CO;2-O>.
