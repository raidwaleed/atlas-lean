# Each element is least in a uniform random order with probability one over the set size

Let $\alpha$ be a finite set, $\beta$ a finite linearly ordered set with $|\beta| = |\alpha|$, and $S \subseteq \alpha$ a finite subset. For a bijection $\sigma : \alpha \to \beta$ drawn uniformly from all bijections and every $u \in S$,

$$
\Pr\big[\sigma(u) < \sigma(w) \text{ for all } w \in S \setminus \{u\}\big] = \frac{1}{|S|}.
$$

## Proof sketch

For each $v\in S$, precomposing with the transposition of $u$ and $v$ is a bijection between the orders placing $u$ least on $S$ and those placing $v$ least. Since every order has a unique minimum on $S$, these $|S|$ equinumerous classes partition all bijections.

## Sources

- R. Motwani and P. Raghavan, "Randomized Algorithms", Cambridge University Press, 1995.
