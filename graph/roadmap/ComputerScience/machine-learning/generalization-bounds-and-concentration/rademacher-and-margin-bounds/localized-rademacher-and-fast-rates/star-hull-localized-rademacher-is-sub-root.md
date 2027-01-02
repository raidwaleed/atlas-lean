# Sub-root property of the population localized Rademacher complexity

Let $n \ge 1$, let $(\mathcal{X}, P)$ be a probability space, and let $\mathcal{F}$ be a nonempty class of square-integrable measurable functions $\mathcal{X} \to \mathbb{R}$ that is star-shaped around $0$: $\alpha f \in \mathcal{F}$ for all $f \in \mathcal{F}$ and $\alpha \in [0, 1]$. For $r \ge 0$ and a sample $S = (x_1, \dots, x_n) \in \mathcal{X}^n$, let

$$
V_r(S) = \bigl\{ (f(x_1), \dots, f(x_n)) : f \in \mathcal{F},\ \mathbb{E}_P[f^2] \le r \bigr\} \subseteq \mathbb{R}^n,
$$

and let $R(V_r(S))$ be the [empirical Rademacher complexity](../../rademacher-complexity/rademacher-complexity.md) of this set. Assume that for every $r \ge 0$ the set $V_r(S)$ is bounded for $P^n$-almost every $S$, and that $S \mapsto R(V_r(S))$ is $P^n$-almost everywhere equal to a measurable function and is integrable with respect to $P^n$.

The population localized Rademacher complexity is then

$$
\mathcal{R}_n(\mathcal{F}; r) = \int R(V_r(S)) \, dP^n(S).
$$

It is nonnegative, since $0 \in \mathcal{F}$. The function $\psi(r) = \mathcal{R}_n(\mathcal{F}; r)$ is a sub-root function on $[0, \infty)$: it is nondecreasing, and for all $0 < r_1 \le r_2$,

$$
\frac{\psi(r_2)}{\sqrt{r_2}} \le \frac{\psi(r_1)}{\sqrt{r_1}}.
$$

See [Star-hull of a function class and sub-root functions](star-hull-and-sub-root-function.md) for star-shaped classes and sub-root functions. See [Localized Rademacher and Gaussian complexities](localized-rademacher-and-gaussian-complexity.md) for the localized complexities. See [Sub-root property of the empirical localized Rademacher complexity](empirical-localized-rademacher-is-sub-root.md) for the localization by $\frac{1}{n} \sum_{i=1}^n f(x_i)^2 \le r$ on a fixed sample.

## Sources

- P. L. Bartlett, O. Bousquet, and S. Mendelson, *Local Rademacher complexities*, The Annals of Statistics 33(4) (2005), 1497–1537, Lemma 3.4. <https://doi.org/10.1214/009053605000000282>
