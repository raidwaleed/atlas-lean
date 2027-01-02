# Sub-root property of the empirical localized Rademacher complexity

Let $n \ge 1$, let $\mathcal{X}$ be a set, and let $\mathcal{F}$ be a nonempty class of functions $\mathcal{X} \to \mathbb{R}$ that is star-shaped around $0$: $\alpha f \in \mathcal{F}$ for all $f \in \mathcal{F}$ and $\alpha \in [0, 1]$. Fix a sample $x_1, \dots, x_n \in \mathcal{X}$. For $r \ge 0$, the empirical localized Rademacher complexity on this sample is

$$
\hat{\mathcal{R}}_n(\mathcal{F}; r) = \frac{1}{n}\, \frac{1}{2^n} \sum_{\sigma \in \{-1, 1\}^n} \sup \Bigl\{ \sum_{i=1}^n \sigma_i f(x_i) : f \in \mathcal{F},\ \frac{1}{n} \sum_{i=1}^n f(x_i)^2 \le r \Bigr\}.
$$

The suprema are finite, since $|f(x_i)| \le \sqrt{n r}$ for each such $f$ and each $i$, and nonnegative, since $0 \in \mathcal{F}$. The function $\hat{\psi}(r) = \hat{\mathcal{R}}_n(\mathcal{F}; r)$ is a sub-root function on $[0, \infty)$: it is nondecreasing, and for all $0 < r_1 \le r_2$,

$$
\frac{\hat{\psi}(r_2)}{\sqrt{r_2}} \le \frac{\hat{\psi}(r_1)}{\sqrt{r_1}}.
$$

See [Star-hull of a function class and sub-root functions](star-hull-and-sub-root-function.md) for star-shaped classes and sub-root functions. See [Localized Rademacher and Gaussian complexities](localized-rademacher-and-gaussian-complexity.md) for the localized complexities. See [Sub-root property of the population localized Rademacher complexity](star-hull-localized-rademacher-is-sub-root.md) for the localization by the second moment of $f$ under a probability measure, with the expectation over a random sample.

## Sources

- P. L. Bartlett, O. Bousquet, and S. Mendelson, *Local Rademacher complexities*, The Annals of Statistics 33(4) (2005), 1497–1537, Lemma 3.4. <https://doi.org/10.1214/009053605000000282>
