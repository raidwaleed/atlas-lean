# Mean deviation from the median, sample variance and sample standard deviation as dissimilarities

Let $x = (x_1, \dots, x_k)$ be a non-empty finite sequence of real numbers, let $\bar x$ be its mean, and let $\operatorname{Median}(x)$ be its median: the middle entry of the sequence sorted in increasing order if $k$ is odd, and the average of the two middle entries if $k$ is even. The mean deviation from the median, the sample variance and the sample standard deviation of $x$ are

$$
\mathrm{MDM}(x) = \frac1k\sum_{i=1}^k |x_i - \operatorname{Median}(x)|,\qquad
\mathrm{var}(x) = \frac{1}{k-1}\sum_{i=1}^k (x_i - \bar x)^2 \ \text{for } k \ge 2,\qquad
\mathrm{sd}(x) = \sqrt{\mathrm{var}(x)},
$$

with the convention $\mathrm{var}(x) = \mathrm{sd}(x) = 0$ for a single entry ($k = 1$), where the sample formula has the denominator $0$.

**Theorem.** $\mathrm{MDM}$, $\mathrm{var}$ and $\mathrm{sd}$ are [dissimilarities](dissimilarity-of-a-finite-sequence.md).

## Sources

- A. Mir, L. Rotger and F. Rosselló, "Sound Colless-like balance indices for multifurcating trees", *PLoS ONE* 13(9) (2018) e0203401, Methods, Definition 4, Propositions 6–8, Definition 9, Lemma 10 and Propositions 16–17. <https://doi.org/10.1371/journal.pone.0203401> (PMC6155497)

The value $0$ for a single entry is a convention taken here, and the proof that the three are dissimilarities is derived here.
