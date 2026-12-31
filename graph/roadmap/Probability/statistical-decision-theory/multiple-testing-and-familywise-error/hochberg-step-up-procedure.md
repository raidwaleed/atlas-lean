# Hochberg's step-up procedure controls the familywise error rate

Hochberg's step-up procedure rejects all hypotheses up to the largest $k$ with $p_{(k)} \le \alpha/(n-k+1)$, controls the familywise error rate for independent p-values, and is uniformly more powerful than Holm's procedure.

**Theorem (Hochberg).** Let $p_1, \dots, p_n$ be p-values for hypotheses $H_1, \dots, H_n$, with the true null p-values mutually independent and uniformly distributed on $[0,1]$ (or, more generally, satisfying the Simes inequality on every subset of true nulls). Order them as $p_{(1)} \le \dots \le p_{(n)}$ with corresponding hypotheses $H_{(1)}, \dots, H_{(n)}$, fix $0 < \alpha < 1$, and let

$$
\hat k = \max\Bigl\{ k \in \{1, \dots, n\} : p_{(k)} \le \frac{\alpha}{n - k + 1} \Bigr\}
$$

(with $\hat k = 0$ if the set is empty). The procedure rejecting $H_{(1)}, \dots, H_{(\hat k)}$ satisfies

$$
\mathbb{P}(\text{at least one true } H_i \text{ is rejected}) \le \alpha
$$

for every configuration of true and false hypotheses. Every hypothesis rejected by Holm's step-down procedure at level $\alpha$ is rejected by Hochberg's procedure.

## Depends on

- [Holm's procedure controls the FWER](../../hypothesis-testing/multiple-testing/holm-bonferroni-method/measure-holm-familywise-error-le.md)
- [The closed testing principle](../../hypothesis-testing/multiple-testing/closed-testing-principle/measure-closed-familywise-error-le.md)
- [Simes' inequality](simes-inequality.md)

## Proof depends on

- [Holm's procedure controls the FWER](../../hypothesis-testing/multiple-testing/holm-bonferroni-method/measure-holm-familywise-error-le.md)
- [The closed testing principle](../../hypothesis-testing/multiple-testing/closed-testing-principle/measure-closed-familywise-error-le.md)
- [Simes' inequality](simes-inequality.md)

## Sources

- Y. Hochberg, "A sharper Bonferroni procedure for multiple tests of significance", *Biometrika*, 1988, Section 2, <https://doi.org/10.1093/biomet/75.4.800>.
