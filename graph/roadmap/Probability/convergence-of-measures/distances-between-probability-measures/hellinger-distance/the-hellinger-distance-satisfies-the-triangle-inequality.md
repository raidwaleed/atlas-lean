# Triangle inequality for the Hellinger distance

Let $\mu_1$, $\mu_2$ and $\mu_3$ be finite measures on a measurable space, and let $d_{\mathrm{Hell}}$ be the [Hellinger distance](hellinger-dist.md). Then

$$
d_{\mathrm{Hell}}(\mu_1, \mu_3) \le d_{\mathrm{Hell}}(\mu_1, \mu_2) + d_{\mathrm{Hell}}(\mu_2, \mu_3).
$$

Moreover, if $d_{\mathrm{Hell}}(\mu_1, \mu_2) = 0$, then $\mu_1 = \mu_2$.

See [The Hellinger distance is nonnegative](hellinger-dist-nonneg.md), [The Hellinger distance from a measure to itself is zero](hellinger-dist-self.md) and [The Hellinger distance is symmetric](hellinger-dist-comm.md).

## Remarks

The Hellinger distance is a metric on probability measures: this combines the two statements above with the facts that it is [nonnegative](hellinger-dist-nonneg.md), [zero from a measure to itself](hellinger-dist-self.md) and [symmetric](hellinger-dist-comm.md). This is not part of the formal statement.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication version of August 16, 2024 (whose equation and theorem numbering matches the printed book), <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>: Section 7.1, after equation (7.5), p. 117. Use one dominating measure and the $L^2$ triangle inequality on square roots of densities. Divide the distance in (7.5) by $\sqrt2$ for the convention here.
- M. Dashti and A. M. Stuart, *The Bayesian Approach to Inverse Problems*, arXiv:1302.6989v4 (2015), in *Handbook of Uncertainty Quantification* (Springer, 2017), Section 7.2.4 and Definition 7.11: the common-measure formulation for probability measures on a separable Banach space.
