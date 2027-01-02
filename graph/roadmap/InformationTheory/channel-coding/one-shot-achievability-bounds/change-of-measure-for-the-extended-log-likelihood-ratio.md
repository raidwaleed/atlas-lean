# Change of measure for the extended log-likelihood ratio

Let $\mathcal X$ be a measurable space and let $P$ and $Q$ be [probability measures](../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathcal X$. Let $\mu$ be a σ-finite measure on $\mathcal X$, and let $p$ and $q$ be densities of $P$ and $Q$ with respect to $\mu$: measurable functions $\mathcal X \to [0, \infty)$ with $P(E) = \int_E p \, d\mu$ and $Q(E) = \int_E q \, d\mu$ for every measurable set $E \subseteq \mathcal X$, so that $P \ll \mu$ and $Q \ll \mu$. Fix a base $b > 1$, and write $\log$ for the logarithm to base $b$ and $\exp(t) = b^t$, with $\exp(-\infty) = 0$ and $\exp(+\infty) = +\infty$. The extended log-likelihood ratio of $P$ against $Q$, for these choices of $\mu$, $p$ and $q$, is the function $T : \mathcal X \to [-\infty, +\infty]$ given by

$$T(x) = \begin{cases} \log \dfrac{p(x)}{q(x)}, & p(x) > 0 \text{ and } q(x) > 0, \\ +\infty, & p(x) > 0 \text{ and } q(x) = 0, \\ -\infty, & p(x) = 0 \text{ and } q(x) > 0, \\ 0, & p(x) = q(x) = 0. \end{cases}$$

Then for every function $h : \mathcal X \to [0, +\infty]$, measurable or not,

$$\mathbb E_Q\big[h \, 1\{T > -\infty\}\big] = \mathbb E_P\big[h \exp(-T)\big] \qquad \text{and} \qquad \mathbb E_P\big[h \, 1\{T < +\infty\}\big] = \mathbb E_Q\big[h \exp(T)\big],$$

where $\mathbb E_P$ and $\mathbb E_Q$ are the integrals against $P$ and $Q$ of functions with values in $[0, +\infty]$, and products in $[0, +\infty]$ take $0 \cdot (+\infty) = 0$. For a function $f : \mathcal X \to [0, +\infty]$ that need not be measurable, $\mathbb E_P[f]$ is the supremum of $\mathbb E_P[g]$ over the measurable simple functions $g \le f$, and likewise for $Q$ and for $\mu$; for a measurable $f$ this is the usual integral.

## Remarks

An example of such a measure $\mu$ is $\mu = P + Q$. Derived here: $P + Q$ is a finite measure with $P \ll P + Q$ and $Q \ll P + Q$, so the Radon–Nikodym theorem gives densities of $P$ and $Q$ with respect to it, which may be taken with values in $[0, \infty)$.

The source's claims beyond the statement above. When $P \ll Q$, $T(x) = \log \frac{dP}{dQ}(x)$, with $\log 0 = -\infty$, for $P$-almost every and for $Q$-almost every $x$ (Section 14.2, p. 281 of the prepublication copy).

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 14.2, Definition 14.4, p. 280, and Theorem 14.6, part 1, (14.5) and (14.6), with its proof, pp. 281–282; the function $\operatorname{Log}$, (2.10), p. 25; notation, p. 1.
