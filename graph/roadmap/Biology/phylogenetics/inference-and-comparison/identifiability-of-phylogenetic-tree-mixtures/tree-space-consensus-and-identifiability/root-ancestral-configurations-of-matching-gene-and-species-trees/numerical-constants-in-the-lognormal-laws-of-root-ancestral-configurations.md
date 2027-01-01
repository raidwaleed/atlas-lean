# Numerical constants in the lognormal laws of root ancestral configurations

Let $R_n$ be the number of root configurations of a matching gene tree and species tree with $n$ leaves, whose common topology is drawn from the uniform or the Yule–Harding model. For the constants of the [lognormal law](lognormal-law-of-the-number-of-root-ancestral-configurations.md), $\mathbb E[\log R_n]\sim\mu n$ and $\mathbb V[\log R_n]\sim\sigma^2n$, the values are

- $(\mu,\sigma^2)\approx(0.272,\,0.034)$ in the uniform model,
- $(\mu,\sigma^2)\approx(0.351,\,0.008)$ in the Yule–Harding model.

In the Yule–Harding model, $\mathbb V[R_n]\sim k_v^n$ with $k_v\approx2.0449954971$.

## Depends on

- [Lognormal law of the number of root ancestral configurations](lognormal-law-of-the-number-of-root-ancestral-configurations.md)

## Proof depends on

- [Lognormal law of the number of root ancestral configurations](lognormal-law-of-the-number-of-root-ancestral-configurations.md)

## Remarks

In the uniform model $e^\mu\approx1.313$ is smaller than the exponential growth rate $4/3$ of $\mathbb E[R_n]$, in agreement with Jensen's inequality $\mathbb E[\log R_n]\le\log\mathbb E[R_n]$ for $n\ge2$. Yule–Harding trees are more balanced than the trees of the uniform model, giving the faster typical growth $e^{0.351n}$ and the smaller fluctuations: the Yule–Harding model has the larger $\mu$ and the smaller $\sigma^2$.

## Sources

- Filippo Disanto, Michael Fuchs, Ariel R. Paningbatan and Noah A. Rosenberg, "The distributions under two species-tree models of the number of root ancestral configurations for matching gene trees and species trees", arXiv:2006.09106 (2020), Propositions 1-7, <https://doi.org/10.48550/arXiv.2006.09106> (not read; unverified).
