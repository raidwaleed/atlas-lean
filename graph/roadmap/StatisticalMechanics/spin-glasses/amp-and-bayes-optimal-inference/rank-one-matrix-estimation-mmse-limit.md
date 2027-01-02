# Bayes-optimal matrix MMSE for rank-one estimation

At every differentiability point of the limiting mutual-information curve, the Bayes-optimal matrix mean-square error converges to $\rho^2-q_*(\lambda)^2$, where $q_*(\lambda)$ is the unique minimizer of the replica-symmetric potential.

Use the rank-one Gaussian observation model and finite-second-moment prior $P_X$ from the mutual-information formula. Define the off-diagonal matrix error

$$
\operatorname{MMSE}_n(\lambda)
:=\frac{2}{n(n-1)}\sum_{1\le i<j\le n}
\mathbb E\!\left[
\left(X_i^*X_j^*-\mathbb E[X_i^*X_j^*\mid Y]\right)^2
\right].
$$

Let $D\subset(0,\infty)$ be the set where

$$
\lambda\longmapsto \min_{q\in[0,\rho]}i_{\mathrm{RS}}(q;\lambda)
$$

is differentiable. Its complement is at most countable. For $\lambda\in D$, the minimizer $q_*(\lambda)$ is unique.

**Theorem (Lelarge–Miolane, Theorem 1 and Corollary 45).** For every $\lambda\in D$,

$$
\lim_{n\to\infty}\operatorname{MMSE}_n(\lambda)
=\rho^2-q_*(\lambda)^2.
$$

## Depends on

- [Replica-symmetric mutual-information limit for rank-one matrix estimation](rank-one-matrix-estimation-mutual-information-limit.md): the limiting potential and its minimizer
- [Guo–Shamai–Verdú I-MMSE identity for Gaussian channels](i-mmse-relation-for-gaussian-channels.md): derivative of scalar mutual information
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): posterior matrix error as a replica overlap

## Proof depends on

- [Replica-symmetric mutual-information limit for rank-one matrix estimation](rank-one-matrix-estimation-mutual-information-limit.md): pointwise convergence of the finite-size free energies
- [Guo–Shamai–Verdú I-MMSE identity for Gaussian channels](i-mmse-relation-for-gaussian-channels.md): identifies the derivative with matrix MMSE and differentiates the scalar potential
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): converts posterior second moments to signal–replica overlaps

## Expansion

The statement gives a unique minimizer at every $\lambda\in D$. An earlier account states this as an equivalence, but no source is cited for the converse here. Establish it: every $\lambda>0$ at which $q\mapsto i_{\mathrm{RS}}(q;\lambda)$ has a unique global minimizer $q_*(\lambda)\in[0,\rho]$ belongs to $D$. Establish also that this minimizer solves the scalar self-consistency equation $q=\rho-\operatorname{MMSE}_{P_X}(\lambda q)=\mathbb E\bigl[\mathbb E[X\mid\sqrt{\lambda q}\,X+\widetilde Z]^2\bigr]$, where $\operatorname{MMSE}_{P_X}(\gamma)$ is the least mean-square error of estimating $X\sim P_X$ from $\sqrt\gamma\,X+\widetilde Z$, with $\widetilde Z\sim\mathcal N(0,1)$ independent of $X$.

## Sources

- M. Lelarge and L. Miolane, "Fundamental limits of symmetric low-rank matrix estimation", *Probability Theory and Related Fields* 173 (2019), 859–929, Theorem 1, Corollary 45, Lemma 18, and §6.2.2; numbering and passages checked in [arXiv:1611.03888v3](https://arxiv.org/abs/1611.03888v3), [doi:10.1007/s00440-018-0845-x](https://doi.org/10.1007/s00440-018-0845-x).
