# Optimal InfoNCE critics and the large-batch limit

For the [InfoNCE objective](infonce-objective.md), consider the supremum over measurable real
critics with integrable log ratios. Write $P$ for the joint law, $Q=P_X\otimes P_Y$ for the product
of its marginals, and $r=dP/dQ$, assuming $P\ll Q$. The first three statements fix the batch
size $K\ge 1$, the last one lets it grow. Mutual information is in nats.

- **One pair.** For $K=1$ the objective is $0$ for every critic, so every critic attains the
  supremum.
- **Positive ratio.** Let $K\ge 2$ and $0<r<\infty$ almost everywhere under $Q$, as happens when
  $P$ and $Q$ are mutually absolutely continuous. For every measurable real function $c$ of $x$,
  the critic $\log r(x,y)+c(x)$ attains the supremum, whatever real values it takes on the
  exceptional null set. The term $c(x)$ is arbitrary because $x$ is held fixed across the
  candidates. With densities this critic is $\log\frac{p(y\mid x)}{p(y)}+c(x)$.
- **Ratio with zeros.** Let $K\ge 2$ and $Q\{r=0\}>0$, as happens when $X=Y$ is a fair bit. No
  real critic attains the supremum. The critics $\log\max(r,\varepsilon)$ approach it as
  $\varepsilon\downarrow 0$, and $\log r$ attains it if the score $\log 0=-\infty$ is allowed.
- **Large batches.** Let $0<r<\infty$ almost everywhere under $Q$ and $\log r$ be integrable
  under $P$. As $K\to\infty$ the objective at the critic $\log r(x,y)+c(x)$ converges to the
  mutual information $D_{\mathrm{KL}}(P\,\|\,Q)$.

## Bounds

- [InfoNCE lower bound on mutual information](infonce-information-bound.md)
- [Logarithmic ceiling for InfoNCE](infonce-log-ceiling.md)

## Expansion

A good expansion gives each of the four statements above a page of its own, with its proof.

For the optimal critics, take a uniformly random index $J\in\{1,\dots,K\}$ and data in which $Y_J$
is paired with $X$, while the other $Y_j$ are independent draws from $P_Y$. Given the data, the
posterior probability of $J=j$ is proportional to $r(X,Y_j)$. With $q_f$ for the softmax of the
critic's scores,

$$
I_{\mathrm{NCE},K}(P,f)=\log K+\mathbb E\log q_f(J)\le\log K-H(J\mid X,Y_1,\dots,Y_K)
=I(J;X,Y_1,\dots,Y_K)\le D_{\mathrm{KL}}(P\,\|\,Q),
$$

with equality in the first step exactly when $q_f$ is almost surely the posterior, as for
$f=\log r+c(x)$. For this critic the denominator in the objective is $e^{c(X)}m$ with
$m=K^{-1}\sum_j r(X,Y_j)$, and the factor $e^{c(X)}$ cancels against the one in the numerator. For
the large-batch limit, given $X$, the mean $m$ tends to $1$ by the law of large numbers. That alone
does not allow passing to the limit in the expectation: uniform integrability is needed as well.

## Depends on

- [InfoNCE objective](infonce-objective.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Mutual information of a joint probability measure](../../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

None.

## Sources

- B. Poole, S. Ozair, A. van den Oord, A. A. Alemi and G. Tucker, [*On Variational Bounds of Mutual Information*](https://proceedings.mlr.press/v97/poole19a/poole19a.pdf), ICML 2019, PMLR 97, §2.3, p. 5174, equation (10), for the objective and its conventions only. The critic discussed just below (10) includes an additive term $c(y)$, and §2.5, p. 5175, equation (12), holds $y$ fixed rather than $x$. These passages provide context, not a proof of the four statements above, which are derived here.
