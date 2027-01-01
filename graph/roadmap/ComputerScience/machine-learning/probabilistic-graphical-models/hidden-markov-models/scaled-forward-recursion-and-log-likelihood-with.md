# Scaled forward recursion: exact log-likelihood and filtering identities

Consider a normalized hidden Markov model with finite state and observation
sets. For observations $x_0,x_1,\ldots$, write $c_u$ for the sum of the
weights before normalization at step $u$ of the scaled forward recursion,
starting at $u=0$. The conditional filter at time $u$ means the law of
the hidden state given the observed prefix $x_0,\ldots,x_u$, with
conditioning by the ratio of joint to marginal probability.

For prefixes with positive normalizers, the identities in exact real
arithmetic are listed separately:

- [The likelihood is the product of the forward normalizers](scaled-forward-likelihood.md)
- [Log-likelihood from the scaled forward recursion](scaled-forward-log-likelihood.md)
- [Scaled forward variables give the filtering distribution](scaled-forward-filter.md)

If the first zero normalizer occurs at $u$, that prefix and every longer
prefix have likelihood zero; the conditional filter is not defined there.

## Proof sketch

The relation between unscaled and scaled forward weights follows by induction through the linear
forward recursion. Summing over states gives the prefix likelihood $L_t$, and division by its positive
value is Bayes' formula for the filtering distribution.
These are exact-real identities. Scaling prevents multiplication of all
past likelihood factors into each state weight, but is **not** a universal
floating-point underflow guarantee: even a single prediction-emission
product can underflow. For example two positive representable factors
$2^{-600}$ have real product $2^{-1200}$, below positive binary64 range.
Log-domain evaluation or stronger numerical assumptions are separate concerns.

## Remarks

**Any set of observations.** Only the set of states has to be finite.
Take a finite-state hidden Markov model with probability initial law
$\pi$, stochastic transition matrix $a$, and emission probabilities $b$.
For observations $x_0,x_1,\ldots$, let $\alpha_t$ be the
[unnormalized forward variables](likelihood-eq-sum-forward.md).
Set $\bar\alpha_0(s)=\pi(s)b(s,x_0)$,
$c_0=\sum_s\bar\alpha_0(s)$ and $\hat\alpha_0=\bar\alpha_0/c_0$.
For $t\ge1$, set
$\bar\alpha_t(s)=b(s,x_t)\sum_{s'}\hat\alpha_{t-1}(s')a(s',s)$,
$c_t=\sum_s\bar\alpha_t(s)$ and $\hat\alpha_t=\bar\alpha_t/c_t$.
Write $L_t$ for the likelihood of $x_0,\ldots,x_t$.
Whenever $c_0,\ldots,c_t>0$,

$$
\alpha_t=\left(\prod_{u=0}^tc_u\right)\hat\alpha_t,
\qquad L_t=\prod_{u=0}^tc_u,
\qquad\log L_t=\sum_{u=0}^t\log c_u.
$$

Moreover $\hat\alpha_t$ is a probability vector and is the conditional
law of the hidden state at time $t$ given the observed prefix.

The identities are derived here.
The multiplicative relation follows by induction through the linear
forward recursion. Summing it gives $L_t$, and division by its positive
value is Bayes' formula for the filtering distribution.

These are exact-real identities. Scaling prevents multiplication of all
past likelihood factors into each state weight, but is **not** a universal
floating-point underflow guarantee: even a single prediction-emission
product can underflow. For example two positive representable factors
close to $10^{-200}$ have a real product close to $10^{-400}$, below positive binary64 range.
Log-domain evaluation or stronger numerical assumptions are separate concerns.

## Depends on

- [Hidden Markov model](hmm.md)
- [Normalized hidden Markov model](../../hidden-markov-and-kalman-laws/observation-likelihood-normalization-for-hidden/normalized.md)
- [Joint distribution of a normalized hidden Markov model](../../hidden-markov-and-kalman-laws/joint-law-of-a-normalized-hidden-markov-model/joint-pmf.md)
- [Scaled forward variables of a hidden Markov model](scaled-forward-variables.md)
- [Likelihood of the observations](likelihood.md)

## Proof depends on

- [Forward variables of a hidden Markov model](forward.md)
- [Recovering the forward variables from their scaled values](scaled-forward-product.md)
- [The likelihood is the product of the forward normalizers](scaled-forward-likelihood.md)
- [Log-likelihood from the scaled forward recursion](scaled-forward-log-likelihood.md)
- [Scaled forward variables give the filtering distribution](scaled-forward-filter.md)
- [The forward algorithm computes the likelihood](likelihood-eq-sum-forward.md)
- [Observation marginal mass as a real number](../../hidden-markov-and-kalman-laws/joint-law-of-a-normalized-hidden-markov-model/obs-marginal-apply-to-real.md)

## Expansion

Treat the first zero normalizer, including $u=0$, and its effect on the likelihood and conditional filter for that prefix and all its extensions.

## Sources

- L. R. Rabiner, "A tutorial on hidden Markov models and selected applications in speech recognition", Proceedings of the IEEE 77 (1989), 257–286, <https://doi.org/10.1109/5.18626> (scaling).
- M. Stamp, [*A Revealing Introduction to Hidden Markov Models*](https://www.cs.sjsu.edu/~stamp/RUA/HMM.pdf#page=11), San Jose State University, 12 April 2021, §6, pp. 11–12, for the reciprocal multipliers $1/c_u$ and (13)–(15); §7, step 2, pp. 13–14, for the scaled recursion and step 4, p. 14, for the posterior at the end of the word.
- C. M. Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006, §13.2.4, (13.55)–(13.59), for the filter and normalizers when the divisions are defined.
