# Piecewise approximate Bayesian computation

For a discretely observed Markov process (for example a stochastic Lotka–Volterra or chemical reaction network), the likelihood without the contribution of the first observation has one factor per observed transition. Piecewise approximate Bayesian computation estimates the posterior given each transition, multiplies these estimates and a power of the prior, and normalises. Working on one transition at a time avoids summary statistics and permits very small tolerances; the factor densities are estimated by Gaussian or Gaussian-kernel fits.

- [Piecewise ABC factorisation of the posterior of a discretely observed Markov model](piecewise-abc-factorisation-of-the-posterior-of-a-markov-model.md)
- [Gaussian posterior estimate of piecewise approximate Bayesian computation](gaussian-posterior-estimate-of-piecewise-abc.md)
- [Implied likelihood of piecewise approximate Bayesian computation](implied-likelihood-of-piecewise-abc.md)
- [Kernel density estimates of the factors in piecewise approximate Bayesian computation](kernel-density-estimates-of-the-factors-in-piecewise-abc.md)
