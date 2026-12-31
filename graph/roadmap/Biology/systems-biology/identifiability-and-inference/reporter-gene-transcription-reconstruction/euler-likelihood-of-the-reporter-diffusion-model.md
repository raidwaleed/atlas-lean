# Euler likelihood of the reporter diffusion model

For the [reporter diffusion model](reporter-diffusion-model.md), with drifts $\zeta_M,\zeta_P$ and volatilities $\sigma_M,\sigma_P$: for observations $y_i=(M(t_i),P(t_i))$ with small time increments $\Delta t_i=t_{i+1}-t_i>0$, the transition density is approximated by a bivariate normal with mean $y_i+(\zeta_M,\zeta_P)\Delta t_i$ and covariance $\mathrm{diag}(\sigma_M^2,\sigma_P^2)\Delta t_i$, all evaluated at $y_i$, and the approximate likelihood is defined as the product of these densities over $i$. This display defines the likelihood; the source motivates it, like the diffusion model, by moment matching and small sampling intervals, without a limit theorem.

Each factor is a density only when its covariance is nonsingular, that is, when both total jump rates $\tau(t_i)+\delta_m M(t_i)$ and $\alpha M(t_i)+\delta_p P(t_i)$ are positive at the left endpoint $t_i$. If one of them is zero, the covariance is singular: for instance, with $\tau\equiv0$ and $M(t_i)=P(t_i)=0$ the normal law is the point mass at $y_i$, which has no density in the plane. The Lean definition takes such a factor to be $0$; this zero extends the formula to the singular case by convention and is not a density.

## Depends on

- [Reporter diffusion model](reporter-diffusion-model.md)

## Expansion

In the companion mean-ODE approach the same solution path is used as the mean of a chosen observation distribution, with initial conditions as extra parameters; both likelihoods feed a Bayesian posterior sampled by MCMC, with latent bridge points inserted between sparse observations.

## Sources

- B. Finkenstädt, E. A. Heron, M. Komorowski, K. Edwards, S. Tang, C. V. Harper, J. R. E. Davis, M. R. H. White, A. J. Millar, D. A. Rand, "Reconstruction of transcriptional dynamics from gene reporter data using differential equations", Bioinformatics 24 (2008), no. 24, 2901–2907. <https://doi.org/10.1093/bioinformatics/btn562>, PMCID PMC2639297. Section 2, Eq. (4).
