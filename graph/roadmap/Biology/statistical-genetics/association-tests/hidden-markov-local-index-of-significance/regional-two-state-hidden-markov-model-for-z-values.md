# Regional two-state hidden Markov model for z-values

The parameters $\Psi$ of the model with $m\ge1$ components are transition probabilities $a_{01},a_{10}\in[0,1]$ with $a_{01}+a_{10}>0$, weights $\xi_1,\dots,\xi_m\ge0$ with $\sum_i\xi_i=1$, means $\mu_1,\dots,\mu_m\in\mathbb R$ and variances $\sigma_1^2,\dots,\sigma_m^2>0$. The regional two-state hidden Markov model with parameters $\Psi$ is the [hidden Markov model](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/hmm.md) with states $0$ (not associated) and $1$ (associated), real observations and

- initial probabilities $\pi(0)=\dfrac{a_{10}}{a_{10}+a_{01}}$ and $\pi(1)=\dfrac{a_{01}}{a_{10}+a_{01}}$;
- transition matrix $\Lambda=\begin{pmatrix}1-a_{01}&a_{01}\\a_{10}&1-a_{10}\end{pmatrix}$, with rows and columns in the order $0,1$;
- emission densities $e_0$, the density of $N(0,1)$, and $e_1=\sum_{i=1}^m\xi_i\,\varphi_i$, where $\varphi_i$ is the density of $N(\mu_i,\sigma_i^2)$.

See [Local index of significance in a regional hidden Markov model](local-index-of-significance-in-a-regional-hidden-markov-model.md) for the posterior weight of the state $0$ in this model.

## Remarks

The initial law is stationary, since $\pi(0)a_{01}=\pi(1)a_{10}$. In applications the observations can be the z-values of consecutive SNPs in one region of a chromosome, obtained from case–control $\chi^2$ p-values, and the parameters can be fitted by the EM algorithm. This is not part of the definition.

## Sources

- J. Xiao, W. Zhu, J. Guo, "Large-scale multiple testing in genome-wide association studies via region-specific hidden Markov models", *BMC Bioinformatics* 14 (2013), Methods: region-specific multi-HMM, <https://doi.org/10.1186/1471-2105-14-282>, PMCID PMC3850654.
