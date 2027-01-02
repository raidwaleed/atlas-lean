# Phase-type gonotrophic cycle model

Let $\vec\alpha \in \mathbb{R}^n$, let $A$ be a real $n \times n$ matrix, let $\rho_J, \mu_J, \mu, \gamma_V, \gamma_R$ be real numbers, let $\varphi : \mathbb{R}^2 \to \mathbb{R}$ be a function, the *recruitment*, and let $\vec 1$ be the vector of $n$ ones. The model is the following system of differential equations for the numbers of juveniles $J$, biting-stage adults $\vec B = (B_1, \dots, B_n)^T$, ovipositing adults $V$ and resting adults $R$:

$$\begin{aligned}
\dot J &= \varphi(V, J) - (\rho_J + \mu_J) J, &
\dot{\vec B} &= (\rho_J J + \gamma_R R)\,\vec\alpha + A^{T}\vec B - \mu \vec B,\\
\dot V &= -(A\vec 1)^{T}\vec B - (\gamma_V + \mu) V, &
\dot R &= \gamma_V V - (\gamma_R + \mu) R.
\end{aligned}$$

In the application $\vec\alpha$ is the initial distribution over the $n$ states of the biting stage, $A$ is their rate matrix, $\rho_J$ is the maturation rate, $\mu_J$ and $\mu$ are the death rates of juveniles and adults, and $\gamma_V$ and $\gamma_R$ are the rates of leaving oviposition and rest.

## Remarks

The source's claims beyond the statement above. A **phase-type distribution** $\mathrm{PH}(\vec\alpha, A)$ is the absorption time of a continuous-time Markov chain with $n$ transient states, initial distribution $\vec\alpha$ over them and transient rate matrix $A$ ($a_{ij} \ge 0$ for $i \ne j$, $a_{jj} < 0$), with exit-rate vector $-A\vec 1$. Its mean is $\vec\alpha^{T}(-A)^{-1}\vec 1$, and phase-type laws are dense among distributions on $(0,\infty)$. For such $\vec\alpha$ and $A$ the biting dwell time of the model is $\mathrm{PH}(\vec\alpha, A)$ (linear chain trick).

See [Is Transient Subgenerator](../../../../../phylogenetics/tree-shape-and-balance/phase-type-diversification-models/is-transient-subgenerator.md) for rate matrices with nonnegative exit rates and [Phase Type Mean](../../../../../phylogenetics/tree-shape-and-balance/phase-type-diversification-models/phase-type-mean.md) for the mean.

## Sources

- K. J. Dahlin, M. A. Robert, L. M. Childs, "Once bitten, twice shy: a modeling framework for incorporating heterogeneous mosquito biting into transmission models", Bulletin of Mathematical Biology (2025), Eqs. (1)–(2), Proposition 1, Theorem 1 and Corollaries 1–2, <https://doi.org/10.1007/s11538-025-01540-z>, PMCID PMC12528224.
