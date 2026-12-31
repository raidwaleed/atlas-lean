# Theta-neuron ring network

Let $N\ge1$, let $K:\mathbb R\to\mathbb R$ be $2\pi$-periodic, let $n\ge0$ be an integer and let $\kappa,\eta_1,\dots,\eta_N\in\mathbb R$. The pulse is $P_n(\theta)=a_n(1-\cos\theta)^n$ with $a_n=2\pi\big/\int_0^{2\pi}(1-\cos\theta)^n\,d\theta$, so that $\int_0^{2\pi}P_n=2\pi$. Real functions $\theta_1,\dots,\theta_N$ of the time $t\in\mathbb R$ are a solution of the *theta-neuron ring network* if for every $t$ and every $j$

$$
\dot\theta_j = 1 - \cos\theta_j + (1 + \cos\theta_j)(\eta_j + \kappa I_j),
\qquad
I_j = \frac{2\pi}{N} \sum_{k=1}^N K\!\left(\tfrac{2\pi(j-k)}{N}\right) P_n(\theta_k).
$$

The excitabilities $\eta_j$ are fixed numbers here, and the phases $\theta_j$ are real numbers, not taken modulo $2\pi$.

## Depends on

None.

## Remarks

The source's claims beyond the statement above. The $N$ theta neurons are equally spaced on a ring, and $K$ is their coupling kernel, for example $K(x)=(1+A\cos x)/(2\pi)$. The excitabilities are independent, all with the Lorentzian law with centre $\eta_0$ and half-width $\gamma>0$. Each theta neuron is the normal form of a saddle-node-on-invariant-circle bifurcation.

## Sources

- Laing CR, Omel'chenko OE. Periodic solutions in next generation neural field models. *Biological Cybernetics* 117 (2023) 259–274, §1, equations (1)–(3). <https://doi.org/10.1007/s00422-023-00969-6>. PMCID: PMC10600056.
