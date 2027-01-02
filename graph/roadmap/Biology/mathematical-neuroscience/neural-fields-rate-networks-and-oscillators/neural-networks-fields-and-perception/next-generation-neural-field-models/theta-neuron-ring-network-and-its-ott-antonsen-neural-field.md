# Ott–Antonsen neural field equation of theta neurons on a ring

Let $K:\mathbb R\to\mathbb R$ be $2\pi$-periodic, for example $K(x)=(1+A\cos x)/(2\pi)$ with $A\in\mathbb R$. Let $n\ge0$ be an integer, let $\eta_0,\kappa\in\mathbb R$ and let $\gamma>0$.

**The averaged pulse.** The pulse is $P_n(\theta)=a_n(1-\cos\theta)^n$ with $a_n=2\pi\big/\int_0^{2\pi}(1-\cos\theta)^n\,d\theta$, so that $\int_0^{2\pi}P_n=2\pi$. It has a finite expansion $P_n(\theta)=\sum_{k=0}^n b_k\cos(k\theta)$. Put $H_n(z)=\sum_{k=0}^n b_k\operatorname{Re}(z^k)$ for $z\in\mathbb C$, a real polynomial in $z$ and $\bar z$ with $H_n(e^{i\theta})=P_n(\theta)$.

**The equation.** A function $z(x,t)$ of $x,t\in\mathbb R$ with complex values is a solution of the neural field equation if for every $t$

- $z(\cdot,t)$ is $2\pi$-periodic and $|z(x,t)|\le1$ for every $x$;
- $y\mapsto K(x-y)H_n(z(y,t))$ is integrable over $[0,2\pi]$ for every $x$;
- for every $x$ the derivative $\partial_tz(x,t)$ exists and

    $$
    \partial_t z = \frac{(i\eta_0 - \gamma)(1+z)^2 - i(1-z)^2}{2} + \frac{i\kappa}{2}(1+z)^2\, (K * H_n(z)),
    $$

    where $(K*\varphi)(x)=\int_0^{2\pi}K(x-y)\varphi(y)\,dy$ and $z$, $H_n(z)$ are taken at the time $t$.

## Remarks

The source's claims beyond the statement above. In the limit $N\to\infty$ of the [theta-neuron ring network](theta-neuron-ring-network.md), with independent excitabilities of Lorentzian law with centre $\eta_0$ and half-width $\gamma$, the Ott–Antonsen ansatz gives the long-time dynamics in terms of this equation. Here $z(x,t)$ is a local complex order parameter, the local average of $e^{i\theta}$ near the position $x\in[0,2\pi)$. The vector field of a theta neuron is a first-degree trigonometric polynomial in $\theta$, so the family of Poisson-kernel (Ott–Antonsen) densities is invariant, and attracting for Lorentzian heterogeneity. On it the density at $x$ is determined by $z(x,t)$, and the Lorentzian average is evaluated by residues at $\eta_0+i\gamma$. The equation is a "next generation" neural field because it is derived from spiking dynamics rather than postulated as an Amari-type rate equation. Unlike classical one-population neural fields, it supports stable time-periodic bump states, for example with $A=-5$, $\kappa=1$ and $\gamma=0.01$.

The statement above only defines the equation and its solutions. It does not say that the finite networks converge to it.

## Sources

- Laing CR, Omel'chenko OE. Periodic solutions in next generation neural field models. *Biological Cybernetics* 117 (2023) 259–274, §1, equations (4) and (5). <https://doi.org/10.1007/s00422-023-00969-6>. PMCID: PMC10600056.
