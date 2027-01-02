# Firing rate of theta neurons from the order parameter

Let $z\in\mathbb C$ with $|z|<1$, let $\rho_z(\theta)=\dfrac{1-|z|^2}{2\pi\,|e^{i\theta}-z|^2}$ be the [Poisson density](../../../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/poisson-density.md) with first moment $z$, and put

$$
w=\frac{1-\bar z}{1+\bar z}.
$$

Then $\operatorname{Re}w>0$ and

$$
2\,\rho_z(\pi)=\frac{\operatorname{Re}w}{\pi}.
$$

The left side is the flux of the density $\rho_z$ through the firing phase $\theta=\pi$, as the velocity $1-\cos\theta+(1+\cos\theta)(\eta+\kappa I)$ of a theta neuron is $2$ there for every input. So $\pi^{-1}\operatorname{Re}w$ is the instantaneous firing rate at a position where the phases have the density $\rho_z$.

## Depends on

- [Poisson density](../../../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/poisson-density.md), for $\rho_z$ with first moment $z$

## Remarks

The source's claims beyond the statement above. Theta neurons are equivalent to quadratic integrate-and-fire neurons, and with $z=z(x,t)$ a solution of the [neural field equation](theta-neuron-ring-network-and-its-ott-antonsen-neural-field.md), $\pi^{-1}\operatorname{Re}w$ is the instantaneous firing rate at $x$.

## Sources

- Laing CR, Omel'chenko OE. Periodic solutions in next generation neural field models. *Biological Cybernetics* 117 (2023) 259–274, §1, after equation (5). <https://doi.org/10.1007/s00422-023-00969-6>. PMCID: PMC10600056.
