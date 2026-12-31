# The averaged pulse of theta neurons is an average over the Poisson kernel

Let $n\ge0$ be an integer, let $P_n$ be the pulse and $H_n$ the averaged pulse of the [neural field equation of theta neurons](theta-neuron-ring-network-and-its-ott-antonsen-neural-field.md). For $z\in\mathbb C$ with $|z|<1$ let

$$
\rho_z(\theta)=\frac{1-|z|^2}{2\pi\,|e^{i\theta}-z|^2}
$$

be the [Poisson density](../../../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/poisson-density.md) with first moment $z$. Then

$$
\int_0^{2\pi}\rho_z(\theta)\,P_n(\theta)\,d\theta=H_n(z).
$$

## Depends on

- [Ott–Antonsen neural field equation of theta neurons on a ring](theta-neuron-ring-network-and-its-ott-antonsen-neural-field.md), for the pulse $P_n$ and the averaged pulse $H_n$
- [Poisson density](../../../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/poisson-density.md), for $\rho_z$ with first moment $z$

## Sources

- Laing CR, Omel'chenko OE. Periodic solutions in next generation neural field models. *Biological Cybernetics* 117 (2023) 259–274, §1, the expression for $H_n$ after equation (5). <https://doi.org/10.1007/s00422-023-00969-6>. PMCID: PMC10600056.
