# Mean voltage of theta neurons from the order parameter

Let $z\in\mathbb C$ with $|z|<1$, let $\rho_z(\theta)=\dfrac{1-|z|^2}{2\pi\,|e^{i\theta}-z|^2}$ be the [Poisson density](../../../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/poisson-density.md) with first moment $z$, and put

$$
w=\frac{1-\bar z}{1+\bar z},\qquad
p_z(v)=\rho_z(2\arctan v)\,\frac{2}{1+v^2}\quad(v\in\mathbb R).
$$

So $p_z$ is the density of the voltage $v=\tan(\theta/2)$ when $\theta$ has the density $\rho_z$. Then

$$
\lim_{R\to\infty}\int_{-R}^{R}v\,p_z(v)\,dv=\operatorname{Im}w .
$$

The mean voltage is this symmetric limit. It is not an expectation in the ordinary sense, as $p_z$ is a Cauchy density.

## Depends on

- [Poisson density](../../../ott-antonsen-ansatz-for-the-continuum-kuramoto-m/poisson-density.md), for $\rho_z$ with first moment $z$

## Remarks

The source's claims beyond the statement above. Theta neurons are equivalent to quadratic integrate-and-fire neurons, and with $z=z(x,t)$ a solution of the [neural field equation](theta-neuron-ring-network-and-its-ott-antonsen-neural-field.md), $\operatorname{Im}w$ is the mean voltage at $x$.

## Sources

- Laing CR, Omel'chenko OE. Periodic solutions in next generation neural field models. *Biological Cybernetics* 117 (2023) 259–274, §1, after equation (5). <https://doi.org/10.1007/s00422-023-00969-6>. PMCID: PMC10600056.
