# Exact wave-action conservation for Lagrangians quadratic in the amplitude

Let $d$ be a natural number. The data are real functions $\theta(T, \mathbf{X})$ (phase) of class $C^2$ and $a(T, \mathbf{X})$ (amplitude) of class $C^1$ on $\mathbb{R} \times \mathbb{R}^d$, a background velocity $\mathbf{U}(\mathbf{X}, T) \in \mathbb{R}^d$ of class $C^2$, and real functions $\hat G(\hat\omega, \mathbf{k}, \mathbf{X}, T)$ and $\Omega(\mathbf{k}; \mathbf{X}, T)$ of class $C^2$ in all variables, defined for all real arguments, such that for all $\mathbf{k}, \mathbf{X}, T$

$$
\hat G(\Omega, \mathbf{k}, \mathbf{X}, T) = 0, \qquad \partial_{\hat\omega}\hat G(\Omega, \mathbf{k}, \mathbf{X}, T) \neq 0, \qquad \Omega \neq 0, \qquad \text{where } \Omega = \Omega(\mathbf{k}; \mathbf{X}, T).
$$

The phase-averaged Lagrangian density is $\mathcal{L}(\omega, \mathbf{k}, a; \mathbf{X}, T) = \hat G(\omega - \mathbf{U} \cdot \mathbf{k}, \mathbf{k}, \mathbf{X}, T)\, a^2$. Define the local wavevector $\mathbf{k} = \nabla_{\mathbf{X}}\theta$, the Eulerian frequency $\omega = -\partial_T\theta$, the intrinsic frequency $\hat\omega = \omega - \mathbf{U} \cdot \mathbf{k}$, the function $H(\mathbf{k}, \mathbf{X}, T) = \mathbf{U}(\mathbf{X}, T) \cdot \mathbf{k} + \Omega(\mathbf{k}; \mathbf{X}, T)$, the total group velocity $\mathbf{c}_g = \nabla_{\mathbf{k}} H = \mathbf{U} + \nabla_{\mathbf{k}}\Omega$, the energy density $E = \hat\omega\,\partial_\omega\mathcal{L} - \mathcal{L}$ and the wave-action density $\mathcal{A} = \partial_\omega\mathcal{L}$. In the equations below, $\mathcal{L}$, its derivatives and $\mathbf{c}_g$ are evaluated at $\omega(T, \mathbf{X})$, $\mathbf{k}(T, \mathbf{X})$ and $a(T, \mathbf{X})$.

Assume that for all $(T, \mathbf{X})$ the dispersion relation $\omega = \mathbf{U} \cdot \mathbf{k} + \Omega(\mathbf{k}; \mathbf{X}, T)$ and the Whitham variational equation

$$
\partial_T\left(\partial_\omega\mathcal{L}\right) - \nabla_{\mathbf{X}} \cdot \left(\partial_{\mathbf{k}}\mathcal{L}\right) = 0
$$

hold.

**Theorem.** For all $(T, \mathbf{X})$:

1. $\mathcal{A} = E/\hat\omega$.
2. $\partial_T\mathbf{k} + \nabla_{\mathbf{X}}\,\omega = 0$.
3. The wave action satisfies the local conservation law

    $$
    \frac{\partial}{\partial T}\!\left(\frac{E}{\hat{\omega}}\right) + \nabla_{\mathbf{X}} \cdot \!\left(\mathbf{c}_g\,\frac{E}{\hat{\omega}}\right) = 0.
    $$

4. Let $\mathbf{Y} : \mathbb{R} \to \mathbb{R}^d$ be differentiable with $\mathbf{Y}'(T) = \mathbf{c}_g$ at $(T, \mathbf{Y}(T))$ for all $T$. Then for all $T$

    $$
    \frac{d}{dT}\,\mathbf{k}(T, \mathbf{Y}(T)) = -\nabla_{\mathbf{X}} H, \qquad \frac{d}{dT}\,\omega(T, \mathbf{Y}(T)) = \partial_T H,
    $$

    where the derivatives of $H$ are taken with $\mathbf{k}$ held fixed and evaluated at $\mathbf{k}(T, \mathbf{Y}(T))$, $\mathbf{Y}(T)$ and $T$. If $\mathbf{U}$ and $\Omega$ do not depend on $T$, then $\omega(T, \mathbf{Y}(T))$ is constant in $T$.

See [Bretherton–Garrett wave-action conservation](bretherton-garrett-wave-action-conservation.md) for the law at leading order for slowly varying wavetrains.

## Remarks

The source's claims beyond the statement above. In the model of a slowly varying wavetrain, $\mathbf{X}$ and $T$ are slow variables, $a$ is the amplitude of the wavetrain, $\theta$ gives its phase, and $E$ is its phase-averaged wave energy density.

## Sources

- F. P. Bretherton and C. J. R. Garrett, *Wavetrains in inhomogeneous moving media*, Proc. R. Soc. Lond. A 302(1471) (1968), 529–554, [DOI:10.1098/rspa.1968.0034](https://doi.org/10.1098/rspa.1968.0034), Sections 2–3, eq. (3.7), pp. 532–540, for the conservation law at leading order (not read; unverified).
