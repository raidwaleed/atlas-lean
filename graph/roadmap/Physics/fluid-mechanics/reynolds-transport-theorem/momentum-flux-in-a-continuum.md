# Momentum flux in a continuum

Let $d\ge1$ be an integer. Let $\rho:\mathbb R^d\to\mathbb R$, $v:\mathbb R^d\to\mathbb R^d$ and $\sigma:\mathbb R^d\to\mathbb R^{d\times d}$ be functions, called the density, the velocity and the Cauchy stress, where $\sigma_{ji}(x)$ stands for the $j$-th component of the traction at $x$ on a surface with unit normal $e_i$. For $j\in\{1,\dots,d\}$ the *momentum flux* of the $j$-th momentum component is the vector field $\Phi_j:\mathbb R^d\to\mathbb R^d$ with the components

$$
\Phi_j(x)_i=\rho(x)\,v_j(x)\,v_i(x)-\sigma_{ji}(x)\qquad(i=1,\dots,d).
$$

The functions are arbitrary: neither a sign of $\rho$, nor any regularity, nor the symmetry of $\sigma$ is asked.

See [Conservative momentum balance with variable density and forcing](conservative-momentum-balance-with-variable-density.md), [Exact ensemble-averaged momentum equation](../boundary-layers-and-turbulence/ensemble-averaged-momentum-the-exact-mean-moment/mean-momentum.md) and [The port momentum flux as a control-volume momentum flux](../turbomachinery/rotor-ports/local-momentum-flux-eq-momentum-flux.md).

## Sources

- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), *J. Plasma Phys.* 82 (2016), 205820301, §4.6, (4.44)–(4.45), p. 26: flux convention without external forcing.
