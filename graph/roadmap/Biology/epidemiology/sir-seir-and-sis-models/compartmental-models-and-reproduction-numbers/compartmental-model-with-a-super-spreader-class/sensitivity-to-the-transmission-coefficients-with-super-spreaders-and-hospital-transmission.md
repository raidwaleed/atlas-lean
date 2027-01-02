# Sensitivity indices of the transmission coefficients in an epidemic model with super-spreaders and hospital transmission

In the [epidemic model with super-spreaders and hospital transmission](epidemic-model-with-super-spreaders-and-hospital-transmission.md) let $R_0$ be the [basic reproduction number of the model](basic-reproduction-number-of-an-epidemic-model-with-super-spreaders-and-hospital-transmission.md),

$$
R_0 = \frac{\beta\rho_1\,(\gamma_a l + \varpi_h)}{\varpi_i\,\varpi_h} + \frac{(\beta\gamma_a l + \beta'\varpi_h)\,\rho_2}{\varpi_p\,\varpi_h} .
$$

Take $R_0$ as a function of $\beta$ and $\beta'$, with the other parameters fixed and for all real values of $\beta$ and $\beta'$. The *normalized sensitivity index* of a parameter $\theta$ is $\Upsilon_\theta = \frac{\partial R_0}{\partial \theta}\,\frac{\theta}{R_0}$, for $R_0 \ne 0$.

**Proposition.** At parameters of the model with $R_0 \ne 0$,

$$
\frac{\partial R_0}{\partial \beta} = \frac{\rho_1(\gamma_a l + \varpi_h)}{\varpi_i\varpi_h} + \frac{\gamma_a l\rho_2}{\varpi_p\varpi_h}, \qquad \frac{\partial R_0}{\partial \beta'} = \frac{\rho_2}{\varpi_p},
$$

and

$$
\Upsilon_{\beta} + \Upsilon_{\beta'} = 1 .
$$

See also [Sensitivity indices of the branch probabilities in an epidemic model with super-spreaders and hospital transmission](sensitivity-to-the-branch-probabilities-with-super-spreaders-and-hospital-transmission.md).

## Proof sketch

$R_0$ is a linear function of $(\beta, \beta')$, so Euler's identity for functions that are homogeneous of degree one gives $\beta\,\partial R_0/\partial\beta + \beta'\,\partial R_0/\partial\beta' = R_0$. Divide by $R_0$.

## Sources

- F. Ndaïrou, I. Area, J. J. Nieto, D. F. M. Torres, "Mathematical modeling of COVID-19 transmission dynamics with a case study of Wuhan", Chaos, Solitons & Fractals 135 (2020) 109846, Eqs. (1)–(7), Theorem 1 and Section 4 (not read; unverified), <https://doi.org/10.1016/j.chaos.2020.109846> (PMC7184012).
