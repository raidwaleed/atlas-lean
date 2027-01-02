# Number of equilibria of the reduced mating and blood-meal mosquito model

Consider the [reduced mating and blood-meal mosquito model](reduced-mating-and-blood-meal-mosquito-model.md) and its number $\alpha = S\xi\gamma/\mu_{M_B}$. Put

$$\mathcal{R}=\frac{b}{b+\mu_B}\Big(\frac{(1-\omega)qa_V}{a_V+\mu_{R_V}}\,\frac{\tau_VV}{\tau_VV+\mu_{Q_V}}+\frac{\omega pa_H}{a_H+\mu_{R_H}}\,\frac{\tau_HH}{\tau_HH+\mu_{Q_H}}\Big)$$

and suppose that $\mathcal R < 1$. Put

$$\rho\mathcal{D}=\frac{\lambda_0\theta\xi\gamma}{\mu_{A2}}\,\frac{\mathcal{R}}{1-\mathcal{R}}, \qquad \Gamma=\frac{\gamma+\mu_{A1}}{\mu_{A2}}, \qquad \Delta=\frac{\mu_{F_B}}{\alpha}, \qquad l=\frac1{L_P} .$$

Put

$$N^*=\Gamma+\Delta+2l\Gamma\Delta+2\sqrt{\Gamma\Delta+l(\Gamma+\Delta)\Gamma\Delta+l^2\Gamma^2\Delta^2} .$$

Let $\Omega$ be the set of states $(A, F_B, B, Q_H, Q_V, R_H, R_V)$ with nonnegative coordinates, $A \le L_P$ and $F_B \le \theta\mu_{M_B}/S$. For $A \ge 0$ let $\mathbf x^*(A)$ be the state on the page [Equilibria of the reduced mating and blood-meal mosquito model](equilibria-of-the-reduced-mating-and-blood-meal-mosquito-model.md).

**Theorem.**

1. If $\rho\mathcal D < N^*$, then $\mathbf 0$ is the only equilibrium of the reduced model in $\Omega$.
2. If $\rho\mathcal D = N^*$, then there is $A_{12}$ with $0 < A_{12} < L_P$ such that the equilibria in $\Omega$ are $\mathbf 0$ and $\mathbf x^*(A_{12})$. All coordinates of $\mathbf x^*(A_{12})$ are positive.
3. If $\rho\mathcal D > N^*$, then there are $A_1$ and $A_2$ with $0 < A_1 < A_2 < L_P$ such that the equilibria in $\Omega$ are $\mathbf 0$, $\mathbf x^*(A_1)$ and $\mathbf x^*(A_2)$. All coordinates of $\mathbf x^*(A_1)$ are positive, and each is smaller than the same coordinate of $\mathbf x^*(A_2)$.

## Remarks

$N^*=(\sqrt\Gamma+\sqrt\Delta)^2$ if $l=0$.

## Sources

- J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, "A vector Allee effect in mosquito dynamics", Discrete and Continuous Dynamical Systems - B 30 (2025), 4162–4184, <https://doi.org/10.3934/dcdsb.2025079>; numbering as in arXiv:2411.06551: Lemma 3.1, Theorems 3.1–3.4 and Corollary 3.1.

## Related topics

- [Vector Allee effect in a mating and blood-meal mosquito model](vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md)
- [Equilibria of the reduced mating and blood-meal mosquito model](equilibria-of-the-reduced-mating-and-blood-meal-mosquito-model.md)
- [Aquatic levels of the positive equilibria in the mating and blood-meal mosquito model](aquatic-levels-of-the-positive-equilibria-in-the-mating-and-blood-meal-mosquito-model.md)
