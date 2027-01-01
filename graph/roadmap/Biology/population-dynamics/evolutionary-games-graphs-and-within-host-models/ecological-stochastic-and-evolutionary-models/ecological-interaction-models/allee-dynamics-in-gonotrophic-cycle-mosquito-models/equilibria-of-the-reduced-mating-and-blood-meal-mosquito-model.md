# Equilibria of the reduced mating and blood-meal mosquito model

Consider the [reduced mating and blood-meal mosquito model](reduced-mating-and-blood-meal-mosquito-model.md) and its number $\alpha = S\xi\gamma/\mu_{M_B}$. Put

$$\mathcal{R}=\frac{b}{b+\mu_B}\Big(\frac{(1-\omega)qa_V}{a_V+\mu_{R_V}}\,\frac{\tau_VV}{\tau_VV+\mu_{Q_V}}+\frac{\omega pa_H}{a_H+\mu_{R_H}}\,\frac{\tau_HH}{\tau_HH+\mu_{Q_H}}\Big)$$

and suppose that $\mathcal R < 1$. Put

$$\rho\mathcal{D}=\frac{\lambda_0\theta\xi\gamma}{\mu_{A2}}\,\frac{\mathcal{R}}{1-\mathcal{R}}, \qquad \Gamma=\frac{\gamma+\mu_{A1}}{\mu_{A2}}, \qquad \Delta=\frac{\mu_{F_B}}{\alpha}, \qquad l=\frac1{L_P} .$$

Let $\Omega$ be the set of states $(A, F_B, B, Q_H, Q_V, R_H, R_V)$ with nonnegative coordinates, $A \le L_P$ and $F_B \le \theta\mu_{M_B}/S$. For $A \ge 0$ let $\mathbf x^*(A) = (A, F_B, B, Q_H, Q_V, R_H, R_V)$ be the state with

$$\begin{aligned}
F_B&=\frac{\theta\xi\gamma A}{\alpha A+\mu_{F_B}}, & B&=\frac{\alpha AF_B}{(b+\mu_B)(1-\mathcal R)}, & Q_H&=\frac{b\omega B}{\tau_HH+\mu_{Q_H}},\\
Q_V&=\frac{b(1-\omega)B}{\tau_VV+\mu_{Q_V}}, & R_H&=\frac{p\tau_HHQ_H}{a_H+\mu_{R_H}}, & R_V&=\frac{q\tau_VVQ_V}{a_V+\mu_{R_V}} .
\end{aligned}$$

**Theorem.** The state $\mathbf 0$ is an equilibrium of the reduced model. If $\mathbf x \in \Omega$ is an equilibrium other than $\mathbf 0$, then its first coordinate $A$ satisfies $0 < A < L_P$ and

$$(l\rho\mathcal{D}+1)A^2+(\Gamma+\Delta-\rho\mathcal{D})A+\Gamma\Delta=0,$$

and $\mathbf x = \mathbf x^*(A)$. Conversely, for every solution $A$ of this equation with $0 < A < L_P$ the state $\mathbf x^*(A)$ is an equilibrium in $\Omega$.

See [Number of equilibria of the reduced mating and blood-meal mosquito model](number-of-equilibria-of-the-reduced-mating-and-blood-meal-mosquito-model.md).

## Remarks

If $p,q\le1$, then $\mathcal R$ is the probability that a breeding female completes one reproductive cycle and returns, and the mean number of returning reproductive cycles per breeding female is $\mathcal R/(1-\mathcal R)$.

## Sources

- J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, "A vector Allee effect in mosquito dynamics", Discrete and Continuous Dynamical Systems - B 30 (2025), 4162–4184, <https://doi.org/10.3934/dcdsb.2025079>; numbering as in arXiv:2411.06551: Section 2.1 (asymptotic reduction), Lemma 3.1, Theorems 3.1–3.4 and Corollary 3.1.

## Related topics

- [Vector Allee effect in a mating and blood-meal mosquito model](vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md)
- [Reduced mating and blood-meal mosquito model](reduced-mating-and-blood-meal-mosquito-model.md)
- [Number of equilibria of the reduced mating and blood-meal mosquito model](number-of-equilibria-of-the-reduced-mating-and-blood-meal-mosquito-model.md)
