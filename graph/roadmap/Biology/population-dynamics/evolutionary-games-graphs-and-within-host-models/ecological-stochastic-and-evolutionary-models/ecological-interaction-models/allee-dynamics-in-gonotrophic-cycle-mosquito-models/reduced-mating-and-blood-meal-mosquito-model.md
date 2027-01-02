# Reduced mating and blood-meal mosquito model

The parameters are the positive real numbers $\lambda_0$, $L_P$, $\gamma$, $\mu_{A1}$, $\mu_{A2}$, $\xi$, $\theta$, $\mu_{M_B}$, $S$, $\mu_{F_B}$, $b$, $\mu_B$, $\omega$, $\tau_H$, $H$, $\mu_{Q_H}$, $\tau_V$, $V$, $\mu_{Q_V}$, $p$, $a_H$, $\mu_{R_H}$, $q$, $a_V$ and $\mu_{R_V}$, with $\omega < 1$. Put

$$\alpha = \frac{S\xi\gamma}{\mu_{M_B}} .$$

**Definition.** The *reduced mating and blood-meal mosquito model* is the system

$$\begin{aligned}
A'&=\lambda_0(a_HR_H+a_VR_V)\Big(1-\frac{A}{L_P}\Big)-(\gamma+\mu_{A1}+\mu_{A2}A)A,\\
F_B'&=\theta\xi\gamma A-\alpha AF_B-\mu_{F_B}F_B,\\
B'&=\alpha AF_B+a_HR_H+a_VR_V-(b+\mu_B)B,\\
Q_H'&=b\omega B-(\tau_HH+\mu_{Q_H})Q_H,\qquad Q_V'=b(1-\omega)B-(\tau_VV+\mu_{Q_V})Q_V,\\
R_H'&=p\tau_HHQ_H-(a_H+\mu_{R_H})R_H,\qquad R_V'=q\tau_VVQ_V-(a_V+\mu_{R_V})R_V
\end{aligned}$$

for the state $(A, F_B, B, Q_H, Q_V, R_H, R_V) \in \mathbb R^7$.

## Remarks

The equations are also defined if some of the parameters other than $L_P$ and $\mu_{M_B}$ are $0$ or $\omega=1$.

The source's claims beyond the statement above. In the source $A$ stands for aquatic biomass, $F_B$ for newly emerged females, $B$ for mated females, $Q_H$ and $Q_V$ for females questing for blood on humans and on other vertebrates, and $R_H$ and $R_V$ for fed females. Fed females return to lay eggs at the rate $a_HR_H+a_VR_V$, which stands in the equations of $A$ and $B$, and are then mated females again. Formally set $\varepsilon = 0$ in the equations of the [full model](full-mating-and-blood-meal-mosquito-model.md); the resulting algebraic equation gives $M_B = \xi\gamma A/\mu_{M_B}$, and the others become this system.

## Sources

- J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, "A vector Allee effect in mosquito dynamics", Discrete and Continuous Dynamical Systems - B 30 (2025), 4162–4184, <https://doi.org/10.3934/dcdsb.2025079>; numbering as in arXiv:2411.06551: Section 2.1 (asymptotic reduction).

## Related topics

- [Vector Allee effect in a mating and blood-meal mosquito model](vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md)
- [Full mating and blood-meal mosquito model](full-mating-and-blood-meal-mosquito-model.md)
- [Equilibria of the reduced mating and blood-meal mosquito model](equilibria-of-the-reduced-mating-and-blood-meal-mosquito-model.md)
