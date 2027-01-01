# Aquatic levels of the positive equilibria in the mating and blood-meal mosquito model

Let $\Gamma, \Delta, l > 0$ be the numbers $\Gamma = \frac{\gamma + \mu_{A1}}{\mu_{A2}}$, $\Delta = \frac{\mu_{F_B}}{\alpha}$ and $l = \frac1{L_P}$ of the [reduced mating and blood-meal mosquito model](reduced-mating-and-blood-meal-mosquito-model.md), with $\alpha = S\xi\gamma/\mu_{M_B}$, and put

$$N^*=\Gamma+\Delta+2l\Gamma\Delta+2\sqrt{\Gamma\Delta+l(\Gamma+\Delta)\Gamma\Delta+l^2\Gamma^2\Delta^2} .$$

For $x \ge N^*$ suppose that $A_1(x) \le A_2(x)$ are real numbers such that

$$(lx+1)A^2+(\Gamma+\Delta-x)A+\Gamma\Delta=(lx+1)(A-A_1(x))(A-A_2(x))$$

for every real $A$.

**Theorem.**

1. If $N^* \le x < y$, then $A_1(y) < A_1(x)$ and $A_2(x) < A_2(y)$.
2. For every $\varepsilon > 0$ there is a number $X$ such that $A_1(x) < \varepsilon$ and $A_2(x) > L_P - \varepsilon$ for every $x \ge N^*$ with $x \ge X$.

With $\rho\mathcal D$ in place of $x$, the equation $(lx+1)A^2+(\Gamma+\Delta-x)A+\Gamma\Delta = 0$ is the equation for the first coordinate of an equilibrium in $\Omega$ other than $\mathbf 0$ on the page [Equilibria of the reduced mating and blood-meal mosquito model](equilibria-of-the-reduced-mating-and-blood-meal-mosquito-model.md).

## Remarks

Such numbers exist for every $x\ge N^*$, and they are the two real roots, counted with multiplicity: the discriminant $(x-\Gamma-\Delta)^2-4\Gamma\Delta(lx+1)$ is $(x-N^*)(x-N_-)$, where $N_-\le N^*$ is its smaller zero.

## Sources

- J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, "A vector Allee effect in mosquito dynamics", Discrete and Continuous Dynamical Systems - B 30 (2025), 4162–4184, <https://doi.org/10.3934/dcdsb.2025079>; numbering as in arXiv:2411.06551: Lemma 3.1, Theorems 3.1–3.4 and Corollary 3.1.

## Related topics

- [Vector Allee effect in a mating and blood-meal mosquito model](vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md)
- [Number of equilibria of the reduced mating and blood-meal mosquito model](number-of-equilibria-of-the-reduced-mating-and-blood-meal-mosquito-model.md)
