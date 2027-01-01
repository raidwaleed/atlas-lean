# Vector Allee effect in a mating and blood-meal mosquito model

Consider the [reduced mating and blood-meal mosquito model](reduced-mating-and-blood-meal-mosquito-model.md) with $\mathcal R < 1$. The numbers $\mathcal R$, $\rho\mathcal D$, $l$, $\Gamma$, $\Delta$, the set $\Omega$ and the states $\mathbf x^*(A)$ are those of the page [Equilibria of the reduced mating and blood-meal mosquito model](equilibria-of-the-reduced-mating-and-blood-meal-mosquito-model.md), and $N^*$, $A_{12}$, $A_1$ and $A_2$ are those of the page [Number of equilibria of the reduced mating and blood-meal mosquito model](number-of-equilibria-of-the-reduced-mating-and-blood-meal-mosquito-model.md). For states write $\mathbf x \le \mathbf y$ if the inequality holds in each coordinate, and $\mathbf x < \mathbf y$ if moreover $\mathbf x \ne \mathbf y$. All solutions are solutions on $[0, \infty)$. An equilibrium is *globally asymptotically stable on* a set if it is [Lyapunov stable](../../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-lyapunov-stable.md) and every solution that starts in the set converges to it.

**Theorem.** The set $\Omega$ is positively invariant, and the reduced model is cooperative on it: for $i \ne j$ the partial derivative of the $i$-th component of its right-hand side in the $j$-th coordinate is nonnegative on $\Omega$, and also at every state of $\mathbb R^7$ with $0\le A\le L_P$ and $0\le F_B\le\theta\mu_{M_B}/S$. Moreover:

1. If $\rho\mathcal{D}<N^*$, the extinction state $\mathbf{0}$ is globally asymptotically stable on $\Omega$.
2. If $\rho\mathcal{D}=N^*$, every solution that starts in $[\mathbf{0},\mathbf{x}^*(A_{12})]\setminus\{\mathbf{x}^*(A_{12})\}$ converges to $\mathbf 0$, and every solution that starts in $\{\mathbf{x}\in\Omega:\mathbf{x}>\mathbf{x}^*(A_{12})\}$ converges to $\mathbf{x}^*(A_{12})$. The equilibrium $\mathbf{x}^*(A_{12})$ is not Lyapunov stable.
3. If $\rho\mathcal{D}>N^*$, the order interval $[\mathbf{0},\mathbf{x}^*(A_1)]$ and the set $\{\mathbf{x}\in\Omega:\mathbf{x}\ge\mathbf{x}^*(A_1)\}$ are positively invariant. The state $\mathbf{0}$ is globally asymptotically stable on $[\mathbf{0},\mathbf{x}^*(A_1)]\setminus\{\mathbf{x}^*(A_1)\}$, and $\mathbf{x}^*(A_2)$ is globally asymptotically stable on $\{\mathbf{x}\in\Omega:\mathbf{x}>\mathbf{x}^*(A_1)\}$. The equilibrium $\mathbf{x}^*(A_1)$ is not Lyapunov stable.
4. (Asymptotic equivalence) The state $\mathbf 0$ is [locally exponentially stable](../../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-locally-exponentially-stable.md) in each of the items 1 to 3, and so is $\mathbf x^*(A_2)$ in item 3. Let $\mathbf x_0$ be a solution of the reduced model that starts in $\Omega$ and converges to one of these locally exponentially stable equilibria. This includes every solution that starts in a basin of $\mathbf 0$ in the items 1 to 3 or in the basin of $\mathbf x^*(A_2)$ in item 3. Let $m_0 \ge 0$, and for each sufficiently small $\varepsilon > 0$ let $(\mathbf x_\varepsilon, M_{B,\varepsilon})$ be the solution of the [full mating and blood-meal mosquito model](full-mating-and-blood-meal-mosquito-model.md) with $\mathbf x_\varepsilon(0) = \mathbf x_0(0)$ and $M_{B,\varepsilon}(0) = m_0$, where $\mathbf x_\varepsilon$ lists the seven coordinates other than $M_B$. Then, as $\varepsilon \to 0$, $\mathbf{x}_\varepsilon(t)=\mathbf{x}_0(t)+O(\varepsilon)$ uniformly on $[0,\infty)$, and $M_{B,\varepsilon}(t)=\xi\gamma A_0(t)/\mu_{M_B}+O(\varepsilon)$ uniformly on $[t_0,\infty)$ for every $t_0>0$, where $A_0$ is the first coordinate of $\mathbf x_0$. So, if $\rho\mathcal D \ne N^*$, the full model has the same Allee-type pattern for small $\varepsilon$: from each of these initial states it ends within $O(\varepsilon)$ of the equilibrium that the reduced model reaches.
5. (The upper basin at the threshold) Let $\rho\mathcal D = N^*$, and let $\mathbf x_0$ start in $\{\mathbf x\in\Omega:\mathbf x>\mathbf x^*(A_{12})\}$, so that it converges to $\mathbf x^*(A_{12})$, which is not Lyapunov stable. With $m_0$, $\mathbf x_\varepsilon$ and $M_{B,\varepsilon}$ as in item 4, the two estimates hold uniformly on $[0,T]$ and on $[t_0,T]$, respectively, for all $0 < t_0 < T$. The first one does not hold uniformly on $[0,\infty)$.

## Depends on

- [Reduced mating and blood-meal mosquito model](reduced-mating-and-blood-meal-mosquito-model.md)
- [Full mating and blood-meal mosquito model](full-mating-and-blood-meal-mosquito-model.md)
- [Equilibria of the reduced mating and blood-meal mosquito model](equilibria-of-the-reduced-mating-and-blood-meal-mosquito-model.md)
- [Number of equilibria of the reduced mating and blood-meal mosquito model](number-of-equilibria-of-the-reduced-mating-and-blood-meal-mosquito-model.md)
- [Lyapunov stability of a point](../../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-lyapunov-stable.md)
- [Local exponential stability of a point](../../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-locally-exponentially-stable.md)

## Proof depends on

- [Tikhonov and Anosov theorems for quasi-steady-state reduction](../../../../../systems-biology/enzyme-kinetics/speed-coefficient-model-reduction/tikhonov-and-anosov-theorems-for-quasi-steady-state-reduction.md)

## Remarks

The theorem also holds if some of the rates $\mu_{A1}$, $\mu_B$, $\mu_{Q_H}$, $\mu_{Q_V}$, $\mu_{R_H}$, $\mu_{R_V}$ are $0$, with the other parameters as before: a change of the parameters, with some coordinates multiplied by positive constants, gives the same model with positive rates.

In the theorem on the page [Number of equilibria of the reduced mating and blood-meal mosquito model](number-of-equilibria-of-the-reduced-mating-and-blood-meal-mosquito-model.md) further parameters may be $0$: $\mu_{A1}$, $\mu_B$, $\mu_{Q_H}$, $\mu_{Q_V}$, $\mu_{R_H}$, $\mu_{R_V}$, $\tau_H$, $H$, $\tau_V$, $V$, $p$, $q$, $a_H$ and $a_V$, and $\omega$ may be $0$ or $1$, as long as $\mathcal R<1$ and the denominators in $\mathcal R$ are positive. The number of equilibria is then the same, since the equations for $B$, $Q_H$, $Q_V$, $R_H$ and $R_V$ still have exactly one solution and lead to the same quadratic equation. Some coordinates can then be $0$ at every equilibrium, for example $R_H$ for $p=0$. So the positivity stated there can fail, and so can the theorem above: item 3 is false in general for $p=0$.

$N^*=(\sqrt\Gamma+\sqrt\Delta)^2$ if $l=0$. This is the model without the factor $1-A/L_P$, and there is then no upper bound $L_P$ for $A$. Its equation $A^2+(\Gamma+\Delta-\rho\mathcal D)A+\Gamma\Delta=0$ has no positive root for $\rho\mathcal D<N^*$, a double one for $\rho\mathcal D=N^*$ and two for $\rho\mathcal D>N^*$, since its discriminant is $(\rho\mathcal D-\Gamma-\Delta)^2-4\Gamma\Delta$. As $\rho\mathcal D$ increases from $N^*$ to $\infty$, the smaller root $A_1$ decreases to $0$ and the larger root $A_2$ increases to $\infty$, since $A_1A_2=\Gamma\Delta$ and $A_1+A_2=\rho\mathcal D-\Gamma-\Delta$.

## Proof sketch

(outline; not compared with the source's proof)

The Allee effect comes from mating: female recruitment into the breeding pool is $\alpha AF_B$, quadratic in density at low abundance, so a sparse population cannot replace itself, while overcrowding of the aquatic stage caps growth at high abundance. Solving the linear stages ($B,Q,R$) via the nonsingular Metzler matrix of the gonotrophic cycle gives $a_HR_H+a_VR_V=f\mathcal{R}/(1-\mathcal{R})$ with $f=\theta\xi\gamma\alpha A^2/(\mu_{F_B}+\alpha A)$, which reduces equilibria to one cubic in $A$; $N^*$ is the value of $\rho\mathcal D$ at which its quadratic factor has a positive double root (a saddle–node).

Since the reduced model is cooperative on $\Omega$, its solutions in $\Omega$ keep the order $\le$. Suppose that $\rho\mathcal D > N^*$. There are a state $\mathbf y \in \Omega$, smaller than $\mathbf x^*(A_1)$ in every coordinate, at which every component of the right-hand side is negative, and a state $\mathbf z \in \Omega$ between $\mathbf x^*(A_1)$ and $\mathbf x^*(A_2)$ at which every component is positive. The solution that starts at $\mathbf y$ decreases to $\mathbf 0$, and the one that starts at $\mathbf z$ increases to $\mathbf x^*(A_2)$. By comparison, every solution that starts in $[\mathbf 0, \mathbf y]$ converges to $\mathbf 0$, and every solution that starts in $[\mathbf z, \mathbf x^*(A_2)]$ converges to $\mathbf x^*(A_2)$. A check of the faces of the order intervals extends convergence to their boundaries.

The Tikhonov singular-perturbation theorem, upgraded to infinite time intervals for initial data in basins of locally exponentially stable equilibria, transfers the picture to the full model.

## Sources

- J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, "A vector Allee effect in mosquito dynamics", Discrete and Continuous Dynamical Systems - B 30 (2025), 4162–4184, <https://doi.org/10.3934/dcdsb.2025079>; numbering as in arXiv:2411.06551: Section 2.1 (asymptotic reduction), Lemma 3.1, Theorems 3.1–3.4, Corollary 3.1 and Theorem 4.1.

Item 5, the local exponential stability in item 4 and the remark on death rates equal to $0$ are derived here.
