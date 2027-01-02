# Stability of the trivial steady state of the stem cell–growth factor delay model

Let $\delta,\mu,k,\gamma,\tau$ and the functions $g$, $f$ and $\beta$ be admissible parameters of the stem cell–growth factor delay model. Write $g'(0)$ for the right derivative of $g$ at $0$, $\beta_0=\beta(0,f(0)/k)$ and $E_0=f(0)/k$, so that $(0,0,E_0)$ is the trivial steady state. For a solution $(Q,M,E)$ put

$$
d(t)=|Q(t)|+|M(t)|+|E(t)-E_0|\quad(t\ge-\tau),\qquad d_0=\max_{-\tau\le t\le0}d(t).
$$

1. If $\delta+g'(0)>(2e^{-\gamma\tau}-1)\beta_0$, then the trivial steady state is locally asymptotically stable: for every $\varepsilon>0$ there is $\eta>0$ such that every solution with $d_0<\eta$ satisfies $d(t)<\varepsilon$ for all $t\ge0$, and there is $\eta_0>0$ such that every solution with $d_0<\eta_0$ satisfies $d(t)\to0$ as $t\to\infty$.
2. If $\delta+g'(0)<(2e^{-\gamma\tau}-1)\beta_0$, then the trivial steady state is unstable: there is $\varepsilon>0$ such that for every $\eta>0$ some solution with $d_0<\eta$ satisfies $d(t)\ge\varepsilon$ for some $t\ge0$.

## Remarks

At equality the characteristic equation has a simple zero root. If $\gamma>0$, $\delta+g'(0)<\beta_0$ and the duration $\tau$ varies, the positive steady state of the page [Dependence of the positive steady state of the stem cell–growth factor delay model on the cell-cycle duration](dependence-of-the-positive-steady-state-on-the-cell-cycle-duration.md) meets the trivial one there. If instead $\delta$ varies, with $\gamma\ge0$ and $g'(0)<(2e^{-\gamma\tau}-1)\beta_0$, the positive steady state tends to the trivial one as $\delta$ increases to $(2e^{-\gamma\tau}-1)\beta_0-g'(0)$.

## Expansion

The linearization at the trivial steady state has the characteristic equation $(\lambda+\mu)(\lambda+k)\left(\lambda+A-Be^{-\lambda\tau}\right)=0$ with $A=\delta+g'(0)+\beta_0>0$ and $B=2e^{-\gamma\tau}\beta_0>0$. The first condition says $A>B$. A root of the last factor with $\operatorname{Re}\lambda\ge0$ would satisfy $A\le|\lambda+A|=B\,|e^{-\lambda\tau}|\le B$, so all roots have negative real part. The second condition says $A<B$. Then $\lambda+A-Be^{-\lambda\tau}$ is negative at $\lambda=0$ and tends to $+\infty$ as $\lambda\to+\infty$, so there is a root $\lambda>0$. For $A=B$ the last factor vanishes at $\lambda=0$ with the derivative $1+B\tau>0$, and the other two factors do not vanish there.

## Depends on

- [Solutions of the stem cell–growth factor delay model of hematopoiesis](solutions-of-the-stem-cell-growth-factor-delay-model.md)
- [Admissible parameters of the stem cell–growth factor delay model](admissible-parameters-of-the-stem-cell-growth-factor-delay-model.md)
- [Parameters with only the trivial steady state in the stem cell–growth factor delay model](parameters-with-only-the-trivial-steady-state-in-the-stem-cell-growth-factor-delay-model.md)

## Proof depends on

None.

## Sources

- M. Adimy, F. Crauste, S. Ruan, "Modelling hematopoiesis mediated by growth factors with applications to periodic hematological diseases", Section 2 (Propositions 2.1 and 2.2) and Section 3 (Proposition 3.1). <https://doi.org/10.48550/arXiv.0904.2501>
