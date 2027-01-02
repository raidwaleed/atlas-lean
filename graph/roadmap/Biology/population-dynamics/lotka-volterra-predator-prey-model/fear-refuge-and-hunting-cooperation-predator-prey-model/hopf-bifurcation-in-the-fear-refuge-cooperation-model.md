# Hopf bifurcation in the fear–refuge–cooperation predator–prey model

Consider the model of [Equilibria and local stability of the fear–refuge–cooperation predator–prey model](equilibria-and-permanence-of-the-fear-refuge-cooperation-model.md) and fix all of its parameters except $r_0$. Let $r_0^c>0$, and for every $r_0$ near $r_0^c$ let $E^*(r_0)=(N^*,P^*)$ be an equilibrium with $N^*>0$ and $0<P^*<1/m$ that depends continuously on $r_0$. Write $A_1(r_0)=-\operatorname{tr}J$ and $A_2(r_0)=\det J$ for the Jacobian $J$ at $E^*(r_0)$. Suppose that

$$A_1(r_0^c)=0,\qquad A_2(r_0^c)>0,\qquad \frac{dA_1}{dr_0}(r_0^c)\ne0.$$

Then for every $\eta>0$ there are a value $r_0$ with $|r_0-r_0^c|<\eta$ and a nonconstant periodic solution of the model with this $r_0$ that stays within $\eta$ of $E^*(r_0^c)$ and has a period within $\eta$ of $2\pi/\sqrt{A_2(r_0^c)}$.

If the [first Lyapunov coefficient](../../../../Dynamics/smooth-dynamics/bifurcations-and-chaotic-attractors/planar-hopf-normal-form-and-first-lyapunov-coefficient.md) at $E^*(r_0^c)$ is not $0$, its sign decides whether the bifurcation is supercritical (negative) or subcritical (positive).

## Depends on

- [Equilibria and local stability of the fear–refuge–cooperation predator–prey model](equilibria-and-permanence-of-the-fear-refuge-cooperation-model.md)

## Proof depends on

- [Hopf bifurcation on ℝ³](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/hopf-bifurcation-fin-three/hopf-bifurcation-fin-three.md)

## Proof sketch

For $r_0$ near $r_0^c$ the roots of the characteristic equation $\xi^2+A_1\xi+A_2=0$ at $E^*(r_0)$ have the real part $-A_1/2$, which is $0$ at $r_0^c$ and has a nonzero derivative there. Add the equation $\dot z=-z$ to the model. The characteristic polynomial at the equilibrium $(E^*(r_0),0)$ is $(\xi^2+A_1\xi+A_2)(\xi+1)=\xi^3+\Psi_1\xi^2+\Psi_2\xi+\Psi_3$ with $\Psi_1=1+A_1$, $\Psi_2=A_1+A_2$ and $\Psi_3=A_2$. The function $\Psi_1\Psi_2-\Psi_3=A_1(1+A_1+A_2)$ is $0$ at $r_0^c$ and has the derivative $(1+A_2)\,dA_1/dr_0\ne0$ there. The right sides are smooth near the equilibrium, so [Hopf bifurcation on ℝ³](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/hopf-bifurcation-fin-three/hopf-bifurcation-fin-three.md) applies. A periodic solution of the enlarged system has $z=0$.

## Sources

- Mondal B, Roy S, Ghosh U, Tiwari PK, "A systematic study of autonomous and nonautonomous predator-prey models for the combined effects of fear, refuge, cooperation and harvesting" (2022), model (1) and Theorem 2 (autonomous model), <https://doi.org/10.1140/epjp/s13360-022-02915-0>, PMCID PMC9217126.
