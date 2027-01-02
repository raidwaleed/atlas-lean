# Viral-load-weighted SEI model and its threshold dynamics

This page joins a model of the infection within one host to an epidemic model between hosts. The within-host model enters through one number, its value of the area under the viral load curve, and the basic reproduction number depends on it. For fixed rates between hosts, the page describes convergence to the infection-free state below the threshold and the existence of a positive equilibrium above it. It says nothing about stability at the threshold itself.

**Within the host.** Let $U^*$ be the infected-cell trajectory, integrable and positive on the infectious window $[d_1,d_2]$ with $0\le d_1 < d_2$. The model takes as the area under the viral load curve the number

$$N_h=\frac{\alpha\int_{d_1}^{d_2}U^*(s)\,ds}{y+\mu_v},$$

where $\alpha$ is the virion production rate per infected cell, $y$ is the immune clearance rate of virions and $\mu_v$ is their natural decay rate. It is the exact area for the viral load $\alpha U^*(s)/(y+\mu_v)$, at which production and loss of virions balance.

**Between hosts.** The number $N_h$ scales the transmission and the disease-induced death. The susceptible, exposed and infectious hosts $S,E,I$ follow

$$\dot S=\Lambda-\beta N_h SI-\mu S,\qquad \dot E=\beta N_h SI-(\mu+\pi+\gamma_1)E,\qquad \dot I=\pi E-(\mu+\gamma_2+dN_h)I$$

for $t\ge0$. Here $\Lambda$ is the recruitment rate, $\beta$ the transmission coefficient, $\mu$ the natural death rate, $\pi$ the progression rate, $\gamma_1,\gamma_2$ the recovery rates and $d$ the coefficient of disease-induced death. All rates and coefficients are positive. Let

$$\Omega=\{(S,E,I):S,E,I\ge0,\ S+E+I\le\Lambda/\mu\},\qquad R_0=\frac{\beta N_h\Lambda\pi}{\mu(\mu+\pi+\gamma_1)(\mu+\gamma_2+dN_h)}.$$

The number $R_0$ is the [basic reproduction number](../../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md) of the model, the spectral radius of $FV^{-1}$ for the infected compartments $(E,I)$.

**Stability.** Solutions are functions of real time that satisfy the equations at every $t\ge0$, with a two-sided derivative at zero. Stability is relative to initial values in $\Omega$. *Lyapunov stability* means that solutions that start close enough stay within any given tolerance for all $t\ge0$, and *instability* is its negation. *Local* (*global*) *asymptotic stability* also asks that the solutions that start close enough in $\Omega$ (anywhere in $\Omega$) converge to the equilibrium.

**Theorem.**

1. $N_h>0$, and a solution with positive initial values stays positive.
2. A solution that starts in $\Omega$ stays in $\Omega$. For a solution with nonnegative initial values and every $\varepsilon>0$, there is a time from which on $S+E+I\le\Lambda/\mu+\varepsilon$.
3. If $R_0<1$, then the infection-free equilibrium $(\Lambda/\mu,0,0)$ is globally asymptotically stable in $\Omega$.
4. If $R_0>1$, then the infection-free equilibrium is unstable, and there is exactly one equilibrium with positive coordinates, the *endemic equilibrium*

$$I^*=\frac{\mu(R_0-1)}{\beta N_h},\qquad E^*=\frac{(\mu+\gamma_2+dN_h)I^*}{\pi},\qquad S^*=\frac{\Lambda}{\beta N_hI^*+\mu}.$$

5. Let only $\beta$ vary, and let $\beta^*$ be the value with $R_0=1$. At $\beta^*$ the formulas of item 4 give the infection-free equilibrium. For $0<\beta<\beta^*$ the infection-free equilibrium is locally asymptotically stable and no equilibrium has positive coordinates. For $\beta>\beta^*$ close to $\beta^*$ the infection-free equilibrium is unstable, and the endemic equilibrium is locally asymptotically stable. This is the meaning of a *forward transcritical bifurcation* here.
6. The within-host quantities $\alpha,y,\mu_v,d_1,d_2,U^*$ enter the equations and $R_0$ only through $N_h$, and $R_0$ is strictly increasing in $N_h$. With all other data fixed, an increase of $y$ strictly decreases both $N_h$ and $R_0$. So does a replacement of $U^*$ by an integrable $U$ with $0 < U(s) < U^*(s)$ at every point $s$ of the window.

## Proof sketch

(outline; not compared with the source's proof)

$R_0$ is the spectral radius of $FV^{-1}$ for the infected compartments $(E,I)$. Global stability for $R_0<1$ follows from the Castillo-Chavez–Feng–Huang criterion. The susceptible subsystem $\dot S=\Lambda-\mu S$ has a globally stable equilibrium, and the infected part can be written as $AY-\widehat G(X,Y)$ with $\widehat G\ge0$ on $\Omega$ and $A$ a Metzler matrix. The direction of the bifurcation follows from the Castillo-Chavez–Song centre-manifold coefficients with $\beta$ as the bifurcation parameter: $a<0$, $b>0$.

## Remarks

**A weaker condition on $U^*$.** Items 1 to 5, and the first two sentences of item 6, depend on $U^*$ only through $N_h$. So they also hold when $U^*$ is integrable with $\int_{d_1}^{d_2}U^*(s)\,ds>0$, for instance when $U^*\ge0$ is $0$ at some points of the window but positive on a set of positive measure: a constant trajectory equal to the mean of $U^*$ over the window is positive and gives the same $N_h$. For the same reason $N_h$ and $R_0$ strictly decrease, with all other data fixed, when $U^*$ is replaced by an integrable function on the same window with a smaller positive integral.

**Faster immune clearance.** Hold the window and all data other than the clearance rate and $U^*$ fixed. Within-host parameters act on the population scale only through $N_h$: faster immune clearance of infected cells or virions lowers $N_h$, and with it $R_0$, if $U^*$ becomes smaller at every point of the window, and for virions also if $U^*$ stays the same. This is item 6. Without such a condition on $U^*$ it can fail, since faster clearance can delay the infection into the window.

The source's claims beyond the statement above (not read; unverified).

- In simulations, faster immune clearance of infected cells also lowers $N_h$ and $R_0$.
- For $R_0>1$ the endemic equilibrium is locally asymptotically stable under a further condition of Routh–Hurwitz type.

## Sources

- Bishal Chhetri and Krishna Kiran Vamsi Dasu, "Stability and bifurcation analysis of a nested multi-scale model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024), 20240006, <https://doi.org/10.1515/cmb-2024-0006>. Preprint version: arXiv:2108.12150 (2021), Section 2 (Eqs. (2.17)–(2.20)), Lemmas 1–2, stability and global-stability theorems (Theorem 2.5 in the paper's numbering) and the transcritical bifurcation analysis, <https://doi.org/10.48550/arXiv.2108.12150> (not read; unverified).
