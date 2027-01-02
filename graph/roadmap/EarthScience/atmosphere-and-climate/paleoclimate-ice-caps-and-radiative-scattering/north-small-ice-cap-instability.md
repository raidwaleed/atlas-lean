# North small ice-cap instability

In the [one-dimensional diffusive Budyko–Sellers energy-balance model](../budyko-sellers-energy-balance/one-dimensional-diffusive-budyko-sellers-ebm.md) with a step ice albedo, and under the assumptions below, every equilibrium polar cap smaller than a finite critical size is linearly unstable. So no continuous family of stable equilibria leads from a finite cap to the ice-free state.

Let $x=\sin(\text{latitude})\in[0,1]$ and assume hemispheric symmetry. Let $A,B>0$ be the outgoing-radiation coefficients, $D>0$ the constant diffusivity, $Q>0$ the solar constant divided by four, and $S(x)>0$ a smooth even normalized insolation distribution that does not increase on $[0,1]$. Let the ice-edge temperature $T_s$ satisfy $T_s+A/B>0$. Choose co-albedos $0<a_1<a_0\le1$ and, for an ice edge $x_s\in(0,1)$, set $a(x;x_s)=a_0$ for $x<x_s$ and $a(x;x_s)=a_1$ for $x>x_s$. Steady states with ice edge $x_s$ satisfy

$$
-\frac{d}{dx}\Big(D(1-x^2)\frac{dT}{dx}\Big)+A+BT=QS(x)a(x;x_s),\qquad T(x_s)=T_s,
$$

with $T$ bounded at $x=1$ and $T'(0)=0$. Let $\mathcal{G}$ be the inverse of $B-\frac{d}{dx}D(1-x^2)\frac{d}{dx}$ under these boundary conditions; it is positivity preserving. The value of $Q$ at equilibrium, as a function of the ice-edge position, is

$$
Q(x_s)=\frac{T_s+A/B}{\big(\mathcal{G}[S\,a(\cdot;x_s)]\big)(x_s)}.
$$

It is positive. Since $S\,a(\cdot;x_s)$ does not increase from the equator to the pole and drops at $x_s$, $T'<0$ on $(0,1)$, so the region with $T<T_s$ is the polar cap $x>x_s$.

1. (Small ice-cap instability.) There is $x_0\in(0,1)$, depending on $D/B$, $S$, $a_0$ and $a_1$, such that $dQ/dx_s<0$ on $(x_0,1)$; in particular $Q$ is strictly decreasing there. By the slope-stability theorem, an equilibrium with $dQ/dx_s<0$ is unstable. Hence every equilibrium with ice edge in $(x_0,1)$ is unstable.

2. (Discontinuous transitions.) Let $Q(1)=(T_s+A/B)/\big(a_0(\mathcal{G}S)(1)\big)$, the limit of $Q(x_s)$ as $x_s\to1$. Assume in addition that there are $0<x_1<x_c<1$ such that $dQ/dx_s>0$ on $(x_1,x_c)$ and $dQ/dx_s<0$ on $(x_c,1)$. Then the equilibria with ice edge in $(x_1,x_c)$ form a stable branch. It ends at the local maximum $Q_c=Q(x_c)$, where the leading eigenvalue is zero and where it meets the unstable branch with ice edge in $(x_c,1)$, and $Q_c>Q(1)$. The ice-free equilibrium, with co-albedo $a_0$ everywhere and $T\ge T_s$, exists for $Q\ge Q(1)$; at $Q=Q(1)$ its polar temperature is $T_s$. In a quasistatic description, in which the climate follows a stable equilibrium as long as there is one nearby and then goes over to the other branch, a slowly warming climate on the stable branch jumps to the ice-free state when $Q$ increases through $Q_c$.

    Assume moreover that $Q$ takes values below $Q(1)$ on $(x_1,x_c)$. Then for $Q(1)<Q<Q_c$ there are both an ice-free equilibrium and exactly one equilibrium of the stable branch, and at $Q=Q(1)$ the stable branch has a cap of finite size, to which the climate jumps when $Q$ decreases through $Q(1)$. This is a hysteresis loop of width $Q_c-Q(1)>0$.

## Remarks

Parts of the two items hold under weaker assumptions. The reasons are derived here.

- (Coefficients.) Under the other assumptions, the items hold for every real $A$ with $T_s+A/B>0$, and for all co-albedos $0< a_1< a_0$, also when $a_0>1$. For a shift of the temperature scale by a constant $c$, which replaces $T,T_s,A$ by $T+c,T_s+c,A-Bc$, changes neither the equation nor $T_s+A/B$, and $A-Bc>0$ for a suitable $c$. Replacing $Q,a_0,a_1$ by $a_0Q,1,a_1/a_0$ does not change $Q\,a(x;x_s)$.

- (Evenness.) The items hold for every $S>0$ that is smooth on $[0,1]$ and does not increase there, also when its even extension is not smooth at $x=0$: the equation, the boundary conditions and the linearized problem for symmetric perturbations use $S$ only on $[0,1]$.

- (Insolation in both items.) The items hold for every smooth $S>0$ on $[0,1]$ for which $\mathcal{G}S$ does not increase on $[0,1]$, also when $S$ itself increases on a part of $[0,1]$. For $\mathcal{G}[S\,a(\cdot;x_s)]$ is $a_0\,\mathcal{G}S$ minus a positive multiple of an increasing function on $[0,x_s]$, and $a_1\,\mathcal{G}S$ plus a positive multiple of a decreasing function on $[x_s,1]$, so that again $T'<0$ on $(0,1)$.

- (Any insolation in item 2.) Let $S>0$ be any smooth function on $[0,1]$, and let $x_1$ and $x_c$ be as in item 2. Suppose that, for each ice edge $x_s\in(x_1,x_c]$, the equilibrium temperature takes the value $T_s$ on $[0,1]$ only at $x_s$, and that $T'(x_s)<0$. Then the equilibria with ice edge in $(x_1,x_c)$ still form a stable branch, which ends at $Q_c>Q(1)$, where the leading eigenvalue is zero and where it meets an unstable branch, and the climate still jumps to the ice-free state when $Q$ increases through $Q_c$. The ice-free equilibrium exists exactly for $Q\ge Q_f=(T_s+A/B)/\big(a_0\min_{[0,1]}\mathcal{G}S\big)$, and $Q(1)\le Q_f\le Q_c$. If $\mathcal{G}S$ has its least value at the pole, then $Q_f=Q(1)$, and if also $Q$ takes values below $Q(1)$ on $(x_1,x_c)$, the whole second part of item 2 holds.

- (Insolation in item 1.) For every smooth $S>0$ on $[0,1]$, also when $S$ increases on a part of $[0,1]$, there is $x_0\in(0,1)$ such that $dQ/dx_s<0$ on $(x_0,1)$: as $x_s\to1$, the derivative of the denominator of $Q(x_s)$ tends to $+\infty$ like a positive multiple of $\ln(1/(1-x_s))$. After enlarging $x_0$, every equilibrium with ice edge $x_s\in(x_0,1)$ for which $T<T_s$ holds exactly on $(x_s,1]$ is linearly unstable.

- (Small diffusivity in item 2.) Let $S>0$ be smooth on $[0,1]$ with $S(r)>S(s)$ for some $r< s$ in $(0,1)$. This is so for every $S$ that does not increase and is not constant. When $D/B$ is small enough, depending on $S$, $a_0$ and $a_1$, the function $Q$ has a branch with $dQ/dx_s>0$. For each fixed $x_s\in(0,1)$, $Q(x_s)$ tends to $2(A+BT_s)/\big((a_0+a_1)S(x_s)\big)$ as $D\to0$ with the other constants fixed, and this limit is larger at $s$ than at $r$.

- (Jumps in item 2.) For $Q>Q_c$ no equilibrium with a smaller polar cap than $x>x_c$ is left, because $Q_c$ is the largest value of $Q(x_s)$ on $(x_1,1)$. Values of $Q$ below $Q(1)$ on the stable branch are needed for the jump back to this branch at $Q=Q(1)$, and so for a hysteresis loop between this branch and the ice-free state. If $x_c$ is only the largest local maximum point of $Q$ in $(0,1)$, then, for every smooth $S>0$, $Q$ is still strictly decreasing on $(x_c,1)$, and $Q(x_c)>Q(1)$. If moreover the equilibrium temperature with ice edge $x_c$ takes the value $T_s$ only at $x_c$, with $T'(x_c)<0$, the climate still jumps from this cap to the ice-free state when $Q$ increases through $Q(x_c)$.

- (Jump back to another cap.) Suppose that $\mathcal{G}S$ does not increase on $[0,1]$, for instance because $S$ does not, and that $Q(x_s)<Q(1)$ for some $x_s\in(0,1)$, not necessarily in $(x_1,x_c)$. Let $r<1$ be the supremum of these $x_s$, and let $Q_m$ be the largest value of $Q(x_s)$ on $[r,1)$. The jumps are read here as follows: when $Q$ decreases, the temperature falls to the largest steady state that is nowhere above the present one, and when $Q$ increases, it rises to the least steady state that is nowhere below it. When $Q$ decreases through $Q(1)$, the climate still jumps from the ice-free state to a cap of finite size, whose ice edge tends to $r$ as $Q\to Q(1)$ from below. If $Q$ increases again from a value close enough to $Q(1)$, the climate returns to the ice-free state when $Q$ increases through $Q_m$. This is a hysteresis loop of width $Q_m-Q(1)>0$. When $Q$ takes values below $Q(1)$ on $(x_1,x_c)$, then $r$ lies in $(x_1,x_c)$ and $Q_m=Q_c$, as in item 2.

## Depends on

- [One-dimensional diffusive Budyko–Sellers energy-balance model](../budyko-sellers-energy-balance/one-dimensional-diffusive-budyko-sellers-ebm.md)
- [Cahalan–North slope-stability theorem for diffusive energy-balance models](../budyko-sellers-energy-balance/cahalan-north-slope-stability-theorem.md)

## Proof depends on

- [One-dimensional diffusive Budyko–Sellers energy-balance model](../budyko-sellers-energy-balance/one-dimensional-diffusive-budyko-sellers-ebm.md)
- [Cahalan–North slope-stability theorem for diffusive energy-balance models](../budyko-sellers-energy-balance/cahalan-north-slope-stability-theorem.md)

## Sources

- G. R. North, The small ice cap instability in diffusive climate models, *Journal of the Atmospheric Sciences* 41 (1984), no. 23, pp. 3390-3395, [DOI:10.1175/1520-0469(1984)041<3390:tsicii>2.0.co;2](https://doi.org/10.1175/1520-0469(1984)041<3390:tsicii>2.0.co;2), at the abstract and the sections that solve the model through the influence function of a point heat sink, for item 1, and the discussion of the resulting jumps between ice-free and finite-cap states, for item 2 (not read; unverified).
