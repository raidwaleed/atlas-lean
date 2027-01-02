# Dispersion relation for age-structured fronts

This page concerns travelling fronts of an age-structured model of motile, dividing cells. It asks which condition links the speed of a front to the decay rate of its low-density leading edge.

**Setting.** Let $u(a,x,t)$ be the density of motile cells of age $a$ (time since last division) at $x\in\mathbb R$, with total density $P=\int_0^\infty u\,da$. Cells age at unit rate, diffuse with coefficient $\kappa>0$, die at rate $\mu(a,P)\ge0$ and divide at rate $\beta(a,P)\ge0$, each division producing two newborn cells:

$$\partial_tu+\partial_au=\kappa\,\partial_x^2u-\big[\mu(a,P)+\beta(a,P)\big]u,\qquad u(0,x,t)=2\int_0^\infty\beta(a,P)\,u(a,x,t)\,da .$$

A travelling front $u=\phi(a,x-ct)$ moves at constant speed $c>0$. Its leading edge is the region where $P\to0$, so the rates there take their low-density values $\mu(a,0)$ and $\beta(a,0)$. At the leading edge, $\lambda>0$ is the spatial decay rate of the front and $A(a)$ is its age profile.

**Theorem.** Travelling fronts $u=\phi(a,x-ct)$ with leading edge $\phi\sim A(a)e^{-\lambda(x-ct)}$, $\lambda>0$, have age profile $A(a)=A(0)\exp\big(-\int_0^a(c\lambda-\kappa\lambda^2+\mu(s,0)+\beta(s,0))\,ds\big)$ and must satisfy $1=2\int_0^\infty\beta(a,0)\exp\Big[-\int_0^a\big(c\lambda-\kappa\lambda^2+\mu(s,0)+\beta(s,0)\big)\,ds\Big]da$.

**Least speeds.** The minimal wave speed $c_{\min}$ is the least $c>0$ for which some $\lambda>0$ satisfies this relation. Write $c_{\mathrm{lin}}$ for the speed obtained by linearizing the source's moment system about extinction. Gamma-type division rates encode a maturation delay; constant rates recover memoryless proliferation. In each case below, the relation depends on $c$ and $\lambda$ only through $c\lambda-\kappa\lambda^2$ and holds for exactly one value $r_0$ of this quantity, the low-density growth rate. If $r_0>0$, then

$$c_{\min}=\min_{\lambda>0}\Big(\kappa\lambda+\frac{r_0}{\lambda}\Big)=2\sqrt{\kappa r_0}.$$

If $r_0\le0$, every $c>0$ has such a $\lambda$, and there is no least speed.

- [Constant death rate](invasion-speed-with-constant-death-rate.md): $r_0=\beta-\mu$. For $\beta>\mu$, $c_{\min}=c_{\mathrm{lin}}=2\sqrt{\kappa(\beta-\mu)}$, the Fisher–KPP speed (the source's (5.13)).
- [Death rate proportional to density](invasion-speed-with-density-dependent-death-rate.md): $r_0=\beta$, so $c_{\min}=c_{\mathrm{lin}}=2\sqrt{\kappa\beta}$ ((5.15)).
- [Maturation delay](invasion-speeds-under-a-maturation-delay.md): $r_0>0$ exactly when $\beta>\alpha^2\log2$, and then $r_0<\sqrt{2\beta}-\alpha$.

These speeds compare exponential leading edges only. They do not show that a front with speed $c_{\min}$ exists or that the population spreads at that speed.

## Proof outline

At the leading edge $P\to0$, so the system linearizes. The exponential ansatz turns the transport equation into a linear ODE in age, and the renewal condition becomes the dispersion relation. For age-independent rates the exponential in the relation integrates explicitly and leaves a quadratic in $\lambda$. If the low-density growth rate is positive, this quadratic has real positive roots exactly when $c$ is at least twice the square root of $\kappa$ times that rate. For the maturation delay the source solves the relation numerically.

## Remarks

The source's claims beyond the statement above. The source is an unrefereed preprint, and these claims are not derived here.

- With a constant death rate, the population invades exactly when $\beta>\mu$ (Section 5).
- Under the maturation delay, linearizing the moment system gives $c_{\mathrm{lin}}=2\sqrt{\kappa(\sqrt{2\beta}-\alpha)}$ ((5.18)), and invasion requires $2\beta>\alpha^2$ (Section 5).
- Under the maturation delay, the source finds numerically that $c_{\min}<c_{\mathrm{lin}}$, so the moment-closure speed overestimates the invasion speed (Section 5). If (5.18) holds, this inequality also follows from the bound on $r_0$ above.

Young cells dominate the leading edge and have little division potential under a maturation delay, whereas the moment closure assumes that all ages decay uniformly. This is offered as the reason for the gap between the two speeds; it is not derived here either.

## Depends on

None.

## Proof depends on

None.

## Sources

- Stéphanie M. C. Abo, Ruth E. Baker, "Survival and invasion dynamics in cell populations: an analytical framework for threshold behaviour in nonlinear age-structured models", arXiv:2511.17279 (2025; numbering as in v2; an unrefereed preprint, no published version found), model (2.2)–(2.3), Section 5.2, Eqs. (5.6)–(5.9), <https://doi.org/10.48550/arXiv.2511.17279>.
