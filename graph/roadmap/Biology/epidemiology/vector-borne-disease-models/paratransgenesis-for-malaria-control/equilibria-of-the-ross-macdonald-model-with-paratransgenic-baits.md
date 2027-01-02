# Equilibria of the Ross–Macdonald model with paratransgenic sugar baits

Let $a,b,c,m,\delta,\mu>0$, $0<p\le 1$ and $x,\gamma,\theta,\tau\ge 0$, put $q=1-p$, and let $r_{df}$, $\Lambda$ and $R_0$ be as in [Reproduction number of the Ross–Macdonald model with paratransgenic sugar baits](reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md). A triple $(i_h,i_m,r_m)$ of real numbers is called an *equilibrium* when

$$\begin{aligned}\frac{ap}{p+qx}\,bm\,i_m(1-i_h)&=\mu i_h,\\ \frac{ap}{p+qx}\,c\,e^{-\Lambda\tau}\,i_h(1-i_m-r_m)&=\delta i_m,\\ \frac{aqx}{p+qx}\,\gamma(1-i_m-r_m)&=(\delta+\theta)r_m.\end{aligned}$$

1. The disease-free state $(0,0,r_{df})$ is an equilibrium.
2. If $R_0\le 1$, it is the only equilibrium with $i_h\ge 0$.
3. If $R_0>1$, there are exactly two equilibria: the disease-free state and the endemic equilibrium $(i_h^\ast,i_m^\ast,r_m^\ast)$, with

    $$i_h^\ast=\frac{(R_0-1)\,\delta\mu\,(p+qx)^2}{(1-r_{df})\,acp\,e^{-\Lambda\tau}\,\big(abmp+\mu(p+qx)\big)},\qquad r_m^\ast=r_{df}(1-i_m^\ast),$$

    where $0<i_h^\ast<1$ and $0<i_m^\ast<1$.

See [Equilibria of the Ross–Macdonald model with paratransgenic baits and attractiveness classes](equilibria-with-paratransgenic-baits-and-attractiveness-classes.md) for humans who differ in their attractiveness to mosquitoes. See [Delay system of the Ross–Macdonald model with paratransgenic sugar baits](delay-system-with-paratransgenic-baits.md) for the equations in time. See [Stability of the disease-free state in the Ross–Macdonald model with paratransgenic baits](stability-of-the-disease-free-state-with-paratransgenic-baits.md) for the stability of the disease-free state.

## Remarks

The source's claims beyond the statement above. The source's Theorem 1 writes $r_{df}(1-i_h^\ast)$ for $r_m^\ast$, a slip: the third equation above gives $r_m=r_{df}(1-i_m)$.

If $a$, $b$, $c$ or $m$ is $0$, or if $p=0$ and $x>0$, then $R_0=0$ and the disease-free state is the only equilibrium. It is also the only equilibrium if $R_0=1$. In these cases no condition on the sign of $i_h$ is needed, which is derived here.

## Proof sketch

Put

$$A=\frac{abmp}{\mu(p+qx)},\qquad K=\frac{acp\,e^{-\Lambda\tau}(1-r_{df})}{\delta(p+qx)},$$

so that $A,K>0$ and $R_0=AK$. The third equation is equivalent to $r_m=r_{df}(1-i_m)$, and with it the first two are equivalent to $Ai_m(1-i_h)=i_h$ and $Ki_h(1-i_m)=i_m$. If $i_h=0$, then $i_m=0$. If $i_h\ne 0$, then $i_m=Ki_h/(1+Ki_h)$ and $R_0(1-i_h)=1+Ki_h$, so $i_h=(R_0-1)/(R_0+K)$, which is the number $i_h^\ast$ of the statement. It is negative if $R_0<1$, zero if $R_0=1$ and in $(0,1)$ if $R_0>1$. In the last case these values of $i_h$ and $i_m$ solve the equations, and $i_m$ lies in $(0,1)$.

## Sources

- Bhushan Kotnis, Joy Kuri, "Evaluating the usefulness of paratransgenesis for malaria control", arXiv (2013). Section 2 (model and symbols), Section 3.1 (reduced delay system, Theorem 1). <https://doi.org/10.48550/arXiv.1311.6216>. Published version: Mathematical Biosciences 277 (2016), 117–125, <https://doi.org/10.1016/j.mbs.2016.04.005>; locators above refer to the arXiv version.
