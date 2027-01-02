# Stability of the disease-free state in the Ross–Macdonald model with paratransgenic baits

Let $a,b,c,m,\delta,\mu>0$, $0<p\le 1$ and $x,\gamma,\theta,\tau\ge 0$, and let finitely many classes $i$ of humans have fractions $n_i>0$ with $\sum_in_i=1$ and attractiveness $k_i>0$. Let $R_0$ and $r_{df}$ be the [basic reproduction number and the disease-free proportion of removed mosquitoes](reproduction-number-with-paratransgenic-baits-and-attractiveness-classes.md) of the model with these classes, and let $E_0$ be the disease-free state, with $i_{h,i}=0$ for every class $i$, $i_m=0$ and $r_m=r_{df}$. For a solution of the [delay system with attractiveness classes](delay-system-with-paratransgenic-baits-and-attractiveness-classes.md) let $d(t)$ be the maximum of $|i_{h,i}(t)|$ over all classes $i$, $|i_m(t)|$ and $|r_m(t)-r_{df}|$, and let $d_0$ be the maximum of $d(t)$ over $-\tau\le t\le 0$.

1. If $R_0<1$, then $E_0$ is locally asymptotically stable: for every $\varepsilon>0$ there is $\eta>0$ such that every solution with $d_0<\eta$ satisfies $d(t)<\varepsilon$ for all $t\ge 0$, and there is $\eta_0>0$ such that every solution with $d_0<\eta_0$ satisfies $d(t)\to 0$ as $t\to\infty$.
2. If $R_0=1$, then $E_0$ is stable for solutions with a nonnegative history: for every $\varepsilon>0$ there is $\eta>0$ such that every solution with $d_0<\eta$ and with $i_{h,i}(t)\ge 0$ for every class $i$ and $i_m(t)\ge 0$ for $-\tau\le t\le 0$ satisfies $d(t)<\varepsilon$ for all $t\ge 0$.
3. If $R_0>1$, then $E_0$ is unstable: there is $\varepsilon>0$ such that for every $\eta>0$ some solution with $d_0<\eta$ satisfies $d(t)\ge\varepsilon$ for some $t\ge 0$. The history of this solution can be chosen such that, for $-\tau\le t\le 0$, its values are proportions: $0\le i_{h,i}(t)\le 1$ for every class $i$, $i_m(t),r_m(t)\ge 0$ and $i_m(t)+r_m(t)\le 1$.

In particular, for a single class with attractiveness $1$, these are statements on the [delay system with homogeneous mixing](delay-system-with-paratransgenic-baits.md) and its [reproduction number](reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md).

## Remarks

The source's claims beyond the statement above. Items 1 to 3 also hold if some or all $k_i$ are $0$ and $p\bar k+qx>0$: in a class with $k_i=0$ the proportion of infected humans solves $i_{h,i}'=-\mu i_{h,i}$ and does not enter the other equations.

If $a$, $b$, $c$, $m$ or $p\bar k$ is $0$ and $p\bar k+qx>0$, then $R_0=0$ and item 1 holds as well.

## Proof sketch

Put $q=1-p$, $\bar k=\sum_in_ik_i$ and $\zeta=\delta+h$, where

$$h=\frac{a\gamma qx}{p\bar k+qx},\qquad K=\delta+\theta+h,\qquad \beta_i=\frac{abmp\,k_i}{p\bar k+qx},\qquad \sigma=\frac{acp}{p\bar k+qx}\,e^{-\zeta\tau},$$

and let $\ell$ be the number of classes. Then $r_{df}=h/K$ and $1-r_{df}=(\delta+\theta)/K>0$. Put $W=1-i_m-r_m$ and $J=\sum_jn_jk_j\,i_{h,j}$. The delay system reads

$$i_{h,i}'=\beta_i\,i_m\,(1-i_{h,i})-\mu\,i_{h,i},\qquad i_m'(t)=\sigma\,J(t-\tau)\,W(t-\tau)-\delta\,i_m(t),\qquad r_m'=hW-(\delta+\theta)r_m ,$$

and $\sigma(1-r_{df})\sum_jn_jk_j\beta_j=R_0\,\mu\delta$.

*Characteristic equation.* The characteristic equation of the linearization at $E_0$ is

$$(\lambda+\mu)^{\ell-1}\,(\lambda+K)\,\big((\lambda+\mu)(\lambda+\delta)-R_0\,\mu\delta\,e^{-\lambda\tau}\big)=0 .$$

If $\operatorname{Re}\lambda\ge 0$, then $|(\lambda+\mu)(\lambda+\delta)|\ge\mu\delta\ge|\mu\delta e^{-\lambda\tau}|$, and the first inequality is strict for $\lambda\ne 0$. So for $R_0<1$ all roots have negative real part, which gives item 1. For $R_0=1$ the number $0$ is a simple root, since the last factor has the derivative $\mu+\delta+\mu\delta\tau>0$ there, and all other roots have negative real part. For $R_0>1$ the last factor is negative at $\lambda=0$ and tends to infinity as $\lambda\to\infty$, so there is a root $\lambda>0$.

*Item 2.* Let $R_0=1$ and let the history satisfy $i_{h,i},i_m\ge 0$ and $d_0<(1-r_{df})/2$. Let $[0,T)$ be the largest interval on which $d(t)<(1-r_{df})/2$. On $[-\tau,T)$ one has $W\ge(1-r_{df})-2d>0$ and $1-i_{h,i}>0$. So the terms $\beta_i(1-i_{h,i})\,i_m$ and $\sigma J(t-\tau)W(t-\tau)$ are nonnegative as long as the infected proportions are, and $i_{h,i},i_m\ge 0$ on $[0,T)$. Put $w=r_m-r_{df}$. Since $h=Kr_{df}$,

$$w'=-Kw-h\,i_m,\qquad i_m'\ge-\delta\,i_m,\qquad (i_m+w)'\ge-K(i_m+w)+\theta\,i_m\ge-K(i_m+w),$$

where $K-\delta-h=\theta$ was used. So $i_m+w\ge-d_0e^{-Kt}$, and $W=(1-r_{df})-(i_m+w)$ satisfies $W(t)\le(1-r_{df})+\rho(t)$ with $\rho(t)=d_0e^{-Kt}$ for $t\ge 0$ and $\rho(t)=d_0$ for $-\tau\le t\le 0$. Therefore

$$i_{h,i}'\le\beta_i\,i_m-\mu\,i_{h,i},\qquad i_m'(t)\le\sigma\,J(t-\tau)\big(1-r_{df}+\rho(t-\tau)\big)-\delta\,i_m(t).$$

For $\rho=0$ and with equality this is the critical linear delay system. It has the constant positive solution $i_{h,i}=e_i$, $i_m=1$ with $e_i=\beta_i/\mu$, the eigenvector for the root $0$: for $R_0=1$ one has $\sigma(1-r_{df})\sum_jn_jk_je_j=\delta$. Let $Y_0$ be greater than $i_m(t)$ and all $i_{h,i}(t)/e_i$ for $-\tau\le t\le 0$, and put

$$Y(t)=Y_0\exp\Big(\frac{\delta}{1-r_{df}}\int_0^t\rho(s-\tau)\,ds\Big)\quad(t\ge 0),\qquad Y(t)=Y_0\quad(t\le 0).$$

Then $i_m<Y$ and $i_{h,i}<e_iY$ on $[0,T)$. Otherwise let $t_1$ be the first time at which one of these inequalities fails. On $[0,t_1]$ the function $Y$ is nondecreasing, so $J(t-\tau)\le\sum_jn_jk_je_j\,Y(t)$ and

$$(i_{h,i}-e_iY)'\le-\mu\,(i_{h,i}-e_iY),\qquad (i_m-Y)'\le\delta\Big(1+\frac{\rho(t-\tau)}{1-r_{df}}\Big)Y-\delta\,i_m-Y'=-\delta\,(i_m-Y).$$

Both differences are negative at $0$, so they are negative at $t_1$, a contradiction. The integral is at most $d_0(\tau+1/K)$, and $Y_0$ can be taken arbitrarily close to a number that is at most $d_0\max\{1,\max_i 1/e_i\}$, the maximum over the classes with $k_i>0$. So $i_m$ and all $i_{h,i}$ are bounded by a constant times $d_0$, and $|w|\le d_0+r_{df}\sup i_m$ by the equation for $w$. Together $d(t)\le Cd_0$ on $[0,T)$, where $C\ge 1$ depends only on the parameters. If $Cd_0<\min\{\varepsilon,(1-r_{df})/2\}$, then $T=\infty$ by continuity, and $d(t)<\varepsilon$ for all $t\ge 0$.

*Item 3.* Let $R_0>1$ and let $\lambda>0$ be a root of the last factor. An eigenvector for it has the positive components $\beta_i/(\lambda+\mu)$ for $i_{h,i}$ and $1$ for $i_m$, and the component $-h/(\lambda+K)$ for $r_m$, which is $0$ if $r_{df}=0$. So $E_0$ plus a small positive multiple of the eigenvector times $e^{\lambda t}$ is a history of proportions in which $i_{h,i}$ and $i_m$ are positive. The solution with this history exists for all $t\ge 0$: for $\tau>0$, on each interval of length $\tau$, once the previous one is known, $i_m$ solves a linear equation, and then each $i_{h,i}$ and $r_m$ solve linear equations; for $\tau=0$ the set of proportions is not left. Choose $\varepsilon<(1-r_{df})/2$ so small that $R_0(1-\varepsilon)\big(1-2\varepsilon/(1-r_{df})\big)>1$, let the multiple above be so small that $d_0<\varepsilon$, and suppose that $d(t)<\varepsilon$ for all $t\ge 0$. Then $i_{h,i},i_m\ge 0$ as in item 2, and

$$i_{h,i}'\ge\beta_i(1-\varepsilon)\,i_m-\mu\,i_{h,i},\qquad i_m'(t)\ge\sigma\,(1-r_{df}-2\varepsilon)\,J(t-\tau)-\delta\,i_m(t).$$

With equality these are linear equations with nonnegative interaction terms. They have the solution $e^{yt}$ times the vector with $i_{h,i}=(1-\varepsilon)\beta_i/(y+\mu)$ and $i_m=1$, where $y>0$ is a root of $(y+\mu)(y+\delta)=R'\mu\delta e^{-y\tau}$ with $R'=R_0(1-\varepsilon)\big(1-2\varepsilon/(1-r_{df})\big)>1$. A small positive multiple of it lies below the history, so it stays below $i_{h,i}$ and $i_m$, since the coefficients that couple the equations are nonnegative. They are then unbounded, a contradiction. So $d(t)\ge\varepsilon$ for some $t\ge 0$, and $\varepsilon$ does not depend on the history.

## Expansion

Check with the source in which sense its Theorems 1 and 2 speak of stability for $R_0=1$ and for which solutions.

## Depends on

- [Delay system of the Ross–Macdonald model with paratransgenic baits and attractiveness classes](delay-system-with-paratransgenic-baits-and-attractiveness-classes.md) for the solutions
- [Reproduction number of the Ross–Macdonald model with paratransgenic baits and attractiveness classes](reproduction-number-with-paratransgenic-baits-and-attractiveness-classes.md) for $R_0$ and $r_{df}$

## Proof depends on

- [Equilibria of the Ross–Macdonald model with paratransgenic baits and attractiveness classes](equilibria-with-paratransgenic-baits-and-attractiveness-classes.md) for the disease-free state as a constant solution

## Sources

- Bhushan Kotnis, Joy Kuri, "Evaluating the usefulness of paratransgenesis for malaria control", arXiv (2013). Section 3.1 (Theorem 1), Section 3.2 (Theorem 2). <https://doi.org/10.48550/arXiv.1311.6216>. Published version: Mathematical Biosciences 277 (2016), 117–125, <https://doi.org/10.1016/j.mbs.2016.04.005>; locators above refer to the arXiv version.

Nonnegative histories are chosen in item 2, since the variables of the model are proportions. The statement of item 2 for these histories, the histories of proportions in item 3 and the arguments for these two items are derived here.
