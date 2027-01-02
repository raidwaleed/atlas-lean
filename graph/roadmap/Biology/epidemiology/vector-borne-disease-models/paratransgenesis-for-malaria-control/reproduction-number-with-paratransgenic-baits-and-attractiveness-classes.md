# Reproduction number of the Ross–Macdonald model with paratransgenic baits and attractiveness classes

Let $a,b,c,m,\delta,\mu>0$, $0<p\le 1$ and $x,\gamma,\theta,\tau\ge 0$ be real numbers, and put $q=1-p$. Let the humans be divided into finitely many classes: class $i$ holds the fraction $n_i>0$ of the humans, with $\sum_in_i=1$, and its members have attractiveness $k_i>0$. The first and second moments of the attractiveness are

$$\bar k=\sum_in_ik_i,\qquad \hat k=\sum_in_ik_i^2.$$

Let $r_{df}$ be the disease-free proportion of removed mosquitoes and $\zeta$ the hazard during the incubation period,

$$r_{df}=\frac{a\gamma qx}{(p\bar k+qx)(\delta+\theta)+a\gamma qx},\qquad \zeta=\delta+\frac{a\gamma qx}{p\bar k+qx}.$$

The *basic reproduction number* of the Ross–Macdonald model with paratransgenic baits and these attractiveness classes is

$$R_0=\frac{a^2bcm\,p^2\,\hat k\,(1-r_{df})\,e^{-\zeta\tau}}{\delta\mu\,(p\bar k+qx)^2}.$$

In particular, if $k_i=1$ for every class $i$, then $\bar k=\hat k=1$, and $R_0$ is the [reproduction number with homogeneous mixing](reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md).

See [Delay system of the Ross–Macdonald model with paratransgenic baits and attractiveness classes](delay-system-with-paratransgenic-baits-and-attractiveness-classes.md), [Equilibria of the Ross–Macdonald model with paratransgenic baits and attractiveness classes](equilibria-with-paratransgenic-baits-and-attractiveness-classes.md), [Stability of the disease-free state in the Ross–Macdonald model with paratransgenic baits](stability-of-the-disease-free-state-with-paratransgenic-baits.md) and [Optimal allocation of targeted baits in the Ross–Macdonald model with attractiveness classes](optimal-allocation-of-targeted-paratransgenic-baits.md).

## Remarks

The source's claims beyond the statement above. The formulas also apply for nonnegative $a,b,c,m,\delta,\mu$ and $k_i$ and for $p=0$: $\zeta$ is defined whenever the denominator $p\bar k+qx$ is positive, and $r_{df}$ if moreover $\delta+\theta+\frac{a\gamma qx}{p\bar k+qx}>0$; only $R_0$ needs $\delta\mu>0$. If $R_0$ is defined and $a$, $b$, $c$, $m$ or $p\bar k$ is $0$, then $R_0=0$.

## Sources

- Bhushan Kotnis, Joy Kuri, "Evaluating the usefulness of paratransgenesis for malaria control", arXiv (2013). Section 3.2. <https://doi.org/10.48550/arXiv.1311.6216>. Published version: Mathematical Biosciences 277 (2016), 117–125, <https://doi.org/10.1016/j.mbs.2016.04.005>; locators above refer to the arXiv version.
