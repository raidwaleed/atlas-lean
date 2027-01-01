# Reproduction number of the Ross–Macdonald model with paratransgenic sugar baits

Let $a,b,c,m,\delta,\mu>0$, $0<p\le 1$ and $x,\gamma,\theta,\tau\ge 0$ be real numbers, and put $q=1-p$. Let

$$r_{df}=\frac{a\gamma qx}{(p+qx)(\delta+\theta)+a\gamma qx},\qquad \Lambda=\delta+\frac{a\gamma qx}{p+qx}.$$

The *basic reproduction number* of the Ross–Macdonald model with paratransgenic sugar baits is

$$R_0=\frac{a^2bcm\,p^2\,(1-r_{df})\,e^{-\Lambda\tau}}{\delta\mu\,(p+qx)^2}.$$

In particular, if $x=0$ (no baits), then $r_{df}=0$, $\Lambda=\delta$ and $R_0=a^2bcm\,e^{-\delta\tau}/(\mu\delta)$.

See [Delay system of the Ross–Macdonald model with paratransgenic sugar baits](delay-system-with-paratransgenic-baits.md) for the model in words, the meaning of the letters and the equations, [Equilibria of the Ross–Macdonald model with paratransgenic sugar baits](equilibria-of-the-ross-macdonald-model-with-paratransgenic-baits.md) for the disease-free state, in which the proportion of removed mosquitoes is $r_{df}$, and the endemic equilibrium, and [Reproduction number of the Ross–Macdonald model with paratransgenic baits and attractiveness classes](reproduction-number-with-paratransgenic-baits-and-attractiveness-classes.md) for humans who differ in their attractiveness to mosquitoes.

## Remarks

The source's claims beyond the statement above. If $qx>0$, the baits divert bites, which gives the factor $p^2/(p+qx)^2$, one factor $p/(p+qx)$ for each direction of transmission. If moreover $a\gamma>0$, they also remove mosquitoes: before infection, which gives the factor $1-r_{df}$, and, if $\tau>0$, during the incubation period (the second term of $\Lambda$).

The formulas also apply for nonnegative $a,b,c,m,\delta,\mu$ and for $p=0$: $\Lambda$ is defined whenever the denominator $p+qx$ is positive, and $r_{df}$ if moreover $\delta+\theta+\frac{a\gamma qx}{p+qx}>0$; only $R_0$ needs $\delta\mu>0$. If $R_0$ is defined and $a$, $b$, $c$, $m$ or $p$ is $0$, then $R_0=0$.

## Sources

- Bhushan Kotnis, Joy Kuri, "Evaluating the usefulness of paratransgenesis for malaria control", arXiv (2013). Section 2 (model and symbols), Section 3.1 ($r_{df}$, $R_0$). <https://doi.org/10.48550/arXiv.1311.6216>. Published version: Mathematical Biosciences 277 (2016), 117–125, <https://doi.org/10.1016/j.mbs.2016.04.005>; locators above refer to the arXiv version.
