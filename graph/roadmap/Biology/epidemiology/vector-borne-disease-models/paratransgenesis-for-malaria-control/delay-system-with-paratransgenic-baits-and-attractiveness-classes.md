# Delay system of the Ross–Macdonald model with paratransgenic baits and attractiveness classes

In the [Ross–Macdonald model with paratransgenic sugar baits](delay-system-with-paratransgenic-baits.md) let the humans be divided into finitely many classes $i$ that differ in their attractiveness to mosquitoes: a mosquito chooses a human of class $i$ with weight $pk_i$ and a bait with weight $qx$ per human, where $q=1-p$. The proportions of infected humans in class $i$, of infectious mosquitoes and of removed mosquitoes are $i_{h,i}$, $i_m$ and $r_m$.

Let $a,b,c,m,\delta,\mu>0$, $0<p\le 1$ and $x,\gamma,\theta,\tau\ge 0$ be real numbers. Let class $i$ hold the fraction $n_i>0$ of the humans, with $\sum_in_i=1$, let its members have attractiveness $k_i>0$, and put $\bar k=\sum_in_ik_i$ and $\zeta=\delta+a\gamma qx/(p\bar k+qx)$. Functions $i_{h,i}$ (one for each class), $i_m$ and $r_m$ from $\mathbb R$ to $\mathbb R$ form a *solution* of the delay system with attractiveness classes when they are continuous and, at every $t\ge 0$, have the right derivatives

$$\begin{aligned}i_{h,i}'(t)&=\frac{abmp\,k_i}{p\bar k+qx}\,i_m(t)\,(1-i_{h,i}(t))-\mu\,i_{h,i}(t)\quad\text{for every class }i,\\ i_m'(t)&=\frac{acp}{p\bar k+qx}\,e^{-\zeta\tau}\Big(\sum_jn_jk_j\,i_{h,j}(t-\tau)\Big)(1-i_m(t-\tau)-r_m(t-\tau))-\delta\,i_m(t),\\ r_m'(t)&=\frac{aqx}{p\bar k+qx}\,\gamma\,(1-i_m(t)-r_m(t))-(\delta+\theta)\,r_m(t).\end{aligned}$$

The values for $t\le 0$ are the history of the solution. In particular, for a single class with attractiveness $1$ this is the [delay system with homogeneous mixing](delay-system-with-paratransgenic-baits.md).

See [Equilibria of the Ross–Macdonald model with paratransgenic baits and attractiveness classes](equilibria-with-paratransgenic-baits-and-attractiveness-classes.md) for the constant solutions, and [Stability of the disease-free state in the Ross–Macdonald model with paratransgenic baits](stability-of-the-disease-free-state-with-paratransgenic-baits.md).

## Remarks

The source's claims beyond the statement above. The equations also define the system for nonnegative $a,b,c,m,\delta,\mu$ and $k_i$ and for $p=0$, whenever the denominator $p\bar k+qx$ is positive.

## Sources

- Bhushan Kotnis, Joy Kuri, "Evaluating the usefulness of paratransgenesis for malaria control", arXiv (2013). Section 3.2. <https://doi.org/10.48550/arXiv.1311.6216>. Published version: Mathematical Biosciences 277 (2016), 117–125, <https://doi.org/10.1016/j.mbs.2016.04.005>; locators above refer to the arXiv version.
