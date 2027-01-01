# Delay system of the Ross–Macdonald model with paratransgenic sugar baits

Humans are susceptible or infected and recover at rate $\mu$. There are $m$ mosquitoes and $x$ sugar baits per human, and mosquitoes are born and die at rate $\delta$. A mosquito takes meals at rate $a$. It chooses a human with weight $p$ and a bait with weight $qx$ per human, where $q=1-p$, so it takes blood meals at rate $ap/(p+qx)$ and bait meals at rate $aqx/(p+qx)$. The infection probabilities per bite are $b$ (mosquito to human) and $c$ (human to mosquito). The baits carry genetically modified bacteria: a bait meal removes a susceptible or exposed mosquito (gametocytes in the midgut, sporozoites not yet in the salivary glands) with probability $\gamma$, and removed mosquitoes become susceptible again at rate $\theta$. The extrinsic incubation period is a fixed delay $\tau$. During it an exposed mosquito dies or is removed at rate

$$\Lambda=\delta+\frac{a\gamma qx}{p+qx},$$

so it survives this period without death or removal with probability $e^{-\Lambda\tau}$. The proportions of infected humans, of infectious mosquitoes and of removed mosquitoes are $i_h$, $i_m$ and $r_m$. Bait removal acts on the susceptible and exposed mosquitoes, the proportion $1-i_m-r_m$.

Let $a,b,c,m,\delta,\mu>0$, $0<p\le 1$ and $x,\gamma,\theta,\tau\ge 0$ be real numbers. As probabilities $b$, $c$ and $\gamma$ are at most $1$; the equations do not need this. Functions $i_h,i_m,r_m:\mathbb R\to\mathbb R$ form a *solution* of the delay system when they are continuous and, at every $t\ge 0$, have the right derivatives

$$\begin{aligned}i_h'(t)&=\frac{ap}{p+qx}\,bm\,i_m(t)\,(1-i_h(t))-\mu\,i_h(t),\\ i_m'(t)&=\frac{ap}{p+qx}\,c\,e^{-\Lambda\tau}\,i_h(t-\tau)\,(1-i_m(t-\tau)-r_m(t-\tau))-\delta\,i_m(t),\\ r_m'(t)&=\frac{aqx}{p+qx}\,\gamma\,(1-i_m(t)-r_m(t))-(\delta+\theta)\,r_m(t).\end{aligned}$$

The values for $t\le 0$ are the history of the solution.

See [Equilibria of the Ross–Macdonald model with paratransgenic sugar baits](equilibria-of-the-ross-macdonald-model-with-paratransgenic-baits.md) for the constant solutions, and [Stability of the disease-free state in the Ross–Macdonald model with paratransgenic baits](stability-of-the-disease-free-state-with-paratransgenic-baits.md).

## Remarks

The source's claims beyond the statement above. The delay system is not cooperative: if $i_h(t-\tau)>0$, a larger value of $r_m(t-\tau)$, with the other values unchanged, lowers the rate at which mosquitoes become infectious at time $t$.

The equations also define the system for nonnegative $a,b,c,m,\delta,\mu$ and for $p=0$, whenever the denominator $p+qx$ is positive.

## Sources

- Bhushan Kotnis, Joy Kuri, "Evaluating the usefulness of paratransgenesis for malaria control", arXiv (2013). Section 2 (model and symbols), Section 3.1 (reduced delay system). <https://doi.org/10.48550/arXiv.1311.6216>. Published version: Mathematical Biosciences 277 (2016), 117–125, <https://doi.org/10.1016/j.mbs.2016.04.005>; locators above refer to the arXiv version.
