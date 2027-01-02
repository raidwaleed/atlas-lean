# Invasion threshold and bistability in the aggregated coinfection model

**System.** Consider the aggregated primary-disease system with demography and stage-dependent competition

$$
\begin{aligned}
\frac{dS}{dt} &= rS + \bar a rI - mS - (c_{SS}S+\bar c_{SI}I)S - \bar\beta SI + \bar\gamma I,\\
\frac{dI}{dt} &= -mI - (\bar c_{IS}S+\bar c_{II}I)I + \bar\beta SI - \bar\gamma I - \bar\mu I,
\end{aligned}
$$

with nonnegative parameters, $c_{SS},\bar c_{II}>0$ and $0<\bar a<1$ (the source assumes $0<a_V<a_U<1$ for the stage fertilities, Section 2.3, so the aggregated residual fertility satisfies $0<\bar a<1$). Define the disease-free carrying capacity, for $\bar\beta>\bar c_{IS}$ the invasion threshold, and for $\bar c_{SI}+\bar\beta>0$ the facilitation threshold

$$
S_1^* = \frac{r-m}{c_{SS}},\qquad \bar A = \frac{m+\bar\gamma+\bar\mu}{\bar\beta-\bar c_{IS}},\qquad \bar B = \frac{\bar a r+\bar\gamma}{\bar c_{SI}+\bar\beta}.
$$

**Theorem.**

1. If $r\le m$, every nonnegative solution tends to $(0,0)$. If $r>m$, solutions are bounded and $E_1^*=(S_1^*,0)$ is the disease-free equilibrium; it is a saddle if $S_1^*(\bar\beta-\bar c_{IS})>m+\bar\gamma+\bar\mu$ and locally asymptotically stable if the reverse strict inequality holds; if $\bar\beta\le\bar c_{IS}$ it attracts all of $\mathbb R_+^2\setminus\{0\}$.

Assume now $r>m$ and $\bar\beta>\bar c_{IS}$.

2. *(Extinction.)* If $\bar A\ge\max\{S_1^*,\bar B\}$, $E_1^*$ is the unique nonnegative equilibrium besides the origin and attracts every positive solution.
3. *(Endemic invasion.)* If $S_1^*>\bar A$, there is a unique interior equilibrium $E_+^*$, which is locally asymptotically stable; if in addition $S_1^*<\bar B$, it attracts every positive solution.
4. *(Bistability without invasion.)* If $S_1^*<\bar A<\bar B$, $E_1^*$ is asymptotically stable. Let

$$
\mathcal R = \frac{\bar c_{II}(r-m) + (\bar ar+\bar\gamma)(\bar\beta-\bar c_{IS}) + (\bar c_{SI}+\bar\beta)(m+\bar\mu+\bar\gamma)}{2\sqrt{\big(c_{SS}\bar c_{II}+(\bar c_{SI}+\bar\beta)(\bar\beta-\bar c_{IS})\big)(\bar ar+\bar\gamma)(m+\bar\mu+\bar\gamma)}}.
$$

(Substituting the $I$-nullcline into the $S$-equation gives the quadratic $\big(c_{SS}\bar c_{II}+(\bar c_{SI}+\bar\beta)(\bar\beta-\bar c_{IS})\big)S^2-\big(\bar c_{II}(r-m)+(\bar ar+\bar\gamma)(\bar\beta-\bar c_{IS})+(\bar c_{SI}+\bar\beta)(m+\bar\mu+\bar\gamma)\big)S+(\bar ar+\bar\gamma)(m+\bar\mu+\bar\gamma)=0$ for interior equilibria, and $\mathcal R$ compares its discriminant with zero. The source's (12)–(14) drop $m$ from $m+\bar\mu+\bar\gamma$; with $r=2$, $m=1$, $\bar a=3/4$, $c_{SS}=1$, $\bar c_{SI}=\bar c_{IS}=0$, $\bar c_{II}=\bar\beta=\bar\gamma=1$, $\bar\mu=0$ the quadratic is $2S^2-5.5S+5=0$, with no real root, and $\mathcal R=5.5/(2\sqrt{10})<1$ as written here, but $4.5/(2\sqrt5)>1$ without $m$.) Let $\bar S$ be half the sum of the two roots of the quadratic, that is, $\bar S=\frac{\bar c_{II}(r-m)+(\bar ar+\bar\gamma)(\bar\beta-\bar c_{IS})+(\bar c_{SI}+\bar\beta)(m+\bar\mu+\bar\gamma)}{2(c_{SS}\bar c_{II}+(\bar c_{SI}+\bar\beta)(\bar\beta-\bar c_{IS}))}$. If $\mathcal R<1$ or $\bar S<\bar A$ there is no interior equilibrium and $E_1^*$ attracts $\mathbb R_+^2\setminus\{0\}$. If $\mathcal R=1$ and $\bar S>\bar A$ there is a single, unstable interior equilibrium. If $\mathcal R>1$ and $\bar S>\bar A$ there are two interior equilibria $E_{+1}^*<E_{+2}^*$ (componentwise), a saddle and a locally asymptotically stable node: the infection can persist even though it cannot invade the disease-free population.

## Remarks

**Where $\mathcal R\ge1$ is not enough.** In item 4, $\mathcal R\ge1$ says that the quadratic has real roots, and at $S=\bar A$ it is positive. So its roots lie on one side of $\bar A$, and they give $I>0$ exactly if $\bar S>\bar A$. For $r=2$, $m=1$, $\bar a=3/4$, $\bar\beta=\bar\gamma=c_{SS}=1$, $\bar\mu=\bar c_{SI}=\bar c_{IS}=0$ and $\bar c_{II}=100$ we have $S_1^*=1<\bar A=2<\bar B=5/2$ and $\mathcal R>2$, but both roots of $101S^2-104.5S+5=0$ are below $1$.

**The reduction for zero rates.** The theorem linked on the page on [approximate aggregation](approximate-aggregation.md) asks that the mortality $m$ and the recovery rate $\delta$ of the opportunistic disease are positive. Derived here: with transmission rate $\lambda$ of that disease, its result on equilibria also holds for $r>0$ and $m,\delta\ge0$ if $\delta\ne\lambda$. Let $\nu^*=1-\delta/\lambda$ for $\delta<\lambda$ and $\nu^*=0$ for $\delta>\lambda$. For fixed $I>0$ and $0 < V(0)\le I$, the solution of the fast equation tends to $\nu^*I$ whenever $\lambda,\delta\ge0$ are not both $0$, with $\nu^*=0$ for $\delta=\lambda$; the rates $r$ and $m$ play no part. Returning to $\delta\ne\lambda$, at fixed $I>0$ the fast equation $\frac{dV}{d\tau}=\frac{\lambda(I-V)V}{I}-\delta V$ has the derivative $-|\lambda-\delta| < 0$ in $V$ at $V=\nu^*I$. So for small $\varepsilon>0$ a hyperbolic stable equilibrium $(S^*,I^*)$ with $I^*>0$ continues to one equilibrium of the full system near $(S^*,(1-\nu^*)I^*,\nu^*I^*)$, and it is stable. It is nonnegative: $S^*>0$ since $r>0$, $V=0$ if $\nu^*=0$, and for $\delta=0$ the equation of $U$ says that $\varepsilon\beta_VSV$ is $U$ times a factor that tends to $\lambda>0$ as $\varepsilon\to0$, so $U\ge0$.

For $\delta=\lambda$ we have $\nu^*=0$, and $(S^*,I^*,0)$ itself is an equilibrium of the full system for every $\varepsilon>0$, since for $V=0$ the equations of $(S,U)$ are the aggregated ones in the time $\varepsilon\tau$. For $m=0$ and $\delta=\lambda>0$ it is locally asymptotically stable relative to the nonnegative states: near the equilibrium $\frac{dV}{d\tau}\le-\frac{\lambda V^2}{U+V}\le-cV^2$ with a constant $c>0$, so $V$ tends to $0$ as long as the solution stays near; and $(S^*,I^*)$ is a hyperbolic stable equilibrium of the equations for $V=0$, so a small $V$ that tends to $0$ does not change its stability. For $\delta=\lambda=0$ the fast equation leaves $V$ constant, and $\frac{dV}{d\tau}=-\varepsilon(m+\mu_V+c_{VS}S+c_{VU}U+c_{VV}V)V$. So the equilibrium is locally asymptotically stable relative to the nonnegative states if one of $m,\mu_V,c_{VS},c_{VU},c_{VV}$ is positive. If all five are $0$, $V$ is constant, and the equilibrium is not asymptotically stable. In both cases the equilibrium is locally asymptotically stable also for perturbations with $V<0$ if $m+\mu_V+c_{VS}S^*+c_{VU}I^*>0$: then all eigenvalues of the full system at $(S^*,I^*,0)$ have negative real part.

**How the aggregated system arises.** In the full model $S$, $U$ and $V$ are the susceptible, the primary-infected only and the coinfected hosts. The opportunistic disease has frequency-dependent transmission $\lambda$ and recovery $\delta$. The fertility $r$ is reduced by the factors $a_U$ and $a_V$ for $U$ and $V$, $m$ is the mortality and $c_{XY}$ are the competition coefficients. The primary disease has density-dependent transmission $\beta_U,\beta_V$, recovery $\gamma$ and extra mortality $\mu_U,\mu_V$. The change of variables $(S,U,V)\mapsto(S,I,V)$ makes $S$ and $I$ slow (their right-hand sides carry the factor $\varepsilon$), leaving $V$ as the only fast variable; the fast dynamics is a classical frequency-dependent SIS model whose endemic fraction is $1-\delta/\lambda$ for $\delta<\lambda$. For $(\lambda,\delta)\ne(0,0)$, approximate aggregation (a Tikhonov-type reduction) replaces the fast variable by its quasi-equilibrium, so the opportunistic disease enters the slow dynamics only through $\nu^*$: an endemic opportunistic infection averages the fertility, competition, transmission, recovery and mortality coefficients of the primary disease between the primary-only and coinfected classes, and coinfected hosts do not recover from the primary disease, which is why $\bar\gamma=(1-\nu^*)\gamma$. The aggregated system has the same form as the system of the primary disease alone.

## Expansion

For $\bar\beta>\bar c_{IS}$, rewriting the system as $\dot S = c_{SS}S(S_1^*-S) + (\bar c_{SI}+\bar\beta)(\bar B-S)I$ and $\dot I = (\bar\beta-\bar c_{IS})(S-\bar A)I - \bar c_{II}I^2$ exposes the thresholds. $\bar A$ is the susceptible density needed for a few infecteds to spread, so $S_1^*>\bar A$ is the invasion condition. $\bar B$ separates susceptible densities at which infected hosts raise ($S<\bar B$, through their residual fertility $\bar ar$ and recovery $\bar\gamma$) or lower the susceptible growth rate; this needs only $\bar c_{SI}+\bar\beta>0$. In the interior, for items 2 to 4, the $I$-nullcline is the line $I=\frac{\bar\beta-\bar c_{IS}}{\bar c_{II}}(S-\bar A)$ and the $S$-nullcline is $I=\frac{c_{SS}}{\bar c_{SI}+\bar\beta}\frac{S(S_1^*-S)}{S-\bar B}$ for $S\ne\bar B$; for $S=\bar B$, $\dot S$ vanishes exactly if $S_1^*=\bar B$. Counting their intersections, combined with Poincaré–Bendixson arguments, gives the classification, and in case 4 the interior tangency (saddle-node) condition is $\mathcal R=1$ and $\bar S>\bar A$. Through the aggregated coefficients, an opportunistic disease can move the primary disease between these regimes, for instance from extinction to bistable persistence.

## Depends on

- [Approximate aggregation](approximate-aggregation.md)

## Sources

- M. Marvá, E. Venturino, R. Bravo de la Parra, *A time scales approach to coinfection by opportunistic diseases*, arXiv:1403.3517 (2014). <https://doi.org/10.48550/arXiv.1403.3517> — Section 3: Propositions 1–6 (extinction, boundedness, disease-free equilibrium, global extinction, endemic equilibrium, bistability). Published version: Journal of Applied Mathematics 2015 (2015), 1–10, <https://doi.org/10.1155/2015/275485>; locators above refer to the arXiv version.
