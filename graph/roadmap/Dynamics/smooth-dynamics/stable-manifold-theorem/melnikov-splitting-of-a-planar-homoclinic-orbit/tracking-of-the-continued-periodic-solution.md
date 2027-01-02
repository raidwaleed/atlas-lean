# Solutions from the local curves track the continued periodic solution

Use the notation of the page [Local stable and unstable curves of the continued saddle of a periodic forcing](local-curves-of-the-continued-saddle.md), and let $q(s;t_0,\varepsilon)$ be the solution with $q(0;t_0,\varepsilon)=q_0(t_0,\varepsilon)$. It has the period $T$ in $s$.

There are constants $C,c>0$ such that for all $t_0$, all $|\varepsilon|<\varepsilon_1$ and all $|z|<r$ the following holds.

1. The solution $X$ with $X(0)=S^s(z;t_0,\varepsilon)$ exists for all $s\ge0$, and $\|X(s)-q(s;t_0,\varepsilon)\|\le Ce^{-cs}|z|$ for $s\ge0$.
2. The solution $X$ with $X(0)=S^u(z;t_0,\varepsilon)$ exists for all $s\le0$, and $\|X(s)-q(s;t_0,\varepsilon)\|\le Ce^{-c|s|}|z|$ for $s\le0$.

Both solutions are compared with $q$ at the same time $s$, so there is no shift of the phase.

## Depends on

- [Local stable and unstable curves of the continued saddle of a periodic forcing](local-curves-of-the-continued-saddle.md)
- [Fixed-phase exponential tracking](../phase-tracking-at-periodic-orbits/fixed-phase-tracking-set.md), for the notion of tracking at a fixed phase

## Proof depends on

- [Grönwall’s integral inequality](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

Compare the statement with the asymptotic phase for hyperbolic periodic orbits in the book cited below.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, <https://doi.org/10.1090/gsm/140>; in the author's preliminary version, §12.3, pp. 320–321 (not read; unverified): background, for tracking at a fixed phase.
- The statement in this form and its proof are derived here.
