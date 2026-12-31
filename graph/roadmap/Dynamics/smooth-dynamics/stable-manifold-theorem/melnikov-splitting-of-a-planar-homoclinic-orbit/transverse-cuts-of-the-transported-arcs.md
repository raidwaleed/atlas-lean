# The transported arcs of the continued saddle cut the normal line once

Use the notation of the page [Local stable and unstable curves of the continued saddle of a periodic forcing](local-curves-of-the-continued-saddle.md). Let $\gamma:\mathbb R\to U$ be a solution of $\gamma'=f(\gamma)$ with $\gamma(s)\to p$ at both ends, $a=\gamma(0)$ with $f(a)\ne0$, $J(u_1,u_2)=(-u_2,u_1)$ and $L=a+\mathbb RJf(a)$.

For an integer $N\ge0$ let $P^N=P^N_{t_0,\varepsilon}$ and $P^{-N}=P^{-N}_{t_0,\varepsilon}$ be the maps that send $x\in U$ to the value at $s=NT$ and at $s=-NT$, respectively, of the solution of $\dot x=f(x)+\varepsilon g(s-t_0,x,\varepsilon)$ with the value $x$ at $s=0$. The domain of $P^{N}$ consists of all $x$ for which this solution exists on $[0,NT]$, and the one of $P^{-N}$ of all $x$ for which it exists on $[-NT,0]$; the solution may leave every neighbourhood of $p$. By the periodicity in $s$, $P^N$ is the $N$-fold iterate of $P^1=P$, and $P^{-N}$ is its inverse, defined on the image of $P^N$.

There is $N_0$ such that for every integer $N\ge N_0$ there are $\zeta^s,\zeta^u\in(-r,r)$ with $\gamma(NT)=S^s(\zeta^s;t_0,0)$ and $\gamma(-NT)=S^u(\zeta^u;t_0,0)$, and numbers $\rho>0$ and $\varepsilon_2>0$ with the following properties, for all $t_0$ and all $|\varepsilon|<\varepsilon_2$.

1. The arcs $z\mapsto P^{-N}(S^s(z;t_0,\varepsilon))$, $|z-\zeta^s|\le\rho$, and $z\mapsto P^N(S^u(z;t_0,\varepsilon))$, $|z-\zeta^u|\le\rho$, are defined and smooth in $(z,t_0,\varepsilon)$.
2. Each of the two arcs meets $L$ in exactly one point, and transversally. Call these points $x^+(t_0,\varepsilon)$ for the first arc and $x^-(t_0,\varepsilon)$ for the second one.
3. $x^+$ and $x^-$ are smooth functions of $(t_0,\varepsilon)$, and $x^+(t_0,0)=x^-(t_0,0)=a$.

The statement concerns these arcs. The global stable and unstable curves of $P$ can meet $L$ at other points as well.

## Depends on

- [Local stable and unstable curves of the continued saddle of a periodic forcing](local-curves-of-the-continued-saddle.md)

## Proof depends on

- [Open solution domain and first variation](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/first-variation-of-a-nonautonomous-banach-ode.md), for the unique maximal solutions and the open domains of $P^{\pm N}$, and for the transport of the velocity along $\gamma$
- [Smooth dependence on initial data](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/cont-diff-on-solutions.md)
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)

## Expansion

Compare the choice of the normal line and of the arcs with the conventions in the book cited below.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, <https://doi.org/10.1090/gsm/140>; in the author's preliminary version, §13.3, pp. 334–335 (not read; unverified): background, for the intersections with a normal line.
- The statement in this form and its proof are derived here.
