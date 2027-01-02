# Adiabatic curves and level sets of a local entropy function

Let $n\ge2$, let $V\subseteq\mathbb{R}^n$ be open, let $T,S:V\to\mathbb{R}$ be smooth functions with $T>0$ and $dS\ne0$ at every point of $V$, and let $\omega=T\,dS$. A piecewise $C^1$ curve $\gamma:[0,1]\to V$ is *adiabatic* if $\omega_{\gamma(s)}(\dot\gamma(s))=0$ at every $s\in(0,1)$ where $\gamma$ is differentiable. For an open set $U\subseteq V$ and $x\in U$, let $\mathcal{A}_U(x)$ be the set of endpoints $\gamma(1)$ of adiabatic curves with $\gamma(0)=x$ and $\gamma([0,1])\subseteq U$.

1. The function $S$ is constant along every adiabatic curve in $V$.
2. For every $x\in V$ and every open neighborhood $U\subseteq V$ of $x$, the set $\mathcal{A}_U(x)$ is not a neighborhood of $x$.

This is the converse, on $V$, of [Carathéodory's adiabatic inaccessibility theorem for the existence of entropy](caratheodory-adiabatic-inaccessibility-theorem.md). It is only about curves inside $V$: if $\omega$ is defined on a larger set, an adiabatic curve that leaves $V$ can return to it on another level set of $S$. For example, let $0<\epsilon<\frac{\log(3/2)}{2\pi}$, let $\omega=dr-\epsilon r\,d\vartheta$ in polar coordinates on $\mathbb{R}^2\setminus\{0\}$, and let $V$ be the open disc of radius $\frac12$ about the point $(1,0)$. With the angle $\vartheta\in(-\pi,\pi)$ on $V$, $\omega=T\,dS$ for $T=r$ and $S=\log r-\epsilon\vartheta$. The adiabatic curve $r=e^{\epsilon\vartheta}$, $0\le\vartheta\le2\pi$, starts at $(1,0)$, where $S=0$, and ends at the point $(e^{2\pi\epsilon},0)$ of $V$, where $S=2\pi\epsilon$.

## Depends on

- [Carathéodory's adiabatic inaccessibility theorem for the existence of entropy](caratheodory-adiabatic-inaccessibility-theorem.md), for piecewise $C^1$ curves and adiabatic inaccessibility

## Proof depends on

None.

## Proof sketch

Along an adiabatic curve $\gamma$ in $V$, $S\circ\gamma$ is continuous, and at all but finitely many $s$ it is differentiable with $\frac{d}{ds}S(\gamma(s))=dS_{\gamma(s)}(\dot\gamma(s))=\omega_{\gamma(s)}(\dot\gamma(s))/T(\gamma(s))=0$. Hence $S\circ\gamma$ is constant, which is item 1, and $\mathcal{A}_U(x)$ lies in the level set $\{y\in U:S(y)=S(x)\}$. Since $dS\ne0$ at $x$, $S$ is not constant on any neighborhood of $x$, so this level set contains no neighborhood of $x$. This is item 2.

## Expansion

- Source check: compare items 1 and 2 with the discussion of Carathéodory's principle in the sources below.

## Sources

- C. Carathéodory, *Untersuchungen über die Grundlagen der Thermodynamik*, Mathematische Annalen 67 (1909), no. 3, 355–386, doi:10.1007/bf01450409.
- E. H. Lieb and J. Yngvason, *The physics and mathematics of the second law of thermodynamics*, Physics Reports 310 (1999), no. 1, 1–96, doi:10.1016/s0370-1573(98)00082-9 (discussion of Carathéodory's principle).
- The statement in this form, the example and the proof are derived here.
