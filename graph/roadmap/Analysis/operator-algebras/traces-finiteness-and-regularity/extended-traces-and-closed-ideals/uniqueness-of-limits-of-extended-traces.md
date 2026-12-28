# Limits of extended traces are unique

Let $A$ be a possibly nonunital complex C*-algebra with positive cone $A_+$. [Extended traces](extended-trace-and-finite-domain.md) on $A$ are norm lower semicontinuous on $A_+$ and take values in $[0,+\infty]$. For $a\in A_+$ and $\epsilon>0$ let $(a-\epsilon)_+$ be the element obtained by applying $t\mapsto\max(t-\epsilon,0)$ to $a$ by nonunital continuous functional calculus.

Let $(\tau_i)_{i\in S}$ be a family of extended traces on $A$ and $\mathcal F$ a proper filter on the index set $S$. An extended trace $\tau$ is a *limit* of the family along $\mathcal F$ if

$$
\limsup_{i\to\mathcal F}\tau_i\bigl((a-\epsilon)_+\bigr)\le\tau(a)\le\liminf_{i\to\mathcal F}\tau_i(a)
\qquad\text{for all }a\in A_+\text{ and all }\epsilon>0.
$$

If $\sigma$ and $\sigma'$ are both limits of $(\tau_i)$ along $\mathcal F$, then $\sigma(a)=\sigma'(a)$ for every $a\in A_+$. The filter is assumed proper: along the filter containing the empty set every extended trace is a limit.

## Depends on

- [Extended traces and their finite square-trace domains](extended-trace-and-finite-domain.md)
- [Positive cone of a nonunital C*-algebra](../../representations-and-states/weight/positive-element.md)

## Expansion

A good expansion records that $(a-\epsilon)_+$ converges to $a$ in norm as $\epsilon\to0$, and states the definition of a limit for an arbitrary filter, so that sequences and nets are both covered.

## Sources

- ATLAS, [Extended traces and their finite square-trace domains](extended-trace-and-finite-domain.md), for the definition of an extended trace only. The uniqueness is derived here.
- G. A. Elliott, L. Robert and L. Santiago, *The cone of lower semicontinuous traces on a C\*-algebra*, American Journal of Mathematics 133 (2011), 969–1005, arXiv:0805.3122: Section 3.2, (3.3), for this notion of convergence, and Theorem 3.7, which contains the uniqueness of limits (not read; unverified).
