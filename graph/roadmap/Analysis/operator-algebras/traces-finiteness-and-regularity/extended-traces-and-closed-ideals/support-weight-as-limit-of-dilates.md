# The support weight of an extended trace is the limit of its multiples

Let $A$ be a possibly nonunital complex C*-algebra with positive cone $A_+$ and let $\tau:A_+\to[0,+\infty]$ be an [extended trace](extended-trace-and-finite-domain.md). Its *support weight* is the function $s_\tau:A_+\to[0,+\infty]$ with $s_\tau(a)=0$ if $\tau(a)=0$ and $s_\tau(a)=+\infty$ if $\tau(a)>0$.

The support weight $s_\tau$ is again an extended trace, and it is the limit, in the sense of [limits of extended traces](uniqueness-of-limits-of-extended-traces.md), of the sequence $(n\tau)_{n\ge1}$ as $n\to\infty$: for all $a\in A_+$ and $\epsilon>0$,

$$
\limsup_{n\to\infty}\,n\tau\bigl((a-\epsilon)_+\bigr)\le s_\tau(a)\le\liminf_{n\to\infty}\,n\tau(a),
$$

where $(a-\epsilon)_+$ is given by the function $t\mapsto\max(t-\epsilon,0)$ and nonunital continuous functional calculus. No finiteness or density of the domain of $\tau$ is assumed, and $\tau=0$ is allowed, with $s_0=0$.

## Depends on

- [Extended traces and their finite square-trace domains](extended-trace-and-finite-domain.md)
- [Limits of extended traces are unique](uniqueness-of-limits-of-extended-traces.md), for the notion of limit.

## Proof depends on

- [Lower semicontinuity of a trace support weight](support-weight-is-lower-semicontinuous.md)

## Expansion

A good expansion checks the axioms of an extended trace for $s_\tau$ one at a time, with lower semicontinuity taken from its own page, and then the two inequalities separately where $\tau(a)=0$ and where $\tau(a)>0$.

## Sources

- ATLAS, [Extended traces and their finite square-trace domains](extended-trace-and-finite-domain.md) and [Lower semicontinuity of a trace support weight](support-weight-is-lower-semicontinuous.md), for the definitions only. The convergence is derived here.
- G. A. Elliott, L. Robert and L. Santiago, *The cone of lower semicontinuous traces on a C\*-algebra*, American Journal of Mathematics 133 (2011), 969–1005, arXiv:0805.3122: the remark after Remark 3.5, which contains this convergence (not read; unverified).
