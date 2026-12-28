# Trace-cone equivalences preserve support weights

Let $A$ and $B$ be possibly nonunital complex C*-algebras, and write $T(A)$ and $T(B)$ for their sets of [extended traces](extended-trace-and-finite-domain.md), with pointwise addition and multiplication by positive reals. A *trace-cone equivalence* from $A$ to $B$ is a bijection $F:T(A)\to T(B)$ that preserves zero, addition and multiplication by positive reals and is such that $F$ and $F^{-1}$ both preserve [limits of extended traces](uniqueness-of-limits-of-extended-traces.md): if $\tau$ is a limit of $(\tau_i)$ along a proper filter, then $F(\tau)$ is a limit of $(F(\tau_i))$ along the same filter, and likewise for $F^{-1}$.

For an extended trace $\tau$ let $s_\tau$ be its [support weight](support-weight-as-limit-of-dilates.md), equal to $0$ where $\tau$ vanishes and to $+\infty$ elsewhere on the positive cone. For every trace-cone equivalence $F$ from $A$ to $B$ and every $\tau\in T(A)$,

$$
F(s_\tau)=s_{F(\tau)}.
$$

## Depends on

- [Extended traces and their finite square-trace domains](extended-trace-and-finite-domain.md)
- [Limits of extended traces are unique](uniqueness-of-limits-of-extended-traces.md), for the notion of limit and for the uniqueness used in the proof.
- [The support weight of an extended trace is the limit of its multiples](support-weight-as-limit-of-dilates.md), for the support weight and for the convergence used in the proof.

## Expansion

A good expansion defines trace-cone equivalences once, as a structure used by the pages on the transport of ideals, and applies limit preservation only to the sequence of multiples of one extended trace.

## Sources

- ATLAS, [Extended traces and their finite square-trace domains](extended-trace-and-finite-domain.md), for the definition of an extended trace only. The equality is derived here.
