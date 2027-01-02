# The zero ideal of an extended trace and its weight

Let $A$ be a possibly nonunital complex C*-algebra with positive cone $A_+$ and let $\tau$ be an [extended trace](extended-trace-and-finite-domain.md) on $A$. Its support weight $s_\tau$ is $0$ where $\tau$ vanishes and $+\infty$ elsewhere on $A_+$; it is [an extended trace](support-weight-as-limit-of-dilates.md). The *zero ideal* of $\tau$ is $Z_\tau=I_{s_\tau}$, the norm closure of $\{x\in A:s_\tau(x^*x)<+\infty\}$.

No closure is needed: $Z_\tau=\{x\in A:\tau(x^*x)=0\}$. This set is a norm-closed two-sided star ideal of $A$, and its positive elements are exactly the zeros of $\tau$:

$$
A_+\cap Z_\tau=\{a\in A_+:\tau(a)=0\}.
$$

Consequently the [weight of the closed ideal](closed-ideal-weight-exists.md) $Z_\tau$, which is $0$ on $A_+\cap Z_\tau$ and $+\infty$ on the rest of $A_+$, is $s_\tau$. The zero ideal is contained in $I_\tau$ and may be smaller.

## Depends on

- [Extended traces and their finite square-trace domains](extended-trace-and-finite-domain.md)
- [The support weight of an extended trace is the limit of its multiples](support-weight-as-limit-of-dilates.md), for the fact that $s_\tau$ is an extended trace.
- [Extended trace supported off a closed ideal](closed-ideal-weight-exists.md)
- [Closed two-sided star ideal](../../ideals-multipliers-and-extensions/ideal-quotient/closed-star-ideal.md)

## Proof depends on

- [Adjoints preserve the finite square-trace domain](star-in-finite-trace-domain.md)
- [Complex scalars preserve the finite square-trace domain](scale-in-finite-trace-domain.md)
- [Sums preserve the finite square-trace domain](add-in-finite-trace-domain.md)
- [Left multiplication preserves the finite square-trace domain](left-multiply-in-finite-trace-domain.md)

## Expansion

A good expansion compares $\tau(a)=0$ with $\tau(a^2)=0$ for positive $a$ by functional calculus, and applies the pages on the finite square-trace domain to the extended trace $s_\tau$.

## Sources

- ATLAS, [Extended traces and their finite square-trace domains](extended-trace-and-finite-domain.md) and [Extended trace supported off a closed ideal](closed-ideal-weight-exists.md), for the definitions only. The description of the zero ideal and of its weight is derived here.
