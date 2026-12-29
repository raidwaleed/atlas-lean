# Small multiples of an extended trace tend to the weight of its finite ideal

Let $A$ be a possibly nonunital complex C*-algebra with positive cone $A_+$, let $\tau$ be an [extended trace](extended-trace-and-finite-domain.md) on $A$ and $I_\tau$ the norm closure of $\{x\in A:\tau(x^*x)<+\infty\}$, a closed two-sided star ideal. Let $w$ be its [weight](closed-ideal-weight-exists.md): $w(a)=0$ if $a\in A_+\cap I_\tau$, and $w(a)=+\infty$ for the other $a\in A_+$. For $a\in A_+$ and $\epsilon>0$ let $(a-\epsilon)_+$ be given by the function $t\mapsto\max(t-\epsilon,0)$ and nonunital continuous functional calculus.

1. If $a\in A_+\cap I_\tau$, then $\tau\bigl((a-\epsilon)_+\bigr)<+\infty$ for every $\epsilon>0$. If $a\in A_+\setminus I_\tau$, then $\tau(a)=+\infty$.
2. For all $a\in A_+$ and $\epsilon>0$,

    $$
    \limsup_{n\to\infty}\,\frac1n\,\tau\bigl((a-\epsilon)_+\bigr)\le w(a)\le\liminf_{n\to\infty}\,\frac1n\,\tau(a) .
    $$

An element $a\in A_+\cap I_\tau$ may have $\tau(a)=+\infty$, so $\epsilon$ cannot be $0$ in the first inequality.

## Depends on

- [Extended traces and their finite square-trace domains](extended-trace-and-finite-domain.md)
- [Extended trace supported off a closed ideal](closed-ideal-weight-exists.md)

## Proof depends on

- [The positive cone of the finite trace ideal](positive-cone-of-finite-trace-ideal.md)
- [Closed two-sided star ideal](../../ideals-multipliers-and-extensions/ideal-quotient/closed-star-ideal.md)

## Expansion

A formal proof needs functional calculus for the functions $t\mapsto\max(t-\epsilon,0)$ and the order of the unitization. The proof compares $a$ with a nearby positive element of finite trace.

## Sources

- The statement and its proof are derived here.
