# Jump levels of a count under a continuous clock

Let $a:[0,\infty)\to[0,\infty)$ be continuous and nondecreasing, with $a(0)=0$ and $a(t)\to\infty$. Let $n$ be a right-continuous counting path starting at zero with unit jumps and finite counts on bounded intervals. Assume $a(s)=a(t)$ implies $n(s)=n(t)$. For $u\ge0$ set $r(u)=\inf\{t\ge0:a(t)>u\}$. Then $u\mapsto n(r(u))$ is a right-continuous counting path starting at zero, with unit jumps exactly at the levels $a(t)$ of the jump times $t$ of $n$.

## Depends on

- [Intensity in a finite system of counting processes](intensity-in-a-finite-system-of-counting-processes.md): only the counting-path convention in the first paragraph, not the intensity assumption.
- [Greatest lower bound of a subset](../../../SetTheory/number-systems/order-completeness-of-the-real-line/greatest-lower-bound.md)

## Proof depends on

- [Existence of infima in the real line](../../../SetTheory/number-systems/order-completeness-of-the-real-line/real-infimum-existence.md): divergence makes each strict superlevel set nonempty.
- [Greatest lower bounds under inclusion](../../../Analysis/sequences-and-series/limits-of-real-sequences/greatest-lower-bounds-under-inclusion.md): increasing $u$ can only increase $r(u)$.
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): every level $u$ is attained before any time with value greater than $u$.

## Expansion

The strict superlevel set is $(r(u),\infty)$: all later times belong by monotonicity and the infimum property, and continuity excludes the endpoint, including at zero since $a(0)=0$. Continuity from the right gives $a(r(u))=u$. Thus $t\le r(u)$ exactly when $a(t)\le u$.

A jump at $t$ must have $a(t)>0$, or $n(t)=n(0)$. Two different jump times cannot share a level because the second increases the count again. Hence $n(r(u))$ counts distinct positive jump levels up to and including $u$. Only finitely many lie below or at any fixed $U$ since $r(U)$ is finite. This gives right continuity and unit jumps even when a jump starts a flat.

## Sources

- The result is derived here.
