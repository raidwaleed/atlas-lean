# Beth's definability theorem fails for first-order logic on finite structures

Let $P$ be a unary relation symbol, and let $\tau$ be a first-order sentence over $\{<, P\}$ that says:

- $<$ is a strict linear order;
- the least element is not in $P$;
- if $y$ is the immediate successor of $x$, then exactly one of $x$ and $y$ is in $P$.

Then $\tau$ defines $P$ implicitly on [finite structures](first-order-logic-on-finite-structures.md): for every nonempty finite set $A$ and every binary relation $<$ on $A$ there is at most one subset $P$ of $A$ such that $(A, <, P)$ satisfies $\tau$. But $\tau$ does not define $P$ explicitly on finite structures: there is no first-order formula $\delta(x)$ over $\{<\}$, with no free variable other than $x$, such that the sentence $\forall x \, (P(x) \leftrightarrow \delta(x))$ holds in every finite model of $\tau$.

## Remarks

[Beth's definability theorem](../../../../Logic/model-theory/beth-definability-theorem.md) assumes that the other symbols determine $P$ in all models of the theory, the infinite ones included.

## Expansion

If $<$ is a strict linear order of a nonempty finite set $A$ with elements $a_1 < a_2 < \cdots < a_n$, the only set $P$ for which $(A, <, P)$ satisfies $\tau$ is $\{a_i : i \text{ even}\}$. The order therefore has even length exactly when its greatest element is in $P$, so a formula $\delta$ as above would give a first-order sentence over $\{<\}$ that, among the nonempty finite linear orders, holds in exactly those of even length. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Gurevich's article for the failure of Beth's definability theorem on finite structures, compare the statement with it and give the place.

## Depends on

- [First-order logic on finite structures and the queries it defines](first-order-logic-on-finite-structures.md)

## Proof depends on

- [Even cardinality is not first-order definable](even-cardinality-is-not-first-order-definable.md)

## Sources

- Y. Gurevich, "Toward logic tailored for computational complexity", in *Computation and Proof Theory*, Lecture Notes in Mathematics 1104, Springer, 1984, 175–216 (not read; unverified).
