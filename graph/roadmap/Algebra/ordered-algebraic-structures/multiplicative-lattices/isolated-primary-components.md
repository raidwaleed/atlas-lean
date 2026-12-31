# Isolated primary components in a Noether lattice

Let $L$ be a [Noether lattice](primary-decomposition.md), let $A \in L$, and let $A = Q_1 \wedge \dots \wedge Q_r$ be an [irredundant primary decomposition](primary-decomposition.md): the $Q_i$ are primary, their radicals $P_i = \sqrt{Q_i}$ are distinct, and no $Q_i$ can be left out. Let $i$ be an index for which $P_i$ is minimal among $P_1, \dots, P_r$, that is, $P_j \not\le P_i$ for all $j \ne i$. Then

$$Q_i = \bigvee \{ X \in L : XY \le A \text{ for some } Y \in L \text{ with } Y \not\le P_i \}.$$

In particular, $Q_i$ depends only on $A$ and $P_i$: every irredundant primary decomposition of $A$ has the same component with the radical $P_i$.

## Expansion

If $XY \le A$ and $Y \not\le P_i$, then $XY \le Q_i$ and no power $Y^n$ with $n \ge 1$ is below $Q_i$, so $X \le Q_i$, because $Q_i$ is primary. For the other direction let $Y$ be the product of the $Q_j$ with $j \ne i$, which is the greatest element of $L$ if $r = 1$. Then $Q_i Y \le A$. If $Y \le P_i$, then $Q_j \le P_i$ for some $j \ne i$, because $P_i$ is prime, and so $P_j \le P_i$, against the choice of $i$. So $Q_i$ itself is one of the elements $X$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Dilworth's article for the uniqueness of the isolated primary components, compare the statement with it and give the place.

## Depends on

- [Primary decomposition in a Noether lattice](primary-decomposition.md)

## Proof depends on

- [Primary decomposition in a Noether lattice](primary-decomposition.md)

## Related topics

- [Second uniqueness theorem for isolated primary components](../../../RingTheory/noetherian-and-artinian-rings/primary-decomposition/second-uniqueness.md)

## Sources

- R. P. Dilworth, Abstract commutative ideal theory, *Pacific Journal of Mathematics* 12 (1962), 481–498 (not read; unverified).
