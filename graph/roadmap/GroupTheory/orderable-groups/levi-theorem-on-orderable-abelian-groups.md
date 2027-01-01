# Levi's theorem on orderable abelian groups

Let $A$ be an [abelian group](../group-basics/abelian-group.md), written additively, which may be trivial. It is called orderable if there is a linear order $\le$ on $A$ such that $a \le b$ implies $a + c \le b + c$ for all $a, b, c \in A$. It is called [torsion-free](../abelian-groups/direct-sum-cancellation-for-torsion-free-abelian/is-torsion-free-add-group.md) if $n a = 0$ implies $a = 0$ for every integer $n \ge 1$ and every $a \in A$.

Then $A$ is orderable if and only if it is torsion-free.

## Expansion

If $A$ is ordered in this way and $a > 0$, then $na \ge a > 0$ for every $n \ge 1$, and for $a < 0$ the same argument applies to $-a$; so $A$ is torsion-free. Conversely, let $A$ be torsion-free. Consider the subsets $P$ of $A$ with $0 \in P$ and $P + P \subseteq P$ for which $a \in P$ and $-a \in P$ imply $a = 0$. The set $\{0\}$ is one of them, and the union of a nonempty chain of such subsets is another one. By Zorn's lemma there is a maximal one, $P$. Suppose that there is an $a \in A$ with $a \notin P$ and $-a \notin P$. The set of all $p + na$ with $p \in P$ and $n \ge 0$ contains $0$, is closed under addition and is larger than $P$. So it contains an element different from $0$ together with its negative, say $p + na = -(q + ma)$ with $p, q \in P$ and $m, n \ge 0$. If $m + n$ were $0$, then $p = -q$ would be $0$, and so would the element. So $-(m + n) a = p + q \in P$ with $m + n \ge 1$. The same argument for $-a$ gives an integer $l \ge 1$ with $la \in P$. Then $l (m + n) a$ and its negative lie in $P$, so $l (m + n) a = 0$, and $a = 0 \in P$, a contradiction. Hence for every $a \in A$ one of $a$ and $-a$ lies in $P$, and $a \le b$ if $b - a \in P$ defines a linear order as required. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Levi's article for the theorem on abelian groups that can be ordered, compare the statement with it and give the place.

## Depends on

- [Abelian group](../group-basics/abelian-group.md)
- [Torsion-free abelian group](../abelian-groups/direct-sum-cancellation-for-torsion-free-abelian/is-torsion-free-add-group.md)

## Proof depends on

- [Zorn's lemma](../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md), for the maximal subset $P$

## Related topics

- [Bi-invariant linear orders on a group](word-problem-for-orderable-groups/bi-orders.md)

## Sources

- F. W. Levi, *Ordered groups*, Proceedings of the Indian Academy of Sciences, Section A 16 (1942), 256–263 (not read; unverified).
- L. Fuchs, *Partially Ordered Algebraic Systems*, Pergamon Press, 1963 (not read; unverified).
