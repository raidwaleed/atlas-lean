# Separating implication

A state $(s,h)$ consists of a *store* $s:X\to\mathbb Z$ on a set $X$ of variables and a *heap* $h$, a finite partial map from a set $A$ of addresses to a set $V$ of values. Assume decidable equality on $A$. Write $h_0 \perp h_1$ when the heaps have disjoint domains and $h_0 \cdot h_1$ for their union in that case. An assertion is a predicate on states.

For assertions $P$ and $Q$, the *separating implication* $P \mathrel{-\!\!\ast} Q$ holds at $(s,h)$ if and only if, for every heap $k \perp h$, $P(s,k)$ implies $Q(s,h \cdot k)$. In particular, if no heap disjoint from $h$ satisfies $P$ at the same store $s$, the implication holds vacuously.

For a points-to antecedent, see [Separating implication after erasing a cell](separating-implication-after-erasing-a-cell.md). For stores $\mathbb N\to\mathbb N$ and heaps with natural-number addresses and values, see [separating implication in heap IMP](../../safe-backward-rules-for-heap-imp/separating-implication-and-safe-backward-precond/wand.md).

## Notation of the heap model

The following notation is not part of the formal statement above; related pages use it. An ordinary predicate-calculus formula evaluated in the store $s$ gives an assertion on $(s,h)$ that ignores the heap $h$. An assertion is *valid* if it holds in every state. At $(s,h)$:

- $\mathrm{emp}$ holds exactly when $h$ is empty.
- For expressions $e$ and $v$ mapping stores to addresses and values respectively, $e \mapsto v$ holds exactly when $h$ consists of a single cell at $e(s)$ with value $v(s)$.
- The *separating conjunction* $P \ast Q$ holds exactly when $h = h_0 \cdot h_1$ for some heaps $h_0 \perp h_1$ with $P(s,h_0)$ and $Q(s,h_1)$.

## Sources

- J. C. Reynolds, *Separation logic: a logic for shared mutable data structures*, *Proceedings of the 17th Annual IEEE Symposium on Logic in Computer Science (LICS 2002)*, IEEE, 2002, author copy <https://www.cs.cmu.edu/~jcr/seplogic.pdf>, Sections 2 and 3.
