# Kleene algebras with tests

A *Kleene algebra* $(K, +, \cdot, {}^\ast, 0, 1)$ is an idempotent semiring under $+$, $\cdot$, $0$ and $1$, ordered by $p \le q \iff p + q = q$, whose star satisfies $1 + pp^\ast \le p^\ast$, $1 + p^\ast p \le p^\ast$, and the induction laws: $q + pr \le r$ implies $p^\ast q \le r$, and $q + rp \le r$ implies $qp^\ast \le r$. A *Kleene algebra with tests* (KAT) is a two-sorted structure $(K, B, +, \cdot, {}^\ast, \bar{\ }, 0, 1)$ with $B \subseteq K$ such that $(K, +, \cdot, {}^\ast, 0, 1)$ is a Kleene algebra and $(B, +, \cdot, \bar{\ }, 0, 1)$ is a Boolean algebra, the complement $\bar{\ }$ being defined only on $B$. Here a Boolean algebra $B$ counts as a subset of $K$ through an injective map $B \to K$ that sends its least element to $0$, its greatest element to $1$, joins to sums and meets to products. The elements of $B$ are *tests*; on tests $\cdot$ is conjunction and $+$ disjunction. In particular $b + 1 = 1$, that is $b \le 1$, for every test $b$.

See [Conditional in a Kleene algebra with tests](conditional-in-a-kleene-algebra-with-tests.md) and [While loop in a Kleene algebra with tests](while-loop-in-a-kleene-algebra-with-tests.md) for the interpretation of while programs, and [Relational Kleene algebra with tests](relational-kleene-algebra-with-tests.md) for binary relations on a set.

## Remarks

For elements $p$, $q$ of $K$, the sequential composition of while programs is interpreted by $p ; q = pq$.

## Related topics

- [Kleene algebra with tests](../../kleene-algebra-with-tests/README.md)

## Sources

- D. Kozen, "Kleene algebra with tests", *ACM Transactions on Programming Languages and Systems* 19(3):427–443, 1997, author copy <https://www.cs.cornell.edu/~kozen/Papers/kat.pdf>, Sections 2, 2.1 and 2.2.
- D. Kozen, "On Hoare logic and Kleene algebra with tests", *ACM Transactions on Computational Logic* 1(1), 2000, author copy <https://www.cs.cornell.edu/~kozen/Papers/Hoare.pdf>, Section 2.
