# Symbolic heaps with list segments

Let $V$ be a set of variables. *Expressions* are $E ::= \mathit{nil} \mid x$ with $x \in V$. A *pure formula* $\Pi$ is a finite conjunction of equations $E = E'$ and disequations $E \ne E'$ between expressions. A *spatial formula* $\Sigma$ is a finite separating conjunction of *simple spatial formulas*, which are the points-to formulas $E \mapsto E'$ and the list segments $\mathrm{ls}(E, E')$ for expressions $E$ and $E'$; the empty separating conjunction is written $\mathrm{emp}$. A *symbolic heap* is a pair $\Pi \mid \Sigma$ of a pure formula and a spatial formula. Either conjunction may be empty. As syntax, a conjunction is a finite list: the order of its conjuncts and their repetitions count.

See [Satisfaction of symbolic heaps with list segments](satisfaction-of-symbolic-heaps-with-list-segments.md) for their meaning, [Acyclic list segments of a given length](acyclic-list-segments-of-a-given-length.md) for the meaning of the list segments, and [Valid entailments between symbolic heaps with list segments](valid-entailments-between-symbolic-heaps-with-list-segments.md) for entailments.

## Sources

- J. Berdine, C. Calcagno and P. W. O'Hearn, "A decidable fragment of separation logic", *FSTTCS 2004*, LNCS 3328, Springer, 2004, pp. 97–109; extended version <https://jberdine.github.io/pub/2004_fsttcs.pdf>, Section 2 and Table 1.
