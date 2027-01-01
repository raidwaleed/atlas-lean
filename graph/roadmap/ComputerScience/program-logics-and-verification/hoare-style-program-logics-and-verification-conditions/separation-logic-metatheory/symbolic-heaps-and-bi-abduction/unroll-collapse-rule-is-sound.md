# The unroll-collapse rule for list segments

For [symbolic heaps with list segments](symbolic-heaps-with-list-segments.md) and an infinite set of l-values, if $x$ is a variable not free in $\Pi, E_1, E_2, \Sigma, \Pi', \Sigma'$, and both entailments

$$\Pi \wedge E_1 = E_2 \mid \Sigma \vdash \Pi' \mid \Sigma' \qquad\text{and}\qquad \Pi \wedge E_1 \ne E_2 \wedge x \ne E_2 \mid E_1 \mapsto x \ast x \mapsto E_2 \ast \Sigma \vdash \Pi' \mid \Sigma'$$

are [valid](valid-entailments-between-symbolic-heaps-with-list-segments.md), then $\Pi \mid \mathrm{ls}(E_1, E_2) \ast \Sigma \vdash \Pi' \mid \Sigma'$ is valid. So for entailment it suffices to check [list segments of lengths zero and two](acyclic-list-segments-of-a-given-length.md).

## Depends on

- [Symbolic heaps with list segments](symbolic-heaps-with-list-segments.md)
- [Valid entailments between symbolic heaps with list segments](valid-entailments-between-symbolic-heaps-with-list-segments.md)
- [Acyclic list segments of a given length](acyclic-list-segments-of-a-given-length.md)

## Proof depends on

None.

## Remarks

Length one need not be checked: if the set of l-values is infinite and the second of the two entailments above is valid, then

$$\Pi \wedge E_1 \ne E_2 \mid E_1 \mapsto E_2 \ast \Sigma \vdash \Pi' \mid \Sigma'$$

is valid, since a consequent that accepts the segments of length two for all values of $x$ also accepts the segment of length one. This is derived here and is not part of the formal statement.

## Sources

- J. Berdine, C. Calcagno and P. W. O'Hearn, "A decidable fragment of separation logic", *FSTTCS 2004*, LNCS 3328, Springer, 2004, pp. 97–109; extended version <https://jberdine.github.io/pub/2004_fsttcs.pdf>, Section 3, Proposition 2.
