# Real holomorphy ring of a formally real field

Let $K$ be a [formally real](../../../Algebra/rings-and-fields/sums-of-squares-and-orderable-fields/formal-reality.md) field, that is, a field in which a sum of squares of nonzero elements, with at least one summand, is never $0$. The real holomorphy ring $H$ of $K$ is the intersection of all [valuation subrings](../../valuation-rings/discrete-valuation-rings/valuation-subring.md) $V$ of $K$ whose residue field, the quotient of $V$ by its maximal ideal, is formally real; $K$ itself is one of these valuation subrings.

Then $H$ is a Prüfer domain with field of fractions $K$: every nonzero finitely generated ideal of $H$ is invertible. Moreover, for all $a_1, \dots, a_n \in K$, $n \ge 1$, that are not all $0$, the $H$-submodule $I = H a_1 + \dots + H a_n$ of $K$ satisfies

$$I^2 = H \cdot (a_1^2 + \dots + a_n^2).$$

## Expansion

Let $s = a_1^2 + \dots + a_n^2$, which is not $0$. Let $V$ be a valuation subring with formally real residue field. Since $V$ is a valuation ring, there is an $a_m \ne 0$ with $a_i = a_m c_i$ and $c_i \in V$ for all $i$, and $c_m = 1$. Then $s = a_m^2 (c_1^2 + \dots + c_n^2)$, and the sum in brackets is a unit of $V$, because its image in the residue field is a sum of squares that are not all $0$. So $a_i a_j / s \in V$ for all $i, j$. Since $V$ was arbitrary, $a_i a_j / s \in H$, and this gives the formula for $I^2$. So $I$ is invertible, with the inverse $s^{-1} I$. For $x \in K$ and the elements $1, x$ one gets $1 / (1 + x^2) \in H$ and $x / (1 + x^2) \in H$, so $x$ is a fraction of elements of $H$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Becker's article for the real holomorphy ring and for the squares of its finitely generated ideals, compare the statement with it and give the place.

## Depends on

- [Formal reality from vanishing sums of nonzero squares](../../../Algebra/rings-and-fields/sums-of-squares-and-orderable-fields/formal-reality.md)
- [Valuation subrings of a field](../../valuation-rings/discrete-valuation-rings/valuation-subring.md)
- [Valuation rings are local](../../valuation-rings/discrete-valuation-rings/valuation-ring-local.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)

## Proof depends on

None.

## Related topics

- [Prüfer domains and their localizations at prime ideals](pruefer-domains-and-localizations.md)

## Sources

- E. Becker, The real holomorphy ring and sums of 2n-th powers, in *Géométrie algébrique réelle et formes quadratiques*, Lecture Notes in Mathematics 959, Springer, 1982 (not read; unverified).
- M. Fontana, J. A. Huckaba and I. J. Papick, *Prüfer Domains*, Marcel Dekker, 1997 (not read; unverified).
