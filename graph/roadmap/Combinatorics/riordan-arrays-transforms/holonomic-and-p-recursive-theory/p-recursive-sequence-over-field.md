# P-recursive sequences over a field

Let $K$ be a field and let $a=(a_n)_{n\ge 0}$ be a sequence in $K$. The sequence is
**P-recursive** (polynomially recursive, or holonomic) if there exist a natural number $d$
and polynomials $P_0,\ldots,P_d\in K[X]$, not all zero, such that

$$
\sum_{i=0}^{d} P_i(n)\,a_{n+i}=0 \qquad \text{for every } n\in\mathbb N.
$$

Here $P_i(n)$ means evaluation at $n\cdot 1_K$. For a fixed $d$, the existence of such
polynomials says that $a$ is **P-recursive of order at most $d$**. The bound $d=0$ is allowed:
then a nonzero polynomial $P_0$ must satisfy $P_0(n)a_n=0$ for every $n\ge 0$.

## Remarks

The source's claims beyond the statement above. The order of a particular recurrence is the
largest index $i$ for which $P_i\ne 0$: higher zero coefficients can be discarded. A nontrivial
constant-coefficient recurrence gives the same order bound by taking constant polynomials.
See also [finite changes of the sequence](is-precursive-of-order-of-forall-ge-eq.md) and
[the order-zero bound in prime characteristic](is-precursive-of-order-zero-of-char-p.md).

The [integer sequence definition](../../../NumberTheory/linear-recurrences/recurrence-theory/is-precursive-sequence.md)
takes a specified recurrence, while [C-finite polynomial sequences](../sequence-transforms/is-cfinite-sequence.md)
have multivariate integer polynomials as entries.

## Sources

- ATLAS, `library/MathlibExt/Combinatorics/Enumerative/PRecursive.lean`,
  `MetaMathlibExt.IsPRecursive` and `MetaMathlibExt.IsPRecursiveOfOrder`; for the remarks on
  order and constant coefficients, `MetaMathlibExt.isPRecursiveOfOrder_iff_exists_le` and
  `MetaMathlibExt.isPRecursiveOfOrder_of_constant`.
- For the complex case, the definitions cite R. P. Stanley, *Differentiably finite power series*,
  European Journal of Combinatorics 1 (1980), 175–188, Definition 1.3, p. 176 (not read; unverified).
