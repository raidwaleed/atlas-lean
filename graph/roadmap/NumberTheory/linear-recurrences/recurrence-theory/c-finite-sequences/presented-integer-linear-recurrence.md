# Presented integer linear recurrence sequences

A *presentation* consists of an order $k \ge 1$, integer coefficients
$a_1,\ldots,a_k$ listed by increasing lag, and integer initial values
$b_0,\ldots,b_{k-1}$. Any coefficient may be zero. The sequence it
*presents* is the unique integer sequence $(u_n)_{n\ge 0}$ such that
$u_i=b_i$ for $0\le i<k$ and

$$
u_{n+k}=\sum_{j=1}^k a_j u_{n+k-j} \qquad (n\ge 0).
$$

An integer linear recurrence sequence is a sequence presented in this way.

## Remarks

Every presented sequence is a [C-finite integer sequence](is-integer-cfinite-sequence.md): it is the case of that definition in which the recurrence holds from the start, with offset $q = 0$, $p = k$ and $c_i = a_{k-i}$. Decision problems on recurrences, such as [the Skolem problem](../the-skolem-problem.md) and the definition of [Skolem sets](../universal-skolem-set-definition.md), take a presentation as their input.

## Sources

- The construction and uniqueness are derived here from Mathlib's
  `LinearRecurrence.mkSol`, `mkSol_eq_init`, `is_sol_mkSol` and
  `eq_mk_of_is_sol_of_eq_init'` in `Mathlib.Algebra.LinearRecurrence`.
- F. Luca, J. Ouaknine and J. Worrell, [*A Universal Skolem Set of Positive Lower Density*](https://doi.org/10.4230/LIPIcs.MFCS.2022.73), MFCS 2022, LIPIcs 241, Section 1, equation (1) and the sentence after it (p. 73:1).
