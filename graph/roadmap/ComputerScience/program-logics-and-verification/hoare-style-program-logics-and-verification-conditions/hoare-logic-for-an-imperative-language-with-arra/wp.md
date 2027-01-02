# Verification precondition for the imperative language with arrays

## Notation

A state $s$ assigns a natural number to each variable name (a string). For a variable $x$ and a
natural number $v$, write $s[x \mapsto v]$ for the state that assigns $v$ to $x$ and agrees with
$s$ on all other variables. Write $e(s)$ for the value of an arithmetic expression $e$ in $s$ and
$b(s)$ for the proposition that the guard $b$ is true in $s$.
Arithmetic is on natural numbers: subtraction truncates at zero, and division rounds down for a
positive divisor and gives zero for a zero divisor.

## Definition

For a statement $c$ and a postcondition $Q$ (any predicate on states), the verification precondition
$\mathrm{pre}(c, Q)$ is the predicate on states defined by recursion on $c$:

- $\mathrm{pre}(\mathtt{skip}, Q) = Q$.
- $\mathrm{pre}(x := e, Q)(s)$ holds exactly when $Q(s[x \mapsto e(s)])$ holds.
- For a read from an immutable array $a$ of natural numbers, $\mathrm{pre}(x := a[e], Q)(s)$
  is false if the zero-based index $e(s)$ is at least the length of $a$. Otherwise it holds
  exactly when $Q(s[x \mapsto a_{e(s)}])$ holds.
- $\mathrm{pre}(c_1 ; c_2, Q) = \mathrm{pre}(c_1, \mathrm{pre}(c_2, Q))$.
- $\mathrm{pre}(\mathtt{if}\ b\ \mathtt{then}\ c_1\ \mathtt{else}\ c_2, Q)(s)$ holds exactly when
  $b(s)$ implies $\mathrm{pre}(c_1, Q)(s)$ and $\neg b(s)$ implies $\mathrm{pre}(c_2, Q)(s)$.
- For a loop $\mathtt{while}\ b\ \mathtt{do}\ c$ annotated with an invariant $I$ (any predicate on
  states), the precondition at $s$ holds exactly when all three conditions hold:
    1. **Entry:** $I(s)$ holds.
    2. **Exit:** every state $s'$ satisfying $I(s')$ and $\neg b(s')$ satisfies $Q$.
    3. **Body:** every state $s'$ satisfying $I(s')$ and $b(s')$ satisfies $\mathrm{pre}(c, I)$.

In particular, the entry condition requires the annotated invariant, which may be stronger
than necessary for partial correctness.

For partial correctness, not termination, see [the soundness theorem](wp-sound.md).
For the semantic definition in IMP, see [Weakest precondition for total correctness](../hoare-logic/wp.md).
