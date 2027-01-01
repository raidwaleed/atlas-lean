# Term operations of a finite algebra with a near-unanimity term

Let $A$ be a finite algebra, a finite nonempty set with a set of operations of finite arity, which may be infinite. For $n \ge 1$ an $n$-ary term operation of $A$ is a map $A^n \to A$ that is given by a term in $n$ variables. Let $k \ge 3$ be an integer, and suppose that $A$ has a $k$-ary term operation $m$ that is a *near-unanimity operation*: for all $x, y \in A$

$$m(y, x, x, \dots, x) = m(x, y, x, \dots, x) = \cdots = m(x, x, \dots, x, y) = x.$$

Let $n \ge 1$ and $f \colon A^n \to A$ be a map. Then $f$ is a term operation of $A$ if and only if $f$ preserves every subalgebra $B$ of the direct power $A^{k-1}$, that is, for all $b_1, \dots, b_n \in B$ the element of $A^{k-1}$ that is obtained by applying $f$ in each of the $k - 1$ coordinates to $b_1, \dots, b_n$ lies in $B$.

## Expansion

Term operations preserve all subalgebras of powers of $A$. Conversely, suppose that $f$ preserves the subalgebras of $A^{k-1}$, and let $a_1, \dots, a_{k-1} \in A^n$, where repetitions are allowed. The set of all tuples $(s(a_1), \dots, s(a_{k-1}))$ with an $n$-ary term operation $s$ is a subalgebra of $A^{k-1}$. It contains the $n$ tuples that belong to the projections, so it contains $(f(a_1), \dots, f(a_{k-1}))$. Hence $f$ agrees with some term operation at any given $k - 1$ elements of $A^n$. If $A^n$ has at most $k - 1$ elements, this proves the claim. Otherwise the set of the $n$-ary term operations, as a set of functions on the finite set $A^n$, is closed under the operation $m$ applied to values, and the theorem of Baker and Pixley for such sets shows that $f$ belongs to it. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Baker and Pixley for the interpolation of operations of a finite algebra with a near-unanimity term, compare the statement with it and give the place.

## Depends on

- [Operation of finite arity on a set](../../../../SetTheory/sets-functions-relations/finitary-operation.md)
- [Algebras of a finite type](../../../algebraic-identities/undecidable-properties-of-finite-algebras/algebras-of-a-finite-type.md), for a finite set of operations; here the set may be infinite
- [Evaluation of terms in a structure](../../../algebraic-identities/undecidable-properties-of-finite-algebras/evaluation-of-first-order-terms.md)
- [Direct products of algebras](../../../algebraic-identities/undecidable-properties-of-finite-algebras/direct-products-of-algebras.md)
- [Subdirect products of algebras](../../../algebraic-identities/undecidable-properties-of-finite-algebras/subdirect-products-of-algebras.md), for the notion of a subalgebra

## Proof depends on

- [Baker–Pixley](../../../../TheoryOfComputation/np-completeness/satisfiability/mem-iff-forall-card-eq-exists-of-near-un.md)
- [Term operations and polynomial operations as clones](term-and-polynomial-operations.md)

## Sources

- K. A. Baker and A. F. Pixley, *Polynomial interpolation and the Chinese remainder theorem for algebraic systems*, *Mathematische Zeitschrift* 143 (1975), 165–174 (not read; unverified).
