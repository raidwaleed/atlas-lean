# Term operations and polynomial operations as clones

Let $A$ be a nonempty set. An *operation* on $A$ is here a map $f \colon A^n \to A$ with $n \ge 1$. A *clone* on $A$ is a set $C$ of operations on $A$ that contains all projections $(a_1, \dots, a_n) \mapsto a_i$ with $n \ge 1$ and $1 \le i \le n$, and that is closed under composition: if $f \colon A^k \to A$ and $g_1, \dots, g_k \colon A^n \to A$ are in $C$, then so is the map $a \mapsto f(g_1(a), \dots, g_k(a))$ on $A^n$.

Let $A$ now be the underlying set of an algebra of a type $\tau$, a set of operation symbols of finite arities $\ge 0$, which may be infinite. For $n \ge 1$ an $n$-ary *term operation* of the algebra is a map $A^n \to A$ that sends $(a_1, \dots, a_n)$ to the value $t(a_1, \dots, a_n)$ of a term $t$ of type $\tau$ in the variables $x_1, \dots, x_n$. An $n$-ary *polynomial operation* is a map $A^n \to A$ of the form

$$(a_1, \dots, a_n) \longmapsto t(a_1, \dots, a_n, c_1, \dots, c_m)$$

with an integer $m \ge 0$, a term $t$ in the variables $x_1, \dots, x_{n+m}$ and elements $c_1, \dots, c_m \in A$.

1. The term operations form a clone. It is the least clone on $A$ that contains the operation $\omega^A$ for each symbol $\omega \in \tau$ of positive arity, and the unary operation with the constant value $\omega^A$ for each symbol $\omega \in \tau$ of arity $0$.
2. The polynomial operations form a clone. It is the least clone on $A$ that contains all term operations and all constant unary operations.

## Expansion

Substitution of terms for the variables of a term shows that the term operations are closed under composition, and after renaming the parameters $c_j$ the same holds for the polynomial operations. Conversely, let $C$ be a clone that contains the operations named in the first item. By induction on the term $t$ in the variables $x_1, \dots, x_n$, the map given by $t$ lies in $C$: a variable gives a projection, a symbol of arity $0$ gives a constant unary operation composed with a projection, and for the other symbols one composes with $\omega^A$. A polynomial operation is the composite of a term operation with projections and with constant $n$-ary operations, and each of these is a constant unary operation composed with a projection. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Burris and Sankappanavar for term functions, polynomials and clones, compare the definitions and the convention on operations without arguments with it and give the place.

## Depends on

- [Operation of finite arity on a set](../../../../SetTheory/sets-functions-relations/finitary-operation.md)
- [Algebras of a finite type](../../../algebraic-identities/undecidable-properties-of-finite-algebras/algebras-of-a-finite-type.md), for a finite set of symbols; here the set may be infinite
- [Terms of a first-order language](../../../algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)
- [Evaluation of terms in a structure](../../../algebraic-identities/undecidable-properties-of-finite-algebras/evaluation-of-first-order-terms.md)

## Proof depends on

None.

## Related topics

- [The polymorphism clone of a relational structure](../../../../Logic/model-theory/polymorphism-clone.md)

## Sources

- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics 78, Springer, 1981, [doi:10.1007/978-1-4613-8130-3](https://doi.org/10.1007/978-1-4613-8130-3) (not read; unverified).
