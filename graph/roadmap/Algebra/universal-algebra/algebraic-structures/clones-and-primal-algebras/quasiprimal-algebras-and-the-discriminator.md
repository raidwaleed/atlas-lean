# Quasiprimal algebras and the ternary discriminator

Let $A$ be a finite algebra, a finite nonempty set with a set of operations of finite arity, which may be infinite. For $n \ge 1$ an $n$-ary term operation of $A$ is a map $A^n \to A$ that is given by a term in $n$ variables. The *ternary discriminator* on $A$ is the map $t \colon A^3 \to A$ with

$$t(x, y, z) = z \ \text{ if } x = y, \qquad t(x, y, z) = x \ \text{ if } x \ne y.$$

An *isomorphism between subalgebras* of $A$ is a bijective homomorphism $\alpha \colon B \to C$, where $B$ and $C$ are subalgebras of $A$; the identity map of each subalgebra is one of them. A map $f \colon A^n \to A$ with $n \ge 1$ is *compatible* with $\alpha$ if for all $b_1, \dots, b_n \in B$

$$f(b_1, \dots, b_n) \in B \qquad \text{and} \qquad \alpha(f(b_1, \dots, b_n)) = f(\alpha(b_1), \dots, \alpha(b_n)).$$

Then the following are equivalent:

1. $A$ is *quasiprimal*: for every $n \ge 1$, each map $A^n \to A$ that is compatible with all isomorphisms between subalgebras of $A$ is a term operation of $A$;
2. the ternary discriminator on $A$ is a term operation of $A$.

## Expansion

The discriminator is compatible with every bijection between two subsets of $A$, so the first condition implies the second one. Conversely, suppose that $t$ is a term operation. Then $m(x, y, z) = t(x, t(x, y, z), z)$ is a ternary near-unanimity operation, and by the theorem of Baker and Pixley it is enough to show that a map $f$ as in the first condition preserves every subalgebra $S$ of $A^2$. Let $B$ and $C$ be the images of $S$ under the two projections. If $S$ contains $(a, b)$ and $(a, c)$ with $b \ne c$, then for each $(u, v) \in S$ it contains

$$t\bigl((a, b), (a, c), (u, v)\bigr) = (u, b) \qquad \text{and} \qquad t\bigl((a, c), (a, b), (u, v)\bigr) = (u, c).$$

For $u \in B$ and $(u', v') \in S$ choose $d \in \{b, c\}$ with $d \ne v'$; then $S$ contains $t((u', v'), (u', d), (u, b)) = (u, v')$. So $S = B \times C$. If $S$ contains $(b, a)$ and $(c, a)$ with $b \ne c$, one exchanges the two coordinates. In the remaining case $S$ is the graph of an isomorphism $B \to C$. In all cases $f$ preserves $S$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Pixley's article on the ternary discriminator for the characterisation of quasiprimal algebras, compare the definition and the statement with it and give the place.

## Depends on

- [Operation of finite arity on a set](../../../../SetTheory/sets-functions-relations/finitary-operation.md)
- [Algebras of a finite type](../../../algebraic-identities/undecidable-properties-of-finite-algebras/algebras-of-a-finite-type.md), for a finite set of operations; here the set may be infinite
- [Evaluation of terms in a structure](../../../algebraic-identities/undecidable-properties-of-finite-algebras/evaluation-of-first-order-terms.md)
- [Subdirect products of algebras](../../../algebraic-identities/undecidable-properties-of-finite-algebras/subdirect-products-of-algebras.md), for the notion of a subalgebra

## Proof depends on

- [Term operations of a finite algebra with a near-unanimity term](term-operations-with-a-near-unanimity-term.md)

## Sources

- A. F. Pixley, *The ternary discriminator function in universal algebra*, *Mathematische Annalen* 191 (1971), 167–180 (not read; unverified).
- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics 78, Springer, 1981, [doi:10.1007/978-1-4613-8130-3](https://doi.org/10.1007/978-1-4613-8130-3) (not read; unverified).
