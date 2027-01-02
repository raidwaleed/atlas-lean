# Generating countably many operations of positive arity on an infinite set by one binary operation

Let $A$ be an infinite set, and let $(f_i)_{i \in I}$ be a family of operations $f_i \colon A^{n_i} \to A$ with $n_i \ge 1$, indexed by a finite or countably infinite set $I$. Then there is a binary operation $*$ on $A$ such that every $f_i$ is a term operation of the algebra $(A, *)$: for each $i \in I$ there is a term $t_i$ in the variables $x_1, \dots, x_{n_i}$, built with the one operation symbol $*$, whose value under $x_1 \mapsto a_1, \dots, x_{n_i} \mapsto a_{n_i}$ is $f_i(a_1, \dots, a_{n_i})$ for all $a_1, \dots, a_{n_i} \in A$.

## Expansion

Since $A$ is infinite, there is an injective map $q \colon A \times A \to A$, and one may assume that $A = B \times \{0, 1, 2, \dots\} \times \{1, 2\}$ for a set $B$ with a bijection $A \to B$. Let $\sigma(b, n, c) = (b, n + 1, c)$, and for $c = 1, 2$ let $u_c \colon A \to B \times \{0\} \times \{c\}$ be the injective map given by the bijection. The elements $x, \sigma(x), \sigma^2(x), \dots$ are pairwise different for every $x$. So for any maps $h_1, h_2, \dots$ from $A$ to $A$ one can define $*$ in such a way that

$$x * x = \sigma(x), \qquad x * \sigma^k(x) = h_k(x) \ \text{ for } k \ge 1, \qquad u_1(x) * u_2(y) = q(x, y)$$

for all $x, y \in A$, because no pair occurs in two of these prescriptions with different values. Then every $h_k$ is a term operation, since $\sigma^k(x)$ is obtained from $x$ by $k$ squarings. With $h_1 = u_1$ and $h_2 = u_2$ also $q$ is a term operation. Iterating $q$ gives an injective term operation $A^n \to A$ for each $n \ge 2$, and for $n = 1$ one takes the identity map. Hence each $f_i$ is such an injective operation followed by a suitable map $A \to A$, and these maps are taken as $h_3, h_4, \dots$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Sierpiński's article for the composition of functions of several variables from functions of two variables, compare the statement with it and give the place. Look also for a source that states it for one binary operation.

## Depends on

- [Operation of finite arity on a set](../../../../SetTheory/sets-functions-relations/finitary-operation.md)
- [Terms of a first-order language](../../../algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)
- [Evaluation of terms in a structure](../../../algebraic-identities/undecidable-properties-of-finite-algebras/evaluation-of-first-order-terms.md)

## Proof depends on

- [Multiplying two infinite sizes](../../../../SetTheory/cardinal-arithmetic/products-of-infinite-cardinals/multiplying-two-infinite-sizes.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)

## Sources

- W. Sierpiński, *Sur les fonctions de plusieurs variables*, *Fundamenta Mathematicae* 33 (1945), 169–173 (not read; unverified).
