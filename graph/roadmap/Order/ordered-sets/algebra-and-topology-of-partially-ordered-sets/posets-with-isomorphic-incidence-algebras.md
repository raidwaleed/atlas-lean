# Locally finite posets with isomorphic incidence algebras

Let $K$ be a field. A [partially ordered set](../preorders-partial-orders-and-bounds/partial-order.md) $P$ is *locally finite* if for all $x \le y$ in $P$ the interval $\{ z \in P : x \le z \le y \}$ is finite. The *incidence algebra* $I(P)$ of a locally finite poset $P$ over $K$ is the set of all functions $f$ that assign an element $f(x, y)$ of $K$ to each pair $(x, y)$ of elements of $P$ with $x \le y$. Addition and multiplication by elements of $K$ are pointwise, and the product is

$$(fg)(x, y) = \sum_{x \le z \le y} f(x, z)\, g(z, y).$$

It is an associative $K$-algebra. Its identity element is the function $\delta$ with $\delta(x, x) = 1$ for all $x$ and $\delta(x, y) = 0$ for $x < y$.

Let $P$ and $Q$ be locally finite posets. If $I(P)$ and $I(Q)$ are isomorphic as $K$-algebras, then $P$ and $Q$ are isomorphic as partially ordered sets, that is, there is a bijection $\sigma \colon P \to Q$ such that $x \le y$ if and only if $\sigma(x) \le \sigma(y)$.

## Expansion

A function $f \in I(P)$ is invertible if and only if $f(x, x) \ne 0$ for all $x$. It follows that the Jacobson radical of $I(P)$ is the ideal $J(P)$ of the functions that vanish at all pairs $(x, x)$, and the quotient $I(P)/J(P)$ is the algebra of all functions from $P$ to $K$, with pointwise operations. For $x \in P$ let $e_x \in I(P)$ have the value $1$ at $(x, x)$ and $0$ elsewhere. The classes of the $e_x$ are the minimal nonzero idempotents of the quotient. So an isomorphism $\varphi \colon I(P) \to I(Q)$ gives a bijection $\sigma \colon P \to Q$ such that $\varphi(e_x)$ and $e_{\sigma(x)}$ are congruent modulo $J(Q)$. Two idempotents $e$ and $f$ that are congruent modulo the Jacobson radical are conjugate, by the invertible element $fe + (1 - f)(1 - e)$. Finally, $x \le y$ holds in $P$ if and only if $e_x I(P) e_y \ne 0$. This condition is preserved by $\varphi$, and it does not change when the two idempotents are replaced by conjugates. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Stanley's article for the theorem that the incidence algebra determines the poset, compare the statement with it and give the place.

## Depends on

- [Partially ordered set](../preorders-partial-orders-and-bounds/partial-order.md)
- [Field](../../../Algebra/rings-and-fields/field.md)

## Proof depends on

None.

## Sources

- R. P. Stanley, *Structure of incidence algebras and their automorphism groups*, Bulletin of the American Mathematical Society 76 (1970), 1236–1239 (not read; unverified).
