# Normality and hyponormality of a tensor product of two nonzero bounded operators on Hilbert spaces

Let $H$ and $K$ be Hilbert spaces, both real or both complex, and let $H \otimes K$ be their Hilbert tensor product, that is, the completion of the algebraic tensor product for the [inner product](../../../../hilbert-spaces/inner-products-of-pure-tensors/the-inner-product-on-two-pure-tensors.md) with $\langle x \otimes y, x' \otimes y' \rangle = \langle x, x' \rangle \langle y, y' \rangle$. For bounded linear operators $A$ on $H$ and $B$ on $K$ let $A \otimes B$ be the [bounded linear operator on $H \otimes K$](../../../../hilbert-spaces/hilbert-tensor-products/map-lcompletion.md) with $(A \otimes B)(x \otimes y) = A x \otimes B y$ for $x \in H$ and $y \in K$. A bounded linear operator $T$ on a Hilbert space, with [adjoint](../hilbert-adjoint-operator.md) $T^*$, is called normal when $T^* T = T T^*$, and hyponormal when $T^* T - T T^*$ is a [positive operator](../../positive-operator-hilbert.md), that is, when $\|T^* x\| \le \|T x\|$ for every vector $x$.

If $A \ne 0$ and $B \ne 0$, then

- $A \otimes B$ is hyponormal if and only if $A$ and $B$ are both hyponormal;
- $A \otimes B$ is normal if and only if $A$ and $B$ are both normal.

## Expansion

The two descriptions of a hyponormal operator agree, because $T^* T - T T^*$ is self-adjoint and $\langle (T^* T - T T^*) x, x \rangle = \|T x\|^2 - \|T^* x\|^2$. Write $I$ for the identity of each space. For all bounded operators $A$ on $H$ and $B$ on $K$ we have $(A \otimes B)^* = A^* \otimes B^*$ and $(A \otimes I)(I \otimes B) = (I \otimes B)(A \otimes I) = A \otimes B$.

*Step 1: if $A \otimes B$ is hyponormal, so are $A$ and $B$.* For $x \in H$ and a unit vector $y \in K$ the hypothesis at $x \otimes y$ gives

$$
\|A^* x\| \, \|B^* y\| \le \|A x\| \, \|B y\| \le \|A x\| \, \|B\| .
$$

The supremum of $\|B^* y\|$ over the unit vectors $y$ is $\|B^*\| = \|B\|$, so $\|A^* x\| \, \|B\| \le \|A x\| \, \|B\|$. Since $B \ne 0$, we may divide by $\|B\|$, and $A$ is hyponormal. The same argument with the factors exchanged shows that $B$ is hyponormal, since $A \ne 0$.

*Step 2: if $A$ is hyponormal, so is $A \otimes I$ on $H \otimes K$; if $B$ is hyponormal, so is $I \otimes B$.* An element $z$ of the algebraic tensor product is a finite sum $z = \sum_j x_j \otimes e_j$ with orthonormal vectors $e_j \in K$, by the Gram–Schmidt process in the span of the second factors. So

$$
\|(A \otimes I)^* z\|^2 = \sum_j \|A^* x_j\|^2 \le \sum_j \|A x_j\|^2 = \|(A \otimes I) z\|^2 .
$$

These elements $z$ are dense in $H \otimes K$, and both ends are continuous in $z$, so the inequality holds for every $z \in H \otimes K$. The second part is proved in the same way.

*Step 3: if $A$ and $B$ are hyponormal, so is $A \otimes B$.* By step 2, for every $z \in H \otimes K$,

$$
\begin{aligned}
\|(A \otimes B)^* z\| &= \|(A \otimes I)^* (I \otimes B^*) z\| \le \|(A \otimes I)(I \otimes B^*) z\| \\
&= \|(I \otimes B)^* (A \otimes I) z\| \le \|(I \otimes B)(A \otimes I) z\| = \|(A \otimes B) z\| .
\end{aligned}
$$

*Step 4: normal operators.* A bounded operator $T$ is normal if and only if $T$ and $T^*$ are hyponormal. For if both are, then $\|T x\| = \|T^* x\|$ for every $x$, so the self-adjoint operator $T^* T - T T^*$ has quadratic form $0$, and by polarization it is $0$; the converse is clear. The operators $A^*$ and $B^*$ are nonzero as well. So by steps 1 and 3, applied to $A, B$ and to $A^*, B^*$, the operators $A \otimes B$ and $(A \otimes B)^* = A^* \otimes B^*$ are both hyponormal if and only if $A$, $B$, $A^*$ and $B^*$ are, that is, if and only if $A$ and $B$ are normal.

This is the proof, and it is not part of the statement.

- Source-check: look in Stochel's article for the theorem on hyponormal tensor products and for the one on normal tensor products, compare the statement with them and give the places.

## Depends on

- [The inner product on two pure tensors](../../../../hilbert-spaces/inner-products-of-pure-tensors/the-inner-product-on-two-pure-tensors.md)
- [Completed tensor map of two bounded operators](../../../../hilbert-spaces/hilbert-tensor-products/map-lcompletion.md)
- [Adjoint of a bounded operator between Hilbert spaces](../hilbert-adjoint-operator.md)
- [Positive operator on a real or complex inner product space](../../positive-operator-hilbert.md)

## Proof depends on

- [Adjoint of a completed tensor operator](adjoint-map-lcompletion.md)
- [Multiplication of completed tensor endomorphisms](../../../../hilbert-spaces/hilbert-tensor-products/map-lcompletion-mul.md)
- [Completed tensor map on an algebraic tensor](../../../../hilbert-spaces/hilbert-tensor-products/map-lcompletion-coe.md)

## Sources

- J. Stochel, "Seminormality of operators from their tensor product", *Proceedings of the American Mathematical Society* 124 (1996), 135–140 (not read; unverified).
