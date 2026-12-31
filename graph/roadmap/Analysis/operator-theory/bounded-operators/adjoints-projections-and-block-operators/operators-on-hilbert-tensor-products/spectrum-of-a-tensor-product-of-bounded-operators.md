# Brown–Pearcy theorem: the spectrum of a tensor product of two bounded operators on complex Hilbert spaces is the product of their spectra

Let $H$ and $K$ be nonzero complex Hilbert spaces and let $H \otimes K$ be their Hilbert tensor product, that is, the completion of the algebraic tensor product for the [inner product](../../../../hilbert-spaces/inner-products-of-pure-tensors/the-inner-product-on-two-pure-tensors.md) with $\langle x \otimes y, x' \otimes y' \rangle = \langle x, x' \rangle \langle y, y' \rangle$. For bounded linear operators $A$ on $H$ and $B$ on $K$ let $A \otimes B$ be the [bounded linear operator on $H \otimes K$](../../../../hilbert-spaces/hilbert-tensor-products/map-lcompletion.md) with $(A \otimes B)(x \otimes y) = A x \otimes B y$ for $x \in H$ and $y \in K$. The spectrum $\sigma(T)$ of a bounded linear operator $T$ is the set of the $\lambda \in \mathbb{C}$ for which $T - \lambda I$ has no bounded inverse defined on the whole space. Then

$$
\sigma(A \otimes B) = \{ \lambda \mu : \lambda \in \sigma(A), \ \mu \in \sigma(B) \} .
$$

## Remarks

See [When tensor sums and products need no closure of their spectral images](closed-spectral-images-for-sums-and-tensor-products.md) for two bounded self-adjoint operators on separable spaces.

## Expansion

Write $S = A \otimes I$ and $T = I \otimes B$. Tensor products of operators are multiplied factor by factor, so $S T = T S = A \otimes B$.

*Step 1: every $\nu \in \sigma(A \otimes B)$ is $\lambda \mu$ with $\lambda \in \sigma(A)$ and $\mu \in \sigma(B)$.* Let $\mathcal{C}$ be the set of the bounded operators on $H \otimes K$ that commute with every bounded operator commuting with both $S$ and $T$. It is a norm-closed algebra that contains $I$, $S$ and $T$. It is commutative: an element of $\mathcal{C}$ commutes with $S$ and $T$, because these two commute with $S$ and $T$, and so every other element of $\mathcal{C}$ commutes with it. If an element of $\mathcal{C}$ has a bounded inverse, the inverse is in $\mathcal{C}$. So $S T - \nu I$ is not invertible in the commutative complex Banach algebra $\mathcal{C}$. By Gelfand's theory (a noninvertible element lies in a maximal ideal, and by the Gelfand–Mazur theorem a maximal ideal is the kernel of a character) there is an algebra homomorphism $\chi : \mathcal{C} \to \mathbb{C}$ with $\chi(I) = 1$ and $\chi(S T) = \nu$. Put $\lambda = \chi(S)$ and $\mu = \chi(T)$, so that $\nu = \lambda \mu$. Since $\chi(S - \lambda I) = 0$, the operator $S - \lambda I = (A - \lambda I) \otimes I$ is not invertible. If $A - \lambda I$ had a bounded inverse $R$, then $R \otimes I$ would be an inverse of it. So $\lambda \in \sigma(A)$, and $\mu \in \sigma(B)$ in the same way.

*Step 2: four facts on a bounded operator $V$ on a nonzero complex Hilbert space $L$.* Call $\lambda$ an approximate eigenvalue of $V$ if there are unit vectors $x_n$ with $(V - \lambda I) x_n \to 0$.

1. The spectrum $\sigma(V)$ is compact and nonempty, and $\sigma(V^*)$ is the set of the $\overline{\lambda}$ with $\lambda \in \sigma(V)$.
2. An approximate eigenvalue of $V$ is in $\sigma(V)$.
3. If $\lambda \in \sigma(V)$, then $\lambda$ is an approximate eigenvalue of $V$ or $\overline{\lambda}$ is one of $V^*$. Otherwise there is $c > 0$ with $\|(V - \lambda I) x\| \ge c \|x\|$ and $\|(V - \lambda I)^* x\| \ge c \|x\|$ for all $x \in L$. By the first bound $V - \lambda I$ is injective and has a closed range. A vector orthogonal to this range is in the kernel of $(V - \lambda I)^*$, so it is $0$ by the second bound. So $V - \lambda I$ is bijective, and its inverse has norm at most $1/c$, against $\lambda \in \sigma(V)$.
4. If $\lambda$ is a boundary point of $\sigma(V)$, then $\lambda$ is an approximate eigenvalue of $V$ and $\overline{\lambda}$ is one of $V^*$. By fact 1 it is enough to prove the first part. Choose $\lambda_n \notin \sigma(V)$ with $\lambda_n \to \lambda$ and put $R_n = (V - \lambda_n I)^{-1}$. Since $\sigma(V)$ is closed, $\lambda \in \sigma(V)$, so $V - \lambda I = (V - \lambda_n I)(I + (\lambda_n - \lambda) R_n)$ is not invertible. By the Neumann series $|\lambda_n - \lambda| \, \|R_n\| \ge 1$, and so $\|R_n\| \to \infty$. Choose unit vectors $y_n$ with $\|R_n y_n\| \ge \frac12 \|R_n\|$, which is positive, and put $x_n = R_n y_n / \|R_n y_n\|$. Then $\|(V - \lambda I) x_n\| \le 1/\|R_n y_n\| + |\lambda_n - \lambda| \to 0$.

*Step 3: a pair of approximate eigenvalues.* Let $\lambda$ be an approximate eigenvalue of $A$ and $\mu$ one of $B$, with unit vectors $x_n$ and $y_n$. Then $x_n \otimes y_n$ is a unit vector and

$$
(A \otimes B - \lambda \mu I)(x_n \otimes y_n) = (A - \lambda I) x_n \otimes B y_n + \lambda x_n \otimes (B - \mu I) y_n \to 0 ,
$$

so $\lambda \mu \in \sigma(A \otimes B)$ by fact 2. If instead $\overline{\lambda}$ is an approximate eigenvalue of $A^*$ and $\overline{\mu}$ one of $B^*$, then in the same way $\overline{\lambda \mu} \in \sigma(A^* \otimes B^*) = \sigma((A \otimes B)^*)$, so $\lambda \mu \in \sigma(A \otimes B)$ by fact 1. So by facts 3 and 4, $\lambda \mu \in \sigma(A \otimes B)$ whenever $\lambda \in \sigma(A)$, $\mu \in \sigma(B)$ and at least one of the two is a boundary point of its spectrum.

*Step 4: $\lambda \mu \in \sigma(A \otimes B)$ for all $\lambda \in \sigma(A)$ and $\mu \in \sigma(B)$.* Suppose first that $\lambda = 0$. The set $\sigma(B)$ is compact and nonempty, so it has a boundary point $\beta$, and $\lambda \mu = 0 = \lambda \beta \in \sigma(A \otimes B)$ by step 3. The case $\mu = 0$ is the same with $A$ and $B$ exchanged.

Now let $\lambda \ne 0$ and $\mu \ne 0$. Let $J$ be the set of the $t \ge 1$ such that $s \lambda \in \sigma(A)$ and $s^{-1} \mu \in \sigma(B)$ for every $s \in [1, t]$. It contains $1$, and it is bounded because $\sigma(A)$ is bounded. Let $t$ be its supremum. The spectra are closed, so $t \lambda \in \sigma(A)$ and $t^{-1} \mu \in \sigma(B)$. If $t \lambda$ were an interior point of $\sigma(A)$ and $t^{-1} \mu$ one of $\sigma(B)$, then $J$ would contain numbers larger than $t$. So at least one of them is a boundary point, and step 3 gives $\lambda \mu = (t \lambda)(t^{-1} \mu) \in \sigma(A \otimes B)$.

This is the proof, and it is not part of the statement.

- Source-check: look in Brown and Pearcy's article for the theorem on the spectrum of a tensor product, compare the statement with it and give the place.
- A good expansion also links a page stating that, in a commutative complex Banach algebra with identity, every element that is not invertible is in the kernel of an algebra homomorphism to $\mathbb{C}$ with value $1$ at the identity.

## Depends on

- [The inner product on two pure tensors](../../../../hilbert-spaces/inner-products-of-pure-tensors/the-inner-product-on-two-pure-tensors.md)
- [Completed tensor map of two bounded operators](../../../../hilbert-spaces/hilbert-tensor-products/map-lcompletion.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Multiplication of completed tensor endomorphisms](../../../../hilbert-spaces/hilbert-tensor-products/map-lcompletion-mul.md)
- [Identity maps on the tensor completion](../../../../hilbert-spaces/hilbert-tensor-products/map-lcompletion-id-id.md)
- [Additivity in the first completed operator tensor factor](../../../../hilbert-spaces/hilbert-tensor-products/map-lcompletion-add-left.md) and [Scalar linearity in the first completed operator tensor factor](../../../../hilbert-spaces/hilbert-tensor-products/map-lcompletion-smul-left.md), for $S - \lambda I = (A - \lambda I) \otimes I$
- [Additivity in the second completed operator tensor factor](../../../../hilbert-spaces/hilbert-tensor-products/map-lcompletion-add-right.md) and [Scalar linearity in the second completed operator tensor factor](../../../../hilbert-spaces/hilbert-tensor-products/map-lcompletion-smul-right.md), for $T - \mu I = I \otimes (B - \mu I)$
- [Adjoint of a completed tensor operator](adjoint-map-lcompletion.md)
- [Adjoint of a bounded operator between Hilbert spaces](../hilbert-adjoint-operator.md)
- [Spectral radius formula in a complex Banach algebra](../../../../operator-algebras/banach-algebras-and-functional-calculus/spectral-radius-formula.md), for the statement that the spectrum is nonempty and compact
- [Approximate eigenvalue of an operator](../../../spectral-theory/approximate-point-spectrum/is-approximate-eigenvalue.md)
- [Epsilon characterization of approximate eigenvalues](../../../spectral-theory/approximate-point-spectrum/is-approximate-eigenvalue-iff-forall-eps.md)
- [Approximate eigenvalues lie in the spectrum](../../../spectral-theory/approximate-point-spectrum/mem-spectrum-of-is-approximate-eigenvalu.md)
- [Closed subspaces as ranges of orthogonal projections](../../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)
- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)

## Sources

- A. Brown and C. Pearcy, "Spectra of tensor products of operators", *Proceedings of the American Mathematical Society* 17 (1966), 162–166 (not read; unverified).
