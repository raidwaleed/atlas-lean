# The spectrum of $A \otimes I + I \otimes B$ for bounded operators $A$ and $B$ on complex Hilbert spaces is the sum of their spectra

Let $H$ and $K$ be nonzero complex Hilbert spaces and let $H \otimes K$ be their Hilbert tensor product, that is, the completion of the algebraic tensor product for the [inner product](../../../../hilbert-spaces/inner-products-of-pure-tensors/the-inner-product-on-two-pure-tensors.md) with $\langle x \otimes y, x' \otimes y' \rangle = \langle x, x' \rangle \langle y, y' \rangle$. For bounded linear operators $A$ on $H$ and $B$ on $K$ let $A \otimes B$ be the [bounded linear operator on $H \otimes K$](../../../../hilbert-spaces/hilbert-tensor-products/map-lcompletion.md) with $(A \otimes B)(x \otimes y) = A x \otimes B y$ for $x \in H$ and $y \in K$, and write $I$ for the identity of each space. The spectrum $\sigma(T)$ of a bounded linear operator $T$ is the set of the $\lambda \in \mathbb{C}$ for which $T - \lambda I$ has no bounded inverse defined on the whole space. Then

$$
\sigma(A \otimes I + I \otimes B) = \{ \lambda + \mu : \lambda \in \sigma(A), \ \mu \in \sigma(B) \} .
$$

## Remarks

See [When tensor sums and products need no closure of their spectral images](closed-spectral-images-for-sums-and-tensor-products.md) for self-adjoint operators on separable spaces, at least one of them bounded.

## Expansion

Write $S = A \otimes I$ and $T = I \otimes B$. Tensor products of operators are multiplied factor by factor, so $S T = T S = A \otimes B$.

*Step 1: every $\nu \in \sigma(S + T)$ is $\lambda + \mu$ with $\lambda \in \sigma(A)$ and $\mu \in \sigma(B)$.* Let $\mathcal{C}$ be the set of the bounded operators on $H \otimes K$ that commute with every bounded operator commuting with both $S$ and $T$. It is a norm-closed algebra that contains $I$, $S$ and $T$. It is commutative: an element of $\mathcal{C}$ commutes with $S$ and $T$, because these two commute with $S$ and $T$, and so every other element of $\mathcal{C}$ commutes with it. If an element of $\mathcal{C}$ has a bounded inverse, the inverse is in $\mathcal{C}$. So $S + T - \nu I$ is not invertible in the commutative complex Banach algebra $\mathcal{C}$. By Gelfand's theory (a noninvertible element lies in a maximal ideal, and by the Gelfand–Mazur theorem a maximal ideal is the kernel of a character) there is an algebra homomorphism $\chi : \mathcal{C} \to \mathbb{C}$ with $\chi(I) = 1$ and $\chi(S + T) = \nu$. Put $\lambda = \chi(S)$ and $\mu = \chi(T)$, so that $\nu = \lambda + \mu$. Since $\chi(S - \lambda I) = 0$, the operator $S - \lambda I = (A - \lambda I) \otimes I$ is not invertible. If $A - \lambda I$ had a bounded inverse $R$, then $R \otimes I$ would be an inverse of it. So $\lambda \in \sigma(A)$, and $\mu \in \sigma(B)$ in the same way.

*Step 2: four facts on a bounded operator $V$ on a nonzero complex Hilbert space $L$.* Call $\lambda$ an approximate eigenvalue of $V$ if there are unit vectors $x_n$ with $(V - \lambda I) x_n \to 0$.

1. The spectrum $\sigma(V)$ is compact, and $\sigma(V^*)$ is the set of the $\overline{\lambda}$ with $\lambda \in \sigma(V)$.
2. An approximate eigenvalue of $V$ is in $\sigma(V)$.
3. If $\lambda \in \sigma(V)$, then $\lambda$ is an approximate eigenvalue of $V$ or $\overline{\lambda}$ is one of $V^*$. Otherwise there is $c > 0$ with $\|(V - \lambda I) x\| \ge c \|x\|$ and $\|(V - \lambda I)^* x\| \ge c \|x\|$ for all $x \in L$. By the first bound $V - \lambda I$ is injective and has a closed range. A vector orthogonal to this range is in the kernel of $(V - \lambda I)^*$, so it is $0$ by the second bound. So $V - \lambda I$ is bijective, and its inverse has norm at most $1/c$, against $\lambda \in \sigma(V)$.
4. If $\lambda$ is a boundary point of $\sigma(V)$, then $\lambda$ is an approximate eigenvalue of $V$ and $\overline{\lambda}$ is one of $V^*$. By fact 1 it is enough to prove the first part. Choose $\lambda_n \notin \sigma(V)$ with $\lambda_n \to \lambda$ and put $R_n = (V - \lambda_n I)^{-1}$. Since $\sigma(V)$ is closed, $\lambda \in \sigma(V)$, so $V - \lambda I = (V - \lambda_n I)(I + (\lambda_n - \lambda) R_n)$ is not invertible. By the Neumann series $|\lambda_n - \lambda| \, \|R_n\| \ge 1$, and so $\|R_n\| \to \infty$. Choose unit vectors $y_n$ with $\|R_n y_n\| \ge \frac12 \|R_n\|$, which is positive, and put $x_n = R_n y_n / \|R_n y_n\|$. Then $\|(V - \lambda I) x_n\| \le 1/\|R_n y_n\| + |\lambda_n - \lambda| \to 0$.

*Step 3: a pair of approximate eigenvalues.* Let $\lambda$ be an approximate eigenvalue of $A$ and $\mu$ one of $B$, with unit vectors $x_n$ and $y_n$. Then $x_n \otimes y_n$ is a unit vector and

$$
(S + T - (\lambda + \mu) I)(x_n \otimes y_n) = (A - \lambda I) x_n \otimes y_n + x_n \otimes (B - \mu I) y_n \to 0 ,
$$

so $\lambda + \mu \in \sigma(S + T)$ by fact 2. If instead $\overline{\lambda}$ is an approximate eigenvalue of $A^*$ and $\overline{\mu}$ one of $B^*$, then in the same way $\overline{\lambda + \mu} \in \sigma(A^* \otimes I + I \otimes B^*) = \sigma((S + T)^*)$, so $\lambda + \mu \in \sigma(S + T)$ by fact 1. So by facts 3 and 4, $\lambda + \mu \in \sigma(S + T)$ whenever $\lambda \in \sigma(A)$, $\mu \in \sigma(B)$ and at least one of the two is a boundary point of its spectrum.

*Step 4: $\lambda + \mu \in \sigma(S + T)$ for all $\lambda \in \sigma(A)$ and $\mu \in \sigma(B)$.* Let $J$ be the set of the real $t \ge 0$ such that $\lambda + s \in \sigma(A)$ and $\mu - s \in \sigma(B)$ for every $s \in [0, t]$. It contains $0$, and it is bounded because $\sigma(A)$ is bounded. Let $t$ be its supremum. The spectra are closed, so $\lambda + t \in \sigma(A)$ and $\mu - t \in \sigma(B)$. If $\lambda + t$ were an interior point of $\sigma(A)$ and $\mu - t$ one of $\sigma(B)$, then $J$ would contain numbers larger than $t$. So at least one of them is a boundary point, and step 3 gives $\lambda + \mu = (\lambda + t) + (\mu - t) \in \sigma(S + T)$.

This is the proof, and it is not part of the statement.

- Source-check: look in Reed and Simon's book for the spectrum of $A \otimes I + I \otimes B$, compare the statement with it and give the place.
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
- [Spectral radius formula in a complex Banach algebra](../../../../operator-algebras/banach-algebras-and-functional-calculus/spectral-radius-formula.md), for the statement that the spectrum is compact
- [Approximate eigenvalue of an operator](../../../spectral-theory/approximate-point-spectrum/is-approximate-eigenvalue.md)
- [Epsilon characterization of approximate eigenvalues](../../../spectral-theory/approximate-point-spectrum/is-approximate-eigenvalue-iff-forall-eps.md)
- [Approximate eigenvalues lie in the spectrum](../../../spectral-theory/approximate-point-spectrum/mem-spectrum-of-is-approximate-eigenvalu.md)
- [Closed subspaces as ranges of orthogonal projections](../../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)
- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)

## Related topics

- [Brown–Pearcy theorem: the spectrum of a tensor product of two bounded operators on complex Hilbert spaces is the product of their spectra](spectrum-of-a-tensor-product-of-bounded-operators.md)

## Sources

- M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*, Academic Press, 1978 (not read; unverified).
