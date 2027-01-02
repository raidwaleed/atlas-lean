# Cayley's parametrisation of real orthogonal matrices without the eigenvalue $-1$

Let $n \ge 1$ be an integer and let $I$ be the identity matrix of size $n$. A real $n \times n$ matrix $S$ is skew-symmetric if $S^{\mathsf T} = -S$, and a real $n \times n$ matrix $Q$ is orthogonal if $Q^{\mathsf T} Q = I$.

For every skew-symmetric real $n \times n$ matrix $S$ the matrix $I + S$ is invertible. The map

$$S \mapsto (I - S)(I + S)^{-1}$$

is a bijection from the set of all skew-symmetric real $n \times n$ matrices to the set of all orthogonal real $n \times n$ matrices $Q$ that do not have the eigenvalue $-1$. Its inverse is given by the same formula,

$$Q \mapsto (I - Q)(I + Q)^{-1}.$$

## Expansion

If $S$ is skew-symmetric and $(I + S)x = 0$ for a real vector $x$, then $x^{\mathsf T} x = -x^{\mathsf T} S x = 0$, so $x = 0$. So $I + S$ is invertible. Let $Q = (I - S)(I + S)^{-1}$. The matrices $I - S$ and $I + S$ commute, and the transpose of each of them is the other one, so $Q^{\mathsf T} = (I - S)^{-1}(I + S) = Q^{-1}$. Moreover, $I + Q = 2(I + S)^{-1}$ is invertible, so $-1$ is not an eigenvalue of $Q$, and $I - Q = 2S(I + S)^{-1}$, so $S = (I - Q)(I + Q)^{-1}$. Conversely, let $Q$ be orthogonal without the eigenvalue $-1$, and let $S = (I - Q)(I + Q)^{-1}$. Since $Q^{\mathsf T} = Q^{-1}$, the transpose of $S$ is $(I + Q^{-1})^{-1}(I - Q^{-1}) = (Q + I)^{-1}(Q - I) = -S$. The same computation as before shows that $Q = (I - S)(I + S)^{-1}$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Cayley's article for the expression of the coefficients of an orthogonal substitution by a skew-symmetric array, compare the statement and the signs in the formula with it and give the place.

## Depends on

- [Five equivalent conditions for a real matrix to be orthogonal](../../../../GroupTheory/linear-groups/orthogonal-and-unitary-groups/plane-symmetry-groups/criteria-for-a-real-orthogonal-matrix.md), for orthogonal matrices

## Proof depends on

None.

## Related topics

- [Approximation of real orthogonal matrices by rational orthogonal matrices](rational-orthogonal-matrices.md)

## Sources

- A. Cayley, *Sur quelques propriétés des déterminants gauches*, Journal für die reine und angewandte Mathematik 32 (1846), 119–123 (not read; unverified).
