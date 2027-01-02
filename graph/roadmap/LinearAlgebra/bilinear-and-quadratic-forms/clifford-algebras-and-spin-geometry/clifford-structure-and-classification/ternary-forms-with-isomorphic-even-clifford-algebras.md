# Ternary quadratic forms with isomorphic even Clifford algebras

Let $K$ be a field of characteristic different from two, let $V$ and $V'$ be vector spaces of dimension $3$ over $K$, and let $Q$ and $Q'$ be nonsingular quadratic forms on $V$ and $V'$. Let $C\ell^+(Q)$ and $C\ell^+(Q')$ be the [even subalgebras](../../../multilinear-algebra/the-even-clifford-subalgebra/degree-zero-for-the-parity-grading.md) of their [Clifford algebras](../../../multilinear-algebra/clifford-algebras/the-algebra-presented-by-a-quadratic-form.md); they are [quaternion algebras over $K$](even-clifford-algebra-of-a-ternary-form.md).

The $K$-algebras $C\ell^+(Q)$ and $C\ell^+(Q')$ are isomorphic if and only if $Q$ and $Q'$ are similar, that is, if there are a $\lambda \in K^\times$ and a linear isomorphism $f : V \to V'$ with $Q'(f(v)) = \lambda\, Q(v)$ for all $v \in V$.

## Expansion

If $Q'$ is similar to $Q$ with factor $\lambda$, take an orthogonal basis of $V$ and its image in $V'$. The two parameters of the quaternion algebra $C\ell^+(Q')$ are then $\lambda^2$ times those of $C\ell^+(Q)$, and this gives an isomorphic algebra. Conversely, the elements of reduced trace $0$ in a quaternion algebra are $0$ and the elements outside $K$ whose square is in $K$, and the reduced norm of such an element $x$ is $-x^2$. So an isomorphism from $C\ell^+(Q)$ to $C\ell^+(Q')$ is an isometry between the reduced norms on the elements of reduced trace $0$. For each of the two forms this restricted norm is similar to the form itself, so $Q$ and $Q'$ are similar. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Voight's book for the correspondence between ternary quadratic forms up to similarity and quaternion algebras by the even Clifford algebra, compare the statement with it and give the place.

## Depends on

- [Even Clifford algebra of a nonsingular ternary quadratic form](even-clifford-algebra-of-a-ternary-form.md)
- [The algebra presented by a quadratic form](../../../multilinear-algebra/clifford-algebras/the-algebra-presented-by-a-quadratic-form.md)
- [Degree zero for the parity grading](../../../multilinear-algebra/the-even-clifford-subalgebra/degree-zero-for-the-parity-grading.md)

## Proof depends on

- [Even Clifford algebra of a nonsingular ternary quadratic form](even-clifford-algebra-of-a-ternary-form.md)
- [Reduced norm](../../../../Algebra/not-yet-classified/class-set-hecke/nrd.md)
- [Reduced trace](../../../../Algebra/not-yet-classified/class-set-hecke/trd.md)
- [Diagonalization of quadratic forms](../../diagonalization-of-quadratic-forms.md)

## Sources

- J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer, 2021 (not read; unverified).
