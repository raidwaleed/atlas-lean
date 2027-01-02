# Even Clifford algebra of a nonsingular ternary quadratic form

Let $K$ be a field of characteristic different from two, let $V$ be a vector space of dimension $3$ over $K$ and let $Q$ be a nonsingular quadratic form on $V$. Let $e_1, e_2, e_3$ be an orthogonal basis of $V$ and $a_i = Q(e_i)$, so that $a_1, a_2, a_3 \ne 0$. In the [Clifford algebra](../../../multilinear-algebra/clifford-algebras/the-algebra-presented-by-a-quadratic-form.md) $C\ell(Q)$, in which $v^2 = Q(v)$ for $v \in V$, put $\omega = e_1 e_2 e_3$, and let $C\ell^+(Q)$ be the [even subalgebra](../../../multilinear-algebra/the-even-clifford-subalgebra/degree-zero-for-the-parity-grading.md).

1. The elements $i = e_1 e_2$, $j = e_2 e_3$ and $k = ij$ satisfy

    $$i^2 = -a_1 a_2, \qquad j^2 = -a_2 a_3, \qquad ij = -ji,$$

    and $1, i, j, k$ is a basis of $C\ell^+(Q)$. So $C\ell^+(Q)$ is the quaternion algebra over $K$ with parameters $-a_1 a_2$ and $-a_2 a_3$.
2. Let $N$ be the [reduced norm](../../../../Algebra/not-yet-classified/class-set-hecke/nrd.md) of this quaternion algebra and $C\ell^+(Q)^0$ the span of $i, j, k$, which is the space of elements with [reduced trace](../../../../Algebra/not-yet-classified/class-set-hecke/trd.md) $0$. The map $v \mapsto v\omega$ is a linear isomorphism from $V$ onto $C\ell^+(Q)^0$, and

    $$N(v\omega) = a_1 a_2 a_3\, Q(v) \qquad \text{for all } v \in V.$$

## Expansion

Both claims are computations with $e_r^2 = a_r$ and $e_r e_s = -e_s e_r$ for $r \ne s$: one finds $e_1 \omega = a_1 j$, $e_2 \omega = -k$ and $e_3 \omega = a_3 i$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Voight's book for the even Clifford algebra of a ternary quadratic form and its reduced norm, compare the statement with it and give the place.

## Depends on

- [The algebra presented by a quadratic form](../../../multilinear-algebra/clifford-algebras/the-algebra-presented-by-a-quadratic-form.md)
- [Degree zero for the parity grading](../../../multilinear-algebra/the-even-clifford-subalgebra/degree-zero-for-the-parity-grading.md)
- [Reduced norm](../../../../Algebra/not-yet-classified/class-set-hecke/nrd.md)
- [Reduced trace](../../../../Algebra/not-yet-classified/class-set-hecke/trd.md)

## Proof depends on

- [Diagonalization of quadratic forms](../../diagonalization-of-quadratic-forms.md)
- [Basis of ordered monomials of the Clifford algebra of a free module](basis-of-ordered-monomials.md)

## Sources

- J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer, 2021 (not read; unverified).
- T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics 67, American Mathematical Society, 2005 (not read; unverified).
