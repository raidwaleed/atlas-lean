# Hawkins–Simon condition for a productive input matrix

Let $n \ge 1$, let $A$ be a real $n \times n$ matrix with nonnegative entries, and let $I$ be the identity matrix. For a nonempty set $J \subseteq \{1, \dots, n\}$ the principal minor of $I - A$ on $J$ is the determinant of the submatrix of $I - A$ with rows and columns in $J$. The following are equivalent:

1. $A$ is [productive](../../producer-theory/nonsubstitution-theorem/open-leontief-production-technology.md): there is a vector $x \in \mathbb{R}^n$ with nonnegative entries such that every entry of $x - Ax$ is positive;
2. the $n$ leading principal minors of $I - A$, on the sets $\{1, \dots, k\}$ for $k = 1, \dots, n$, are positive;
3. all principal minors of $I - A$ are positive.

## Remarks

[Productive matrices, spectral radius and the Leontief inverse](../../producer-theory/nonsubstitution-theorem/productive-matrix-spectral-radius-leontief-inverse.md) states two other conditions equivalent to the first one, on the spectral radius of $A$ and on the inverse of $I - A$.

## Expansion

If $x$ is as in the first condition, its restriction to $J$ shows that the submatrix $A_J$ is productive, so $A_J$ has spectral radius less than $1$. Then $\det(I - tA_J)$ is not zero for $0 \le t \le 1$, and it is $1$ at $t = 0$, so it is positive at $t = 1$. Conversely, suppose that the leading principal minors are positive, and argue by induction on $n$, where the case $n = 1$ is clear: eliminate the first $n - 1$ goods with the nonnegative inverse of the leading block; the remaining scalar is the quotient of the last two leading minors, so it is positive, and this gives a vector as in the first condition. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the note of Hawkins and Simon for the condition on the principal minors, compare the statement with it and give the place.

## Depends on

- [Open Leontief production technology](../../producer-theory/nonsubstitution-theorem/open-leontief-production-technology.md)

## Proof depends on

- [Productive matrices, spectral radius and the Leontief inverse](../../producer-theory/nonsubstitution-theorem/productive-matrix-spectral-radius-leontief-inverse.md)

## Sources

- D. Hawkins and H. A. Simon, "Note: Some Conditions of Macroeconomic Stability", *Econometrica* 17 (1949), 245–248 (not read; unverified).
