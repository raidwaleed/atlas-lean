# Special orthogonal real matrices as exponentials of skew-symmetric matrices

Let $n \ge 1$ be an integer, and let $Q$ be a real $n \times n$ matrix with $Q^{\mathsf T} Q = I$ and $\det Q = 1$. Then there is a real $n \times n$ matrix $S$ with $S^{\mathsf T} = -S$ and

$$Q = e^{S} = \sum_{k=0}^{\infty} \frac{S^k}{k!}.$$

The matrix $S$ is not claimed to be unique.

## Expansion

There is a real orthogonal matrix $P$ such that $P^{\mathsf T} Q P$ is block diagonal with blocks $1$, $-1$ and plane rotation matrices. The plane rotation matrices have determinant $1$ and $\det Q = 1$, so the number of blocks $-1$ is even. After a permutation of the basis the blocks $-1$ form pairs, and each pair is the plane rotation matrix for the angle $\pi$. The plane rotation matrix for the angle $\theta$ is the exponential of the skew-symmetric matrix

$$\begin{pmatrix} 0 & -\theta \\ \theta & 0 \end{pmatrix},$$

and the block $1$ is the exponential of the block $0$. So, for a suitable orthogonal matrix $P$, the matrix $P^{\mathsf T} Q P$ is the exponential of a skew-symmetric block diagonal matrix $B$. Then $S = P B P^{\mathsf T}$ is skew-symmetric, and $e^S = P e^B P^{\mathsf T} = Q$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Gantmacher's book for the representation of a real orthogonal matrix with determinant one as an exponential, compare the statement with it and give the place.

## Depends on

- [Special orthogonal group of matrices](../../../../GroupTheory/linear-groups/orthogonal-and-unitary-groups/special-orthogonal-group.md)
- [Exponential of a complex square matrix](../../../../Analysis/complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md)

## Proof depends on

- [Normal form of an orthogonal matrix](../../../eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/normal-form-of-orthogonal-transformations/exists-mem-orthogonal-group-transpose-mu.md)
- [Real planar rotation matrices](../../rotation-matrices/real-planar-rotation-matrices.md)
- [Identities of planar rotation matrices](../../rotation-matrices/rotation-matrix-identities.md)

## Related topics

- [Rodrigues' formula and exponential coordinates of rotations](../../../../Physics/classical-mechanics/robot-kinematics/rodrigues-formula-and-exponential-coordinates-of-rotations.md)

## Sources

- F. R. Gantmacher, *The Theory of Matrices*, Volume 1, Chelsea Publishing Company, 1959 (not read; unverified).
