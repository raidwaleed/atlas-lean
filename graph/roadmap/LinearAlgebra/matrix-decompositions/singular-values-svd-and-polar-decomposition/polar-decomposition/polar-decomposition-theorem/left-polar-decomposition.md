# Left polar decomposition on a complex Euclidean space

Let $H$ be a finite-dimensional complex inner product space, possibly of dimension zero, and let $Z:H\to H$ be linear. There exist linear operators $P,W:H\to H$, with $P$ positive semidefinite and $W$ unitary, such that

$$
Z=PW.
$$

Here $W^*W=WW^*=I_H$, where $*$ denotes the adjoint and $I_H$ the identity on $H$. No invertibility of $Z$ is required.

## Proof sketch

Apply the [polar decomposition of a complex square matrix](exists-unitary-group-pos-semidef.md) to the matrix of $Z^*$. [Positivity in an orthonormal basis](../../../../../Analysis/operator-theory/bounded-operators/adjoints-projections-and-block-operators/pos-semidef-to-matrix-iff.md) gives the positivity of $P$, and the [adjoint of a composition](../../../../../Analysis/operator-theory/bounded-operators/adjoints-projections-and-block-operators/adjoint-comp.md) the order of the factors.

## Sources

- ATLAS, `Matrix.exists_unitaryGroup_posSemidef` in `MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar` (square matrices, with the unitary factor on the left).
- [J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author's copy of 21 March 2019), Chapter 1, equation (1.158), p. 30][watrous2018theory] (not read; unverified).

[watrous2018theory]: https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf
