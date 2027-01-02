# Maximally entangled states have Hardy probability zero

Let $H_A$ and $H_B$ be finite-dimensional complex Hilbert spaces, $n=\dim H_A\ge1$, and let $\psi\in H_A\otimes H_B$ be a unit vector whose reduced density operator $\operatorname{tr}_B|\psi\rangle\langle\psi|$ on $H_A$ is $I/n$. For $x,y\in\{0,1\}$ let $E^x_0+E^x_1=I$ on $H_A$ and $F^y_0+F^y_1=I$ on $H_B$ be two-outcome measurements given by positive operators; they need not be projective.

If the behaviour $P(a,b\mid x,y)=\langle\psi,(E^x_a\otimes F^y_b)\psi\rangle$ satisfies [Hardy's conditions](hardy-conditions.md), then its Hardy probability $P(1,1\mid0,0)$ is $0$.

There is no condition on the dimension of $H_B$ other than $\dim H_B\ge n$, which the assumption on $\psi$ implies.

## Depends on

- [Hardy's conditions and the Hardy probability](hardy-conditions.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md), for the reduced density operator

## Proof depends on

- [Schmidt decomposition](../schmidt-decomposition.md)
- [Local correlations on the maximally entangled state and the transpose trick](../pauli-groups-and-clifford-observables/maximally-entangled-correlations-transpose-trick.md), for the behaviour as a trace of a product
- For positive operators $A,B$ on a finite-dimensional space, $\operatorname{tr}(AB)=0$ implies $AB=0$, with the cyclic identity $\operatorname{tr}(B^{1/2}AB^{1/2})=\operatorname{tr}(AB)$ from [the trace of a product in either order](../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace-mul-comm.md)

## Expansion

Compare the statement for two qubits with the paragraph after equation (1) of the second article cited below.

## Sources

- L. Hardy, "Nonlocality for two particles without inequalities for almost all entangled states", Physical Review Letters 71 (1993), 1665–1668, https://doi.org/10.1103/PhysRevLett.71.1665 (not read; unverified): background, for the exception of the maximally entangled states.
- R. Rabelo, L. Y. Zhi and V. Scarani, "Device-independent bounds for Hardy's experiment", Physical Review Letters 109 (2012), 180401, https://doi.org/10.1103/PhysRevLett.109.180401; arXiv:1205.3280v2, equation (1) and the paragraph after it (not read; unverified).
- The statement in this form and its proof are derived here.
