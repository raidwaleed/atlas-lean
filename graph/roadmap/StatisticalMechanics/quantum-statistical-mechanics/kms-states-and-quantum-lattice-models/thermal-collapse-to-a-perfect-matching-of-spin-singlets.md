# Thermal collapse to a perfect matching of spin singlets

Let $d \ge 1$ and $L \ge 4$ be integers with $L$ even, and let $S \in \{\frac12,1,\frac32,\dots\}$.
Use the [Heisenberg antiferromagnet with edge-dependent couplings](staggered-order-for-edge-dependent-couplings.md)
on the torus $T_L = (\mathbb Z/L\mathbb Z)^d$. Let $M$ be a set of nearest-neighbor edges
such that each site belongs to exactly one edge of $M$. For $t \ge 1$, give the edges of $M$
coupling $t$ and all other edges coupling $1$. Write $H_t$ for the resulting Hamiltonian.

For fixed $0 < \beta < \infty$, let $\rho_{\beta,t}$ be $e^{-\beta H_t}$ divided by its trace.
For $\beta = \infty$, use instead the orthogonal projector onto the lowest eigenspace of $H_t$
divided by its trace. For each $\{x,y\} \in M$, let $P_{xy}$ project orthogonally onto the singlet
of the two spins, the one-dimensional subspace annihilated by all three components of
$\mathbf S_x + \mathbf S_y$.

For every fixed $\beta \in (0,\infty]$, the density matrix converges in trace norm at fixed volume:

$$
\lim_{t \to \infty} \left\|\rho_{\beta,t} - \bigotimes_{\{x,y\}\in M} P_{xy}\right\|_1 = 0 .
$$

## Depends on

- [Heisenberg Hamiltonian and thermal states for edge-dependent couplings](staggered-order-for-edge-dependent-couplings.md)
- [Density matrices, pure states and reduced states](../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Trace norm and trace distance](../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/trace-norm-and-trace-distance.md)

## Proof depends on

- [Clebsch–Gordan decomposition for SU(2)](../../../RepresentationTheory/lie-and-topological-representations/representations-of-compact-groups/representations-of-su2-and-so3/clebsch-gordan.md)
- [Spectral theorem for Hermitian matrices](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md)
- [Weyl's perturbation inequality](../../../Analysis/operator-theory/eigenvalue-inequalities/weyl-s-eigenvalue-inequalities/weyl-eigenvalue-perturbation-le.md)

## Expansion

Separate the spectrum of $\mathbf S_x \cdot \mathbf S_y$ and the rotation invariance of its singlet
from the estimates for the ground projector and the excited-state weight at finite temperature.

## Sources

- The result is derived here.
