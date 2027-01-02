# Finite-dimensional quantum behaviours of a two-party experiment

Let $X$ and $Y$ be the finite nonempty sets of settings of two parties, and $A$ and $B$ the finite nonempty sets of their outcomes. A *behaviour* is a family of probability distributions $P(\cdot, \cdot \mid x, y)$ on $A \times B$, one for each $(x, y) \in X \times Y$. It is *finite-dimensional quantum* if there are

- finite-dimensional complex Hilbert spaces $H_A$ and $H_B$ and a density operator $\rho$ on $H_A \otimes H_B$,
- for each $x$ positive operators $E^x_a$ on $H_A$, $a \in A$, with $\sum_a E^x_a = I$,
- for each $y$ positive operators $F^y_b$ on $H_B$, $b \in B$, with $\sum_b F^y_b = I$,

such that $P(a, b \mid x, y) = \operatorname{tr}\bigl(\rho\,(E^x_a \otimes F^y_b)\bigr)$ for all $a$, $b$, $x$ and $y$.

The measurements are *projective* when every $E^x_a$ and $F^y_b$ is an orthogonal projection, which may be $0$. The state is *pure* when $\rho = |\psi\rangle\langle\psi|$ for a unit vector $\psi$.

## Depends on

- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md): density operators and pure states, in orthonormal bases of the spaces
- [Positive-operator-valued measurements and the Born rule](../../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md): the measurements, their products and the trace formula

## Proof depends on

None.

## Related topics

- [Two-player nonlocal games: classical and entangled values](../two-player-nonlocal-games-classical-and-entangled-values.md): finite-dimensional tensor-product strategies
- [Quantum correlation sets C_q, C_qs, C_qa and C_qc](../tsirelson-problem-and-connes-embedding/quantum-correlation-sets-q-qs-qa-qc.md): the set $C_q$, defined with pure states and equal local dimensions

## Sources

- N. Brunner, D. Cavalcanti, S. Pironio, V. Scarani and S. Wehner, "Bell nonlocality", Reviews of Modern Physics 86 (2014), 419–478, https://doi.org/10.1103/RevModPhys.86.419, Section II.A.3, equations (12) and (13), p. 425 (for Hilbert spaces of any dimension, and with the same numbers of settings and outcomes for both parties).
