# Hardy's conditions and the Hardy probability

Hardy's conditions ask three joint outcomes of a two-party experiment with two binary measurements per party to have probability zero; the Hardy probability is the probability of a fourth joint outcome.

A *behaviour* is a family of probability distributions $P(\cdot, \cdot \mid x, y)$ on $\{0, 1\} \times \{0, 1\}$, one for each pair of settings $x, y \in \{0, 1\}$. Read $P(a, b \mid x, y)$ as the probability that Alice's measurement $A_x$ gives $a$ and Bob's measurement $B_y$ gives $b$.

- The behaviour *satisfies Hardy's conditions* if

$$P(1, 0 \mid 0, 1) = 0, \qquad P(0, 1 \mid 1, 0) = 0, \qquad P(1, 1 \mid 1, 1) = 0.$$

- Its *Hardy probability* is $P(1, 1 \mid 0, 0)$.

With these settings and outcomes, a behaviour can also be [*local*](local-behaviours-of-a-two-party-experiment.md) or [*finite-dimensional quantum*](finite-dimensional-quantum-behaviours-of-a-two-party-experiment.md), as defined on those pages. In the second case $H_A$ and $H_B$ are the Hilbert spaces, $\rho$ is the state, and $E^x_a$ and $F^y_b$ are the operators of the measurements. The measurements can be *projective* and the state can be *pure*.

## Depends on

- [Local behaviours of a two-party experiment](local-behaviours-of-a-two-party-experiment.md)
- [Finite-dimensional quantum behaviours of a two-party experiment](finite-dimensional-quantum-behaviours-of-a-two-party-experiment.md)

## Proof depends on

None.

## Sources

- N. Brunner, D. Cavalcanti, S. Pironio, V. Scarani and S. Wehner, "Bell nonlocality", Reviews of Modern Physics 86 (2014), 419–478, https://doi.org/10.1103/RevModPhys.86.419, Section II.E, equations (40) and (41), p. 434 (there the outcomes $1$ and $0$ are $+1$ and $-1$, and the settings $1$ and $0$ have the numbers $1$ and $2$).
- L. Hardy, "Quantum mechanics, local realistic theories, and Lorentz-invariant realistic theories", Physical Review Letters 68 (1992), 2981–2984, https://doi.org/10.1103/PhysRevLett.68.2981 (not read; unverified).
- L. Hardy, "Nonlocality for two particles without inequalities for almost all entangled states", Physical Review Letters 71 (1993), 1665–1668, https://doi.org/10.1103/PhysRevLett.71.1665 (not read; unverified).
- A. Rai, M. Pivoluska, S. Sasmal, M. Banik, S. Ghosh and M. Plesch, "Self-testing quantum states via nonmaximal violation in Hardy's test of nonlocality", Physical Review A 105 (2022), 052227, https://doi.org/10.1103/PhysRevA.105.052227; arXiv:2112.06595v2, Section II, equations (1a)–(1d), for the labelling of the conditions (not read; unverified).
