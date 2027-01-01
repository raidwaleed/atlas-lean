# Cellular Potts model

The cellular Potts (Glazier–Graner–Hogeweg) model represents cells as sets of lattice sites carrying a common cell index and evolves the configuration by Metropolis-type index copies driven by a Hamiltonian with adhesion and volume terms. Because new indices are only copied from neighbours, the set of indices present never grows. When the neighbourhood is symmetric and connected, every ordered pair of neighbours is proposed with positive probability and every proposed copy is accepted with positive probability, the modified Metropolis dynamics is an absorbing Markov chain: cells disappear one by one, and the only stationary distributions are concentrated on single-cell configurations.

- [Absorption and metastability of the cellular Potts model](absorption-and-metastability-of-the-cellular-potts-model.md)
