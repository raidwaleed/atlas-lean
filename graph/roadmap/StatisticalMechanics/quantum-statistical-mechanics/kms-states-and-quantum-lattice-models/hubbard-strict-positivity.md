# Strict positivity of the Hubbard ground-state matrix

Let the finite Hubbard model on $V$ have uniform $U<0$ and real symmetric hopping with zero diagonal. Suppose the graph of nonzero hoppings is connected. Take $0\le M\le |V|$ and a normalized ground state at filling $2M$ with $M$ electrons of each spin and Hermitian coefficient matrix $W$ in the common occupation basis.

Then $|W|=\sqrt{W^2}$ is **positive definite** on the spinless $M$-particle space: $v^\dagger |W|v>0$ for every nonzero vector $v$ there. This is positivity as an operator, not a condition on the signs of its entries.

## Depends on

- [Quantum Heisenberg and Fermi–Hubbard lattice Hamiltonians](quantum-spin-and-hubbard-lattice-hamiltonians.md)
- [Electron number and total spin in the Hubbard model](hubbard-spin-sectors.md)
- [Coefficient matrix for equal spin populations](hubbard-coefficient-matrix.md)

## Proof depends on

- [Spin-reflection positivity in the attractive Hubbard model](hubbard-spin-reflection-positivity.md): $|W|$ still represents a ground state.
- [Connectivity of single-spin Hubbard configurations](hubbard-configuration-connectivity.md): propagation between occupation vectors.

## Sources

- J. K. Freericks, [*Quantum number towers for the Hubbard and Holstein models*](https://arxiv.org/abs/2202.02271v1), in *The Physics and Mathematics of Elliott Lieb* (2022), arXiv v1, §1.4, Theorem 3 and (1.28)–(1.30), and §1.5, p. 18 (Shen's strengthening).
- J. Z. Boretsky, J. R. Cohn and J. K. Freericks, [*Spin and pseudospin towers of the Hubbard model on a bipartite lattice*](https://arxiv.org/abs/1712.02694v1), Int. J. Mod. Phys. B 32 (2018), arXiv v1, §3, pp. 7–8, (12)–(13) and the final paragraph on the kernel of $|W|$ (bipartite case).
