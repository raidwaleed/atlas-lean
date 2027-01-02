# Coefficient matrix for equal spin populations

In the finite Hubbard model on $V$, fix $M$ electrons of each spin, $0\le M\le |V|$. Use the same ordered occupation basis in both copies of the $M$-particle space of spinless fermions. Its labels are the $M$-element subsets of $V$. Let $|X,Y\rangle$ denote the occupation vector with up spins at $X$ and down spins at $Y$, using the up creation operators first and then the down creation operators, each group in the fixed site order.

The coefficient matrix $W$ of a state $\psi$ is the complex square matrix of size $\binom{|V|}{M}$ given by

$$
\psi=\sum_{X,Y}W_{XY}|X,Y\rangle.
$$

Regard $W$ as an operator on the single-spin space. On that space denote the matrices of the hopping energy and the occupation at $x$ by

$$
K= -\sum_{x,y\in V}t_{xy}a_x^\dagger a_y,\qquad L_x=a_x^\dagger a_x,
$$

where $a_x$ annihilates a spinless fermion at $x$ and $t$ is the real symmetric hopping matrix with zero diagonal. For a configuration $X$, write $\Pi_X=\prod_{x\in X}L_x$ for its occupation projector. Empty products act as the identity.

## Depends on

- [Quantum Heisenberg and Fermi–Hubbard lattice Hamiltonians](quantum-spin-and-hubbard-lattice-hamiltonians.md)
- [Electron number and total spin in the Hubbard model](hubbard-spin-sectors.md)
- [Fermionic creation and annihilation operators](../../../Physics/quantum-mechanics/finite-fermionic-fock-space/fermionic-creation-and-annihilation-operators.md)

## Proof depends on

None.

## Sources

- J. K. Freericks and E. H. Lieb, [*The ground state of a general electron-phonon Hamiltonian is a spin singlet*](https://arxiv.org/abs/cond-mat/9407026v1), Phys. Rev. B 51 (1995), arXiv v1, §II, pp. 8–10, (2.1)–(2.3) and (2.7)–(2.11), and p. 12 after (2.14). Their hopping coefficient is denoted here by $-t_{xy}$.
- H. Tasaki, [*The Hubbard Model: Introduction and Selected Rigorous Results*](https://arxiv.org/abs/cond-mat/9512169v4), J. Phys.: Condens. Matter 10 (1998), arXiv v4, §3.2, (3.7) (order of the two groups of creators).
- J. Z. Boretsky, J. R. Cohn and J. K. Freericks, [*Spin and pseudospin towers of the Hubbard model on a bipartite lattice*](https://arxiv.org/abs/1712.02694v1), Int. J. Mod. Phys. B 32 (2018), arXiv v1, §2, (5)–(7) (matrix notation in the bipartite case).
