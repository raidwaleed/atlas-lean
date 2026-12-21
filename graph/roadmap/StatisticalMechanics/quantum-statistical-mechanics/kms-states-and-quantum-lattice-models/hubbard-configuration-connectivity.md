# Connectivity of single-spin Hubbard configurations

Let $V$ be a finite nonempty set with real symmetric hopping amplitudes $t_{xy}$, $t_{xx}=0$. Suppose any two sites can be joined by a path of bonds with $t_{xy}\ne0$. Fix $0\le M\le |V|$. On the spinless $M$-fermion space let $K$ be the hopping operator with coefficients $-t_{xy}$ and $\Pi_X$ the occupation projector for the configuration $X\subseteq V$ of size $M$.

For any two configurations $X,Y$ there is a finite sequence of configurations $X=X_0,\ldots,X_r=Y$, consecutive ones distinct, for which

$$
\Pi_{X_r}K\Pi_{X_{r-1}}K\cdots K\Pi_{X_0}\ne 0.
$$

Each step moves one fermion along a bond to an unoccupied site. A sequence with no steps has product $\Pi_X$; this includes the empty and completely filled configurations.

## Depends on

- [Quantum Heisenberg and Fermi–Hubbard lattice Hamiltonians](quantum-spin-and-hubbard-lattice-hamiltonians.md): hopping term for one spin.
- [Fermionic creation and annihilation operators](../../../Physics/quantum-mechanics/finite-fermionic-fock-space/fermionic-creation-and-annihilation-operators.md)
- [Coefficient matrix for equal spin populations](hubbard-coefficient-matrix.md): single-spin space, $K$ and $\Pi_X$.

## Proof depends on

- [Canonical anticommutation relations](../../../Physics/quantum-mechanics/finite-fermionic-fock-space/canonical-anticommutation-relations.md)

## Sources

- J. K. Freericks and E. H. Lieb, [*The ground state of a general electron-phonon Hamiltonian is a spin singlet*](https://arxiv.org/abs/cond-mat/9407026v1), Phys. Rev. B 51 (1995), arXiv v1, §II, pp. 10–12, (2.10)–(2.14), connectivity lemma and proof.
