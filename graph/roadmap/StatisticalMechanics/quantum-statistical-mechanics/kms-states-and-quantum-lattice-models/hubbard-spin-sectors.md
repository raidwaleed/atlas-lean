# Electron number and total spin in the Hubbard model

Let $H(U)$ be the Fermi–Hubbard Hamiltonian on a finite nonempty set $V$ of sites. Use a real symmetric hopping matrix $t$ with zero diagonal: the coefficient of $c^\dagger_{x\sigma}c_{y\sigma}$ is $-t_{xy}$ for either spin $\sigma$. Bonds are the pairs with $t_{xy}\ne0$. The interaction is $U\sum_{x\in V}n_{x\uparrow}n_{x\downarrow}$ with the same real $U$ at every site. Here $c_{x\sigma}$ annihilates an electron, $c^\dagger_{x\sigma}$ creates one and $n_{x\sigma}=c^\dagger_{x\sigma}c_{x\sigma}$.

Write $N_\sigma=\sum_x n_{x\sigma}$ and $\widehat N=N_\uparrow+N_\downarrow$. The $N$-electron sector is the eigenspace of $\widehat N$ for the integer $0\le N\le 2|V|$. In a specified sector, the ground space means the eigenspace at the lowest energy there.

For the three Pauli matrices $\sigma^a$ in the up, down basis, define the spin at a site and the components of total spin by

$$
S_x^a=\tfrac12\sum_{s,s'\in\{\uparrow,\downarrow\}}
 c^\dagger_{xs}(\sigma^a)_{ss'}c_{xs'},\qquad
S^a=\sum_{x\in V} S_x^a\quad(a=1,2,3).
$$

The spin projection $m$ is the eigenvalue of $S^z=S^3=(N_\uparrow-N_\downarrow)/2$. The total spin $S\ge0$ labels the eigenvalue $S(S+1)$ of $\mathbf S^2=\sum_{a=1}^3(S^a)^2$. A singlet has $S=0$.

## Depends on

- [Quantum Heisenberg and Fermi–Hubbard lattice Hamiltonians](quantum-spin-and-hubbard-lattice-hamiltonians.md)
- [Fermionic creation and annihilation operators](../../../Physics/quantum-mechanics/finite-fermionic-fock-space/fermionic-creation-and-annihilation-operators.md)

## Proof depends on

None.

## Sources

- E. H. Lieb, [*The Hubbard Model: Some Rigorous Results and Open Problems*](https://arxiv.org/abs/cond-mat/9311033v2), XI International Congress of Mathematical Physics (1995), arXiv v2, §1, pp. 2–4, (1.1), footnote to (1.2) and (1.4).
- H. Tasaki, [*The Hubbard Model: Introduction and Selected Rigorous Results*](https://arxiv.org/abs/cond-mat/9512169v4), J. Phys.: Condens. Matter 10 (1998), arXiv v4, §§2.1–2.2, (2.1)–(2.8) and p. 7 (spin convention).
- J. K. Freericks and E. H. Lieb, [*The ground state of a general electron-phonon Hamiltonian is a spin singlet*](https://arxiv.org/abs/cond-mat/9407026v1), Phys. Rev. B 51 (1995), arXiv v1, p. 4, (1.3) and condition (i), and §II, pp. 8–10 (attractive case).
