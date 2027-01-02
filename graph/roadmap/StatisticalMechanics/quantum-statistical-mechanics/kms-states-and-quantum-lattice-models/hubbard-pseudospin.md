# Pseudospin on a bipartite Hubbard lattice

Let $V=A\sqcup B$ be a finite nonempty set of Hubbard sites, with real symmetric hopping only between the two parts. Write $\epsilon_x=1$ on $A$ and $\epsilon_x=-1$ on $B$. Let $c^\dagger_{x\sigma}$ create a fermion of spin $\sigma$ at $x$, and let $\widehat N$ count all electrons.

The pseudospin generators are

$$
J^z=\tfrac12(\widehat N-|V|I),\qquad
J^+=\sum_{x\in V}\epsilon_x c^\dagger_{x\uparrow} c^\dagger_{x\downarrow},\qquad
J^-=(J^+)^\dagger,
$$

where $I$ is the identity on the fermionic Fock space. Total pseudospin $J$ is the spin label for this second $SU(2)$ action, using the same angular momentum convention as for physical spin. Its projection, the eigenvalue of $J^z$, measures the departure from half filling in units of two electrons.

## Depends on

- [Quantum Heisenberg and Fermi–Hubbard lattice Hamiltonians](quantum-spin-and-hubbard-lattice-hamiltonians.md)
- [Electron number and total spin in the Hubbard model](hubbard-spin-sectors.md)
- [Fermionic creation and annihilation operators](../../../Physics/quantum-mechanics/finite-fermionic-fock-space/fermionic-creation-and-annihilation-operators.md)

## Proof depends on

None.

## Sources

- E. H. Lieb, [*The Hubbard Model: Some Rigorous Results and Open Problems*](https://arxiv.org/abs/cond-mat/9311033v2), XI International Congress of Mathematical Physics (1995), arXiv v2, §1, p. 4, (1.4)–(1.5) and the description of the two spin actions.
