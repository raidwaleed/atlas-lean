# Partial particle–hole transformation of the Hubbard model

Let $H(U)$ be the Hubbard Hamiltonian on a finite bipartite lattice $V=A\sqcup B$ with uniform real coupling $U$ and real symmetric hopping only across the partition. Put $\epsilon_x=1$ on $A$ and $\epsilon_x=-1$ on $B$. Use the centered Hamiltonian $H_{\rm c}(U)$, which has the same hopping term but interaction

$$
U\sum_{x\in V}(n_{x\uparrow}-\tfrac12 I)(n_{x\downarrow}-\tfrac12 I).
$$

Here $n_{x\sigma}=c^\dagger_{x\sigma}c_{x\sigma}$ and $I$ denotes the identity. On a sector of fixed electron number $N$, the change from $H(U)$ to $H_{\rm c}(U)$ adds the scalar $-UN/2+U|V|/4$.

There is a unitary transformation acting on the annihilation operators by

$$
c_{x\uparrow}\longmapsto c_{x\uparrow},\qquad
c_{x\downarrow}\longmapsto \epsilon_x c^\dagger_{x\downarrow}.
$$

It preserves the hopping term, sends $H_{\rm c}(U)$ to $H_{\rm c}(-U)$ and exchanges spin with pseudospin. It leaves the up population unchanged and complements the down population in $V$. In particular the sector with $M$ electrons of each spin maps onto the half-filled sector of spin projection $M-|V|/2$, for each integer $0\le M\le |V|$.

## Depends on

- [Quantum Heisenberg and Fermi–Hubbard lattice Hamiltonians](quantum-spin-and-hubbard-lattice-hamiltonians.md)
- [Fermionic creation and annihilation operators](../../../Physics/quantum-mechanics/finite-fermionic-fock-space/fermionic-creation-and-annihilation-operators.md)
- [Electron number and total spin in the Hubbard model](hubbard-spin-sectors.md)
- [Pseudospin on a bipartite Hubbard lattice](hubbard-pseudospin.md)

## Proof depends on

- [Canonical anticommutation relations](../../../Physics/quantum-mechanics/finite-fermionic-fock-space/canonical-anticommutation-relations.md)
- [Spin multiplets of the Hubbard Hamiltonian](hubbard-spin-multiplets.md): conservation of the two populations.

## Sources

- E. H. Lieb, [*The Hubbard Model: Some Rigorous Results and Open Problems*](https://arxiv.org/abs/cond-mat/9311033v2), XI International Congress of Mathematical Physics (1995), arXiv v2, §1, pp. 3–4, (1.2)–(1.5) and intervening discussion (centering, unitaries and generators).
- J. Z. Boretsky, J. R. Cohn and J. K. Freericks, [*Spin and pseudospin towers of the Hubbard model on a bipartite lattice*](https://arxiv.org/abs/1712.02694v1), Int. J. Mod. Phys. B 32 (2018), arXiv v1, §6, p. 11, first two paragraphs (sector correspondence, with the sublattice names interchanged).
