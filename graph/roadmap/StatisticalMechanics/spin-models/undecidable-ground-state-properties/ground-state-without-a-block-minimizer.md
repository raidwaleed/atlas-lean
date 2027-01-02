# A periodic Ising lattice with a ground state and no simultaneous block minimizer

Consider the [periodic Ising lattice with a prescribed edge](periodic-ising-lattice-observables.md) with $K=2$, block Hamiltonian

$$
H_2(\sigma)=\sigma_{(0,0)}-2\,\sigma_{(1,0)}
$$

and edge configuration $e(n)=1$ for every $n\in\mathbb Z$. The configuration equal to $1$ at every site is a ground state, and the lattice has no [simultaneous block minimizer](simultaneous-block-minimizers.md).

## Depends on

- [Periodic Ising lattices with a prescribed edge](periodic-ising-lattice-observables.md): the lattice and its ground states
- [Simultaneous block minimizers of a periodic Ising lattice](simultaneous-block-minimizers.md)

## Proof depends on

None.

## Proof sketch

The minimum of $H_2$ is $-2$, attained exactly by the $\sigma$ with $\sigma_{(0,0)}=0$ and $\sigma_{(1,0)}=1$. The copies $C_{0,0}$ and $C_{1,0}$ share the site $(1,0)$, which is the site $(1,0)$ of the first block and the site $(0,0)$ of the second. A simultaneous block minimizer would have both the spin $1$ and the spin $0$ there.

Every site of the half-plane is the site $(0,0)$ of exactly one copy and the site $(1,0)$ of exactly one copy. A spin $1$ therefore contributes $1-2=-1$ to the energy, and changing finitely many spins of the all-one configuration to $0$ raises the energy by the number of changed sites.

## Related topics

- [Simultaneous block minimizers of a periodic Ising lattice are ground states](simultaneous-block-minimizers-are-ground-states.md)
