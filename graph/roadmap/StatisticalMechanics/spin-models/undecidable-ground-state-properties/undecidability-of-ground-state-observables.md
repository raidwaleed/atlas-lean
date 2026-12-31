# Decision problems for macroscopic observables of periodic Ising ground states

Gu, Weedbrook, Perales and Nielsen encode the run of a cellular automaton in the ground states of [periodic Ising lattices with a prescribed edge](periodic-ising-lattice-observables.md), the edge holding the initial condition, and conclude that macroscopic ground-state observables are undecidable, the magnetization being their first example. The review of Perales-Eceiza et al. presents this as established. Gu et al. treat finite-range correlations and the ground-state degeneracy in the same way, and the correlation length by a separate reduction, from whether the encoded automaton eventually has no live cells.

A statement needs choices that are left open there: how the input is encoded, which ground states are meant, how the density is taken in infinite volume and what holds when the limit does not exist, and which predicate is decided. These choices matter, since one lattice can have ground states with different magnetizations.

## Remarks

Given a bound on the prosperity as in step 2 of the expansion below and a proof that it passes to the magnetization, as in step 3, the construction of Gu et al. supports a decision problem on an inequality, such as whether the magnetization of the simultaneous block minimizers is less than $1/2$. It does not by itself settle the question whether the magnetization equals a given number, which is the form in which Gu et al. put the question. The general theorem of Gu et al. on observables that are averages needs a condition that ties the excluded interval to the range of the block average, since otherwise constant observables, which are decidable, would satisfy its hypotheses.

For finite square lattices Gu and Perales relate these properties to the NP-completeness of the ground-state decision problem, after Barahona: given integer couplings and fields and an integer threshold $E$, does some configuration have energy at most $E$? The threshold is part of the input. For spins in $\{0,1\}$ with no prescribed values, $E=0$ and no additive constant in the energy, the answer is always yes, because the all-zero configuration has energy $0$.

## Depends on

- [Periodic Ising lattices with a prescribed edge](periodic-ising-lattice-observables.md): ground states and their magnetization
- [Simultaneous block minimizers of a periodic Ising lattice](simultaneous-block-minimizers.md)

## Proof depends on

None.

## Expansion

A good expansion fixes one decision problem: the encoding of the edge, the ground states quantified over (including inputs with no simultaneous block minimizer), the limit that defines the density, and the predicate, for instance whether the magnetization is less than $1/2$. It then has pages for the following steps.

1. Ising blocks that implement the update rule of the automaton, a three-way fan-out and a swap, such that every simultaneous block minimizer encodes the run of the automaton from the initial condition on the edge. This step also has to show that the encoded inputs have simultaneous block minimizers, and to say which ground states the reduction covers.
2. A bound on the prosperity of the run, that is, on the proportion of live cells in the space-time boxes over which the magnetization is taken. The bound holds for all large boxes and depends with a margin on the result of an encoded Turing machine, for instance below $1/3$ or above $2/3$. The argument of Gu et al. is for the Game of Life and Life without Death. These automata are two-dimensional, and the encoding of a $d$-dimensional automaton in a $(d+1)$-dimensional lattice places them in three dimensions; the half-plane needs such a bound for a one-dimensional automaton.
3. Large magnifier blocks, whose ground states are all $0$ or all $1$ according to their input, in place of the fan-out blocks, so that the magnetization shows on which side of $1/2$ the prosperity lies, with a proof that every simultaneous block minimizer has a magnetization, that is, that its box densities converge, and that it lies on the same side of $1/2$ as the prosperity.

## Sources

- Mile Gu, Christian Weedbrook, Álvaro Perales and Michael A. Nielsen, "More really is different", *Physica D: Nonlinear Phenomena* 238(9–10), 2009, pp. 835–839, doi:[10.1016/j.physd.2008.12.016](https://doi.org/10.1016/j.physd.2008.12.016); arXiv:0809.0151v1, <https://arxiv.org/abs/0809.0151v1>, the sections "The Approach", "The Cellular Automata Encoding" and "Undecidable Macroscopic Observables" and Appendix A.
- Mile Gu and Álvaro Perales, "Encoding universal computation in the ground states of Ising lattices", *Physical Review E* 86(1), 2012, 011116, doi:[10.1103/PhysRevE.86.011116](https://doi.org/10.1103/PhysRevE.86.011116); arXiv:1204.1084v2, <https://arxiv.org/abs/1204.1084v2>.
- A. Perales-Eceiza, T. Cubitt, M. Gu, D. Pérez-García and M. M. Wolf, "Undecidability in physics: a review", *Physics Reports* 1138, 2025, pp. 1–29, doi:[10.1016/j.physrep.2025.06.004](https://doi.org/10.1016/j.physrep.2025.06.004); arXiv:2410.16532v2, <https://arxiv.org/abs/2410.16532v2>, Section 5.1.1.

## Related topics

- [GROUND STATE OF A PLANAR SPIN GLASS IN A MAGNETIC FIELD is NP-complete](../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/maximum-cut-on-restricted-graph-classes/planar-spin-glass-field-np-complete.md): a decision problem for finite lattices
