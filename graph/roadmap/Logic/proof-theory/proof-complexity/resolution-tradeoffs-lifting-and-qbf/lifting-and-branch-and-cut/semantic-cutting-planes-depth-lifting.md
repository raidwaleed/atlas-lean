# Lifting resolution depth to semantic cutting planes depth

For a CNF formula $F$ with variables $z_1, \dots, z_n$, let $F \circ \mathrm{XOR}_4^n$ be its [four-bit parity lift](four-bit-parity-lift.md), and for an unsatisfiable $F$ let $\mathrm{depth}_{\mathrm{Res}}(F)$ be its [minimum resolution depth](minimum-resolution-depth.md).

**Theorem.** For every unsatisfiable CNF formula $F$, every [semantic cutting planes refutation](semantic-cutting-planes-refutation.md) of $F \circ \mathrm{XOR}_4^n$ of depth $d$ satisfies

$$
\mathrm{depth}_{\mathrm{Res}}(F) \le 2d.
$$

That is,

$$
\mathrm{depth}_{\mathrm{sCP}}(F \circ \mathrm{XOR}_4^n) \ge \tfrac{1}{2}\, \mathrm{depth}_{\mathrm{Res}}(F),
$$

where $\mathrm{depth}_{\mathrm{sCP}}$ is the least depth of a semantic cutting planes refutation, read as $\infty$ if there is none.

See [Semantic cutting planes depth of boundary-expanding parity systems](semantic-cutting-planes-depth-of-parity-systems.md) for a version without the lift.

## Proof sketch

Resolution depth equals the number of rounds that a Prover needs to falsify a clause of $F$ in the Prover–Adversary game. Walk down a semantic cutting planes refutation of $F \circ \mathrm{XOR}_4^n$ from its root and keep a partial assignment that fixes whole blocks of four bits, that is consistent with an optimal Adversary, and under which the current halfspace is good: it contains the point that agrees with the partial assignment on the fixed coordinates and has all free coordinates equal to $\tfrac{1}{2}$. A covering lemma shows that one of the two child halfspaces stays good after at most two more coordinates are fixed. A second lemma shows that a good halfspace stays good when a block with at least two free bits is fixed with a suitable assignment of either parity. So the blocks touched by the new coordinates can be fixed to the values chosen by the Adversary. Each step fixes at most two blocks, so a leaf cannot be reached in fewer than $\mathrm{depth}_{\mathrm{Res}}(F)/2$ steps.

## Sources

- N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, A. Wigderson, "On the power and limitations of branch and cut", *CCC 2021*, LIPIcs 200, doi:10.4230/LIPIcs.CCC.2021.6, arXiv:2102.05019v2 (version read: Section 5.1, Theorem 5.5, the depth-lifting theorem, and the Prover-Adversary characterization of resolution depth).
