# Injectivity and reversibility of moving-head machines are decidable

Fix positive integers $d,n,k$, sites $\mathbb Z^d$, alphabet $\Sigma=\{0,\ldots,n-1\}$ and states $Q=\{1,\ldots,k\}$. A local rule $f$ with finite read and write windows gives a [moving-head machine](reversible-turing-machine-group.md) $T_f$, which is a map on configurations. The machine $T_f$ is reversible if some local rule $g$, possibly with other windows, satisfies $T_f\circ T_g=T_g\circ T_f=\mathrm{id}$.

One can decide from $f$ whether $T_f$ is injective, and whether it is reversible. Precisely, the following two sets of natural numbers are [decidable by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md):

1. the [codes](number-codes-for-local-rules.md) of the local rules $f$ for which $T_f$ is injective on configurations;
2. the codes of the local rules $f$ for which $T_f$ is reversible.

## Proof sketch

In the proof of Lemma 4.1 (third and fourth items, pp. 29–30), the source enumerates the local rules $g$ and tests whether $T_f\circ T_g=\mathrm{id}$, and shows that a finite check for collisions within a radius bound decides injectivity. A successful composition test gives surjectivity, which for moving-head machines is equivalent to injectivity and hence to reversibility (Theorem 2.19 and Remark 2.21, p. 14; Corollary 2.5, p. 9).

## Depends on

- [Reversible Machines](reversible-turing-machine-group.md)
- [Number codes for local rules of moving-head machines](number-codes-for-local-rules.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Injectivity and surjectivity coincide for moving-head machines](moving-head-injectivity-criterion.md)
- [Bijective moving-head machines have finite local inverses](bijective-moving-head-machines-have-finite-local-inverses.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)

## Sources

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176](https://doi.org/10.1017/fms.2025.10118): Section 4.1, Lemma 4.1, third and fourth items, p. 29, with their proof, p. 30; Theorem 2.19 and Remark 2.21, p. 14, and Corollary 2.5, p. 9. The number codes are a convention of the linked page.
