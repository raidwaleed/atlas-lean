# Equality of moving-head machines is decidable

Fix positive integers $d,n,k$, sites $\mathbb Z^d$, alphabet $\Sigma=\{0,\ldots,n-1\}$ and states $Q=\{1,\ldots,k\}$. A local rule $f$ with finite read and write windows gives a [moving-head machine](reversible-turing-machine-group.md) $T_f$, which is a map on configurations.

One can decide from two local rules $f$ and $g$ whether $T_f=T_g$. Precisely, the set of the [codes](number-codes-for-local-rules.md) of all pairs $(f,g)$ of local rules with $T_f=T_g$ is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md). The windows of $f$ and $g$ may differ.

## Depends on

- [Reversible Machines](reversible-turing-machine-group.md)
- [Number codes for local rules of moving-head machines](number-codes-for-local-rules.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)

## Sources

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176](https://doi.org/10.1017/fms.2025.10118): Section 4.1, Lemma 4.1, first item, with its proof, p. 29. The number codes are a convention of the linked page.
