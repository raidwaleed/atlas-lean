# A local rule for a composite machine can be computed

Fix positive integers $d,n,k$, sites $\mathbb Z^d$, alphabet $\Sigma=\{0,\ldots,n-1\}$ and states $Q=\{1,\ldots,k\}$. A local rule $f$ with finite read and write windows gives a [moving-head machine](reversible-turing-machine-group.md) $T_f$, which is a map on configurations.

Some [multi-stack machine computes](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md) in binary a function $c:\mathbb N\to\mathbb N$ with the following values.

- If $a$ is the [code](number-codes-for-local-rules.md) of a pair $(f,g)$ of local rules, then $c(a)$ is the code of a local rule $h$ with $T_h=T_f\circ T_g$. This is the machine that applies $T_g$ first.
- If $a$ is not the code of a pair of local rules, then $c(a)=0$, which is not a code.

The windows of $f$ and $g$ may differ, and the two machines need not be reversible.

## Depends on

- [Reversible Machines](reversible-turing-machine-group.md)
- [Number codes for local rules of moving-head machines](number-codes-for-local-rules.md)
- [Turing computable equals recursive](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md)

## Proof depends on

- [Comp](../comp.md)

## Sources

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176](https://doi.org/10.1017/fms.2025.10118): Section 4.1, Lemma 4.1, second item, p. 29. The number codes and the value $0$ are conventions here.
