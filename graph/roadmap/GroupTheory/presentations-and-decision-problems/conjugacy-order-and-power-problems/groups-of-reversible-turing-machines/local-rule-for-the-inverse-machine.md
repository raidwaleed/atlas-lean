# A local rule for the inverse machine can be computed

Fix positive integers $d,n,k$, sites $\mathbb Z^d$, alphabet $\Sigma=\{0,\ldots,n-1\}$ and states $Q=\{1,\ldots,k\}$. A local rule $f$ with finite read and write windows gives a [moving-head machine](reversible-turing-machine-group.md) $T_f$, which is a map on configurations. The machine $T_f$ is reversible if some local rule $g$, possibly with other windows, satisfies $T_f\circ T_g=T_g\circ T_f=\mathrm{id}$. Then $T_g=T_f^{-1}$.

Some [multi-stack machine computes](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md) in binary a function $c:\mathbb N\to\mathbb N$ with the following values.

- If $a$ is the [code](number-codes-for-local-rules.md) of a local rule $f$ for which $T_f$ is reversible, then $c(a)$ is the code of a local rule $g$ with $T_g=T_f^{-1}$.
- For every other $a$, $c(a)=0$, which is not a code. This includes the codes of the local rules whose machine is not reversible.

## Depends on

- [Reversible Machines](reversible-turing-machine-group.md)
- [Number codes for local rules of moving-head machines](number-codes-for-local-rules.md)
- [Turing computable equals recursive](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md)

## Proof depends on

- [Equality of moving-head machines is decidable](equality-of-moving-head-machines-is-decidable.md)
- [A local rule for a composite machine can be computed](local-rule-for-a-composite-machine.md)
- [Injectivity and reversibility of moving-head machines are decidable](injectivity-and-reversibility-are-decidable.md)
- [Is Local id](../is-local-id.md)

## Sources

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176](https://doi.org/10.1017/fms.2025.10118): Section 4.1, Lemma 4.1, last item, p. 29, with its proof, p. 30. The number codes and the value $0$ are conventions here.
