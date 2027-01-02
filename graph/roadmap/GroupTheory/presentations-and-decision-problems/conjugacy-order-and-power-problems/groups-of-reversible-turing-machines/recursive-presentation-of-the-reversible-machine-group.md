# Reversible Turing machines form a recursively presented group with decidable word problem

Fix positive integers $d,n,k$, sites $\mathbb Z^d$, alphabet $\Sigma=\{0,\ldots,n-1\}$ and states $Q=\{1,\ldots,k\}$. Let $\mathrm{RTM}(\mathbb Z^d,n,k)$ be the [group of reversible moving-head machines](reversible-turing-machine-group.md) under composition. Let $S$ be the set of the local rules $f$ whose machine $T_f$ is reversible.

A word in $S$ is a finite sequence of letters $f$ and $f^{-1}$ with $f\in S$. Its value is the product, in the order of the letters, of the machines $T_f$ and $T_f^{-1}$ that they stand for. The empty word has the identity as its value. Let $L$ be the set of the words in $S$ whose value is the identity.

The group $\mathrm{RTM}(\mathbb Z^d,n,k)$ has a [presentation](../../finite-generation-and-presentation/generators-and-relations/presented-group.md) with generators $S$, where $f$ stands for $T_f$, and with the words in $L$ as relators. The set of the [codes](number-codes-for-local-rules.md) of the generators and the set of the codes of the relators are both [decidable by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md). A [recursive presentation](../order-and-power-problems/recursive-group-presentation.md) only needs both sets to be computably enumerable. The second set is the word problem of the presentation: to decide from a word in $S$ whether its value is the identity.

## Depends on

- [Reversible Machines](reversible-turing-machine-group.md)
- [Number codes for local rules of moving-head machines](number-codes-for-local-rules.md)
- [Group given by generators and relations](../../finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Equality of moving-head machines is decidable](equality-of-moving-head-machines-is-decidable.md)
- [A local rule for a composite machine can be computed](local-rule-for-a-composite-machine.md)
- [Injectivity and reversibility of moving-head machines are decidable](injectivity-and-reversibility-are-decidable.md)
- [A local rule for the inverse machine can be computed](local-rule-for-the-inverse-machine.md)
- [Is Local id](../is-local-id.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)

## Sources

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176](https://doi.org/10.1017/fms.2025.10118): Section 4.1, Proposition 4.2 with its proof, p. 30; Definition 2.2, p. 7. The number codes are a convention of the linked page.
