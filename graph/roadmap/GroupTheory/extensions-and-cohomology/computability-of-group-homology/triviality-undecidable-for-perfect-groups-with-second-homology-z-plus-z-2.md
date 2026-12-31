# Triviality is undecidable for perfect groups that are trivial or have second homology $\mathbb Z\oplus\mathbb Z/2\mathbb Z$

There is a recursive sequence of [finite presentations](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) $\langle X_i\mid R_i\rangle$, $i\ge1$, of groups $T_i$ with the following properties.

1. Every $T_i$ is perfect, and it is either trivial or satisfies $H_2(T_i,\mathbb Z)\cong\mathbb Z\oplus\mathbb Z/2\mathbb Z$.
2. No algorithm [decides](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) from $i$ whether $T_i$ is trivial.

So no algorithm decides from $i$ whether the [second homology](../../finite-p-groups/schur-multipliers-of-p-groups/schur-multiplier.md) $H_2(T_i,\mathbb Z)$ vanishes, whether it is infinite, or whether it has a nonzero element of finite order. The number of the generators in $X_i$ depends on $i$.

## Depends on

- [The Schur multiplier of a group](../../finite-p-groups/schur-multipliers-of-p-groups/schur-multiplier.md)
- [Finitely presented group](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Triviality of finitely presented groups is undecidable](../../presentations-and-decision-problems/isomorphism-recognition-and-search-problems/markov-properties-of-finite-presentations/triviality-of-finite-presentations-undecidable.md)
- [Abelianization and first Betti number of a finitely presented group are computable](../../presentations-and-decision-problems/isomorphism-recognition-and-search-problems/recognition-of-cyclic-extensions/abelianization-of-a-finite-presentation-is-computable.md), to select the perfect groups
- [Universal central extensions of finitely presented perfect groups are computable](../../presentations-and-decision-problems/isomorphism-recognition-and-search-problems/search-problems-for-finite-presentations/universal-central-extensions-of-perfect-groups-are-computable.md), to make them super-perfect
- [A perfect group with second homology $\mathbb Z\oplus\mathbb Z/2\mathbb Z$ from a super-perfect group](perfect-groups-with-second-homology-z-plus-z-2.md)

## Related results

- [No algorithm decides whether the second homology of a finitely presented group vanishes](gordon-undecidability-of-vanishing-second-homology.md), with one finite set of generators for the whole sequence

## Expansion

The statement and its proof are derived here from the pages listed above. Those on the abelianization and on universal central extensions are still to expand.

## Sources

- C. McA. Gordon, *Some embedding theorems and undecidability questions for groups*, in Combinatorial and Geometric Group Theory (Edinburgh, 1993), London Mathematical Society Lecture Note Series 204, Cambridge University Press, 1995, pp. 105–110 (not read; unverified): background, for another construction of such groups.
- The statement in this form and its proof are derived here.
