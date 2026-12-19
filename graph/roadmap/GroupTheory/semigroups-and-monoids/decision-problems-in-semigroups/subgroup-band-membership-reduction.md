# From the word problem over the subgroup band to membership in the subgroup

Let $G$ have a finite presentation $\langle A\mid R\rangle$ with relations $ab=c$ for $a,b,c\in A$. Let $B\subseteq A$ represent an inverse-closed generating set of $H\le G$. Write $\mathcal B_{G,H}$ for the biordered set of the [band $B_{G,H}$](subgroup-band.md).

If the word problem of $\mathrm{IG}(\mathcal B_{G,H})$ is decidable, then membership in $H$ within $G$ is decidable. The assumed algorithm compares two nonempty words over the elements of the band. The resulting algorithm takes a word in finite generators of $G$ and their inverses and decides whether it represents an element of $H$. The subgroup is fixed, not part of the input.

## Depends on

- [The multiplication defining the subgroup band](subgroup-band.md)
- [The five classes of the subgroup band](subgroup-band-classes.md)
- [The free idempotent generated semigroup of a biordered set](free-idempotent-generated-semigroup.md)
- [Semigroup presentations and the word problem](semigroup-presentations-and-the-word-problem.md)
- [Membership problem for a fixed subset](../../presentations-and-decision-problems/membership-and-equation-problems/submonoid-and-rational-subset-membership/membership-problem-for-a-subset.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Computable coordinates for the two copies of the group rectangle](subgroup-band-coordinates.md)
- [Testing subgroup membership by one equality of idempotent words](subgroup-band-membership-test.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Solvability of subset membership is independent of finite generators](../../presentations-and-decision-problems/membership-and-equation-problems/subset-membership-solvable-iff.md)

## Sources

- I. Dolinka, R. D. Gray and N. Ruškuc, [*On regularity and the word problem for free idempotent generated semigroups*](https://arxiv.org/abs/1412.5167v4), Proc. London Math. Soc. 114 (2017), 401–432; arXiv:1412.5167v4, §5, (G1)–(G2) and Theorem 5.2, pp. 16–17, and §8, proof of Theorem 5.2, pp. 28–29.
