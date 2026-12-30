# Set-equivalent Boolean queries can have unbounded multiplicity ratios

There exist two Boolean conjunctive queries $Q$ and $Q'$ over a single unary relation, without constants, inequalities, or repeated atoms, with the following property. Their sets of output tuples agree on every set database, but for every integer $k\ge 1$ there is a finite bag database $D$ with all fact multiplicities in $\{0,1\}$ such that

$$
0 < k\,M_{Q'}(D,()) < M_Q(D,()).
$$

Here $()$ is the empty tuple and $M_Q$ denotes output multiplicity. Thus equality of set answers need not give $Q\subseteq_b Q'$.

## Depends on

- [Answers](answers.md), for equality of set answers.
- [Answer multiplicity of a conjunctive query on a bag database](output-multiplicity-on-a-bag-database.md)
- [Bag containment of conjunctive queries](bag-containment-of-conjunctive-queries.md)

## Proof depends on

- [Mem answers](mem-answers.md), for the witness to a Boolean answer.

## Expansion

Verify that one fixed pair of queries works for every factor and that the multiplicity count allows different variables to take the same value.

## Sources

The result is derived here. The citation concerns only the bag-containment convention.

- S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993, §4.1, p. 63 (not read; unverified).
