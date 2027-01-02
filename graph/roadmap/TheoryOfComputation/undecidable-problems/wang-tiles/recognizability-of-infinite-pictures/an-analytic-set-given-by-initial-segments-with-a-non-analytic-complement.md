# An analytic set given by initial segments whose complement is not analytic

Write $h\upharpoonright k$ for the finite sequence of the first $k$ values of $h\colon\mathbb N\to\mathbb N$, and let $e$ be a computable injection from the pairs of finite sequences of natural numbers of equal length to $\mathbb N$. Let

$$
A=\bigl\{y\in\mathbb N^{\mathbb N}:\text{there is }f\in\mathbb N^{\mathbb N}\text{ with }y\bigl(e(y\upharpoonright j,f\upharpoonright j)\bigr)=1\text{ for all }j\ge0\bigr\},
$$

and give $\mathbb N^{\mathbb N}$ the product of the discrete topologies.

1. There is a decidable relation $Q$ between finite sequences of natural numbers of equal length such that $y\in A$ if and only if there is $f\in\mathbb N^{\mathbb N}$ with $Q(y\upharpoonright k,f\upharpoonright k)$ for all $k\ge0$.
2. The set $A$ is [analytic](../../../../MeasureTheory/measures/analytic-and-universal-measurability/analytic-set.md), and its complement $\mathbb N^{\mathbb N}\setminus A$ is nonempty and not analytic. In particular $A$ is not Borel.

## Depends on

- [Analytic sets](../../../../MeasureTheory/measures/analytic-and-universal-measurability/analytic-set.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Polish spaces](../../../../Topology/descriptive-set-theory/polish-spaces/polish-spaces.md)
- [Continuous maps are Borel measurable](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md), for the projection
- [Measurable images of measurable sets are analytic](../../../../MeasureTheory/measures/analytic-and-universal-measurability/borel-images-of-borel-sets-are-analytic.md), for Borel sets and for the projection of a closed set

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement in this form and its proof are derived here.
