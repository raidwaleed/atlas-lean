# Abstract measures as continuous linear maps

Let $X$ be a topological space, $R$ a commutative topological ring and $E$ a topological additive commutative group with an $R$-module structure. An $E$-valued abstract measure is a continuous $R$-linear map from the space of continuous functions $X\to R$, equipped with the compact-open topology, to $E$. This is a type of functionals, not a set function required to satisfy countable additivity. The zero functional is always such a measure. If $X$ is empty, the test-function space is the zero module and only the zero functional exists.

## Idea

A point can be probed by evaluating each test function there. More generally, a topology on the space of functionals can record convergence of the values seen by each fixed test function, without requiring uniform convergence over all tests.

## Statements

- [A measure acting on continuous scalar test functions](a-measure-acting-on-continuous-scalar-test-funct.md)

## In Mathlib

- [`AbstractMeasure.convolveFunRight_apply`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/NumberTheory/Padics/Measure/Monoid.lean#L48 "AbstractMeasure.convolveFunRight_apply") evaluates right convolution of a scalar measure with a continuous function on a topological monoid: at $x$ it applies the functional to the test $y\mapsto f(xy)$.
- [`AbstractMeasure.WeakTopology`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/NumberTheory/Padics/Measure/Topology.lean#L44 "AbstractMeasure.WeakTopology") defines the weak topology by pointwise evaluation on continuous test functions for a normed target with continuous scalar multiplication.
