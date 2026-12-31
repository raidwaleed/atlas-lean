# Compactness fails for first-order logic on finite structures

For an integer $n \ge 1$ let $\lambda_n$ be the first-order sentence over the empty signature that says that there are at least $n$ elements:

$$\lambda_n = \exists x_1 \cdots \exists x_n \bigwedge_{1 \le i < j \le n} \neg (x_i = x_j),$$

where the empty conjunction, for $n = 1$, is read as true. Let $\Lambda = \{\lambda_n : n \ge 1\}$. Then every finite subset of $\Lambda$ has a finite model, that is, a [finite structure](first-order-logic-on-finite-structures.md) in which all its sentences hold, but $\Lambda$ has no finite model.

So the compactness theorem becomes false when "model" is read as "finite model": a set of first-order sentences can have no finite model although each of its finite subsets has one.

## Remarks

The [compactness theorem for first-order logic](../../../../Logic/model-theory/compactness-theorem-for-first-order-logic.md) allows infinite models, and $\Lambda$ is no exception to it: every infinite set is a model of $\Lambda$.

## Expansion

- Source-check: look in Libkin's book for the failure of the compactness theorem on finite structures, compare the statement with it and give the place.

## Depends on

- [First-order logic on finite structures and the queries it defines](first-order-logic-on-finite-structures.md)

## Proof depends on

None.

## Sources

- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004, [doi:10.1007/978-3-662-07003-1](https://doi.org/10.1007/978-3-662-07003-1) (not read; unverified).
