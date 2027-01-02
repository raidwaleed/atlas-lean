# Craig interpolation fails for first-order logic on finite structures

Let $E$ and $F$ be two binary relation symbols.

- Let $\varphi$ be a first-order sentence over $\{E\}$ that says that $E$ is an equivalence relation and that each of its classes has exactly two elements.
- Let $\psi$ be a first-order sentence over $\{F\}$ that is the negation of the following: $F$ is an equivalence relation, exactly one of its classes has exactly one element, and every other class has exactly two elements.

Then $\varphi \to \psi$ is true in every [finite structure](first-order-logic-on-finite-structures.md) over $\{E, F\}$, but no first-order sentence $\theta$ over the empty signature ($\varphi$ and $\psi$ have no relation symbol in common) has the property that $\varphi \to \theta$ and $\theta \to \psi$ are both true in every finite structure over $\{E, F\}$.

## Remarks

[Craig interpolation for first-order logic](../../../../Logic/proof-theory/craig-interpolation-for-first-order-logic.md) concerns implications that hold in all structures. The implication $\varphi \to \psi$ is false in some infinite structures.

## Expansion

A nonempty finite set carries a relation $E$ as in $\varphi$ exactly when its number of elements is even, and a relation $F$ that makes $\psi$ false exactly when its number of elements is odd. Among the nonempty finite sets, a sentence $\theta$ with the stated property would therefore hold in exactly those of even cardinality. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Gurevich's article for the failure of Craig interpolation on finite structures, compare the statement with it and give the place.

## Depends on

- [First-order logic on finite structures and the queries it defines](first-order-logic-on-finite-structures.md)

## Proof depends on

- [Even cardinality is not first-order definable](even-cardinality-is-not-first-order-definable.md)

## Sources

- Y. Gurevich, "Toward logic tailored for computational complexity", in *Computation and Proof Theory*, Lecture Notes in Mathematics 1104, Springer, 1984, 175–216 (not read; unverified).
