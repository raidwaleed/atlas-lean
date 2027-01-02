# Adjoining free generators by alternating tensor words

Let $\mathcal V$ be a symmetric monoidal category with countable
coproducts preserved by tensoring in either variable. Let $F(X)$ be
the free unital associative monoid on $X$, so that monoid maps from it
correspond naturally to maps from $X$ to the underlying object.
For a unital associative monoid $A$ the underlying object of the
monoid coproduct is naturally

$$
A\amalg F(X)\cong\coprod_{n\ge0} A\otimes(X\otimes A)^{\otimes n}.
$$

The zeroth summand is $A$. Multiplication joins words by multiplying
only the two adjacent copies of $A$ at the join. A map $i:A\to B$
acts on every $A$-factor and fixes each $X$-factor.

For commutative monoids, if the free commutative monoid $P(X)$ exists,
the commutative coproduct instead has underlying object
$A\otimes P(X)$, and the induced map is $i\otimes 1_{P(X)}$.

## Depends on

- [Monoidal structures on categories](../../../../CategoryTheory/monoidal-categories/monoidal-structures-on-categories/statement.md)
- [Braiding a monoidal category](../../../../CategoryTheory/monoidal-categories/braided-and-symmetric-monoidal-categories/braiding-a-monoidal-category/statement.md)
- [Internal monoid structures](../../../../CategoryTheory/monoidal-categories/monoid-group-and-ring-objects/internal-monoid-structures/statement.md)
- [Commutative monoid objects](../../../../CategoryTheory/monoidal-categories/monoid-group-and-ring-objects/commutative-monoid-objects/statement.md)
- [Tensor Pow Obj](../../../../CategoryTheory/monoidal-categories/day-convolution-and-tensor-powers/tensor-powers-and-graded-pairings/tensor-pow-obj.md)
- [Limit of a diagram: a cone with the universal property](../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/limit-of-diagram.md): dually, the colimit universal property for discrete diagrams.

## Proof depends on

None.

## Expansion

Insert a generator between two units. Determine maps out of the word
object from the degree-zero inclusion and this generator map. No
complement to the unit in $A$ is needed.

## Sources

The argument is derived here.
