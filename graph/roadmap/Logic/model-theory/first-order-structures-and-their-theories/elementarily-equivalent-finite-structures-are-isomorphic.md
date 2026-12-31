# Elementarily equivalent finite structures are isomorphic

Let $L$ be a first-order language with equality, with any set of function and relation symbols, finite or infinite. Let $M$ and $N$ be $L$-structures with nonempty universes, that is, nonempty sets, each with an [interpretation of $L$](first-order-structures/interpreting-a-first-order-language.md). Suppose that they satisfy the same first-order $L$-sentences and that $M$ is finite. Then $N$ is isomorphic to $M$: there is a bijection from $M$ to $N$ that commutes with the interpretation of every function symbol of $L$ and preserves and reflects the interpretation of every relation symbol of $L$.

## Remarks

[A first-order sentence describes a finite structure up to isomorphism](../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/a-sentence-describes-a-finite-structure-up-to-isomorphism.md) states the case of two finite structures over a finite relational signature.

## Expansion

Let $M$ have $n$ elements. A sentence says that there are exactly $n$ elements, so $N$ has $n$ elements too, and there are only finitely many bijections from $M$ to $N$. If none of them were an isomorphism, choose for each bijection one symbol of $L$ whose interpretation it does not respect. The chosen symbols form a finite set $L_0$. One sentence says that there are $n$ different elements, that these are all the elements, and that the symbols of $L_0$ act on them as they do on the elements of $M$ in a fixed order. It is true in $M$, hence in $N$, and it gives a bijection that respects every symbol of $L_0$, a contradiction. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Marker's book for the statement that a structure that is elementarily equivalent to a finite structure is isomorphic to it, compare the hypotheses on the language with it and give the place.

## Depends on

- [Interpreting a first-order language](first-order-structures/interpreting-a-first-order-language.md)

## Proof depends on

None.

## Sources

- D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217, Springer, 2002 (not read; unverified).
