# Finiteness of the class semigroup of an order in a number field

Let $K$ be a number field with ring of integers $\mathcal{O}_K$, and let $O$ be an order in $K$, that is, a subring of $\mathcal{O}_K$ whose field of fractions is $K$. A fractional ideal of $O$ is here a nonzero finitely generated $O$-submodule of $K$; it need not be invertible. Two fractional ideals $I$ and $J$ of $O$ are in the same class if $J = xI$ for some $x \in K$ with $x \ne 0$. The product of fractional ideals defines a product of classes, and the classes form a commutative semigroup with identity the class of $O$, the **class semigroup** of $O$.

The class semigroup of $O$ is finite.

## Expansion

Let $\mathfrak{c}$ be the conductor of $O$, a nonzero ideal of $\mathcal{O}_K$ that is contained in $O$. The class group of $\mathcal{O}_K$ is finite; choose a fractional ideal of $\mathcal{O}_K$ in each class. Let $I$ be a fractional ideal of $O$. After multiplication by an element of $K$, the fractional ideal $J = I \mathcal{O}_K$ of $\mathcal{O}_K$ is one of the chosen ones. Then $\mathfrak{c} J = \mathfrak{c} I$ is contained in $I$, so $I$ lies between $\mathfrak{c} J$ and $J$. The quotient $J/\mathfrak{c} J$ is finite, so there are finitely many possibilities for $I$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Dade, Taussky and Zassenhaus for the finiteness of the semigroup of ideal classes of an order, compare the statement and the definition of a class with it and give the place.

## Depends on

- [The ring of integers is an order](is-order-integral-closure.md), for the definition of an order

## Proof depends on

- [Finiteness of the class group and of the unit index of an order](../../../../RingTheory/dedekind-domains/ideal-class-group/finite-class-group-and-index-ne-zero.md), for the order $\mathcal{O}_K$
- [The conductor of an order is nonzero](../../../../RingTheory/dedekind-domains/ideal-class-group/conductor-ideal-ne-bot.md)
- [Nonzero ideals of an order have finite index](finite-quotient.md)

## Sources

- E. C. Dade, O. Taussky and H. Zassenhaus, "On the theory of orders, in particular on the semigroup of ideal classes and genera of an order in an algebraic number field", *Mathematische Annalen* 148 (1962), 31–64 (not read; unverified).
