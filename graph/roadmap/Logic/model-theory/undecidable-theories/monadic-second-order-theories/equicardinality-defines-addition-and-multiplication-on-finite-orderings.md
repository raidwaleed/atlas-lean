# Equicardinality defines addition and multiplication on finite orderings

For $q\ge1$ let $([0,q),<,\mathrm{EqCard}_q)$ be the finite ordering $[0,q)=\{0,\dots,q-1\}$ with the relation $\mathrm{EqCard}_q(X,Y)\iff|X|=|Y|$ on its subsets, the restriction to $[0,q)$ of the [equicardinality relation](cardinality-relations-on-finite-sets.md). There are monadic second-order formulas $\alpha(x,y,z)$ and $\mu(x,y,z)$ over $\{<,\mathrm{EqCard}\}$, the same for every $q$, such that for every $q\ge1$ and all $x,y,z\in[0,q)$:

$$
([0,q),<,\mathrm{EqCard}_q)\models\alpha(x,y,z)\iff x+y=z,\qquad
([0,q),<,\mathrm{EqCard}_q)\models\mu(x,y,z)\iff xy=z.
$$

So in every finite ordering these formulas define the graphs of addition and multiplication restricted to $[0,q)$.

## Depends on

- [Cardinality relations on finite sets of naturals](cardinality-relations-on-finite-sets.md)
- [Monadic second-order logic over words](../../../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md)

## Proof depends on

- [Cardinality of a left-open interval of natural numbers](../../../../Order/intervals-and-graded-orders/finitary-intervals/consecutive-enumeration-of-finite-natural-interv/cardinality-of-a-left-open-natural-interval.md), for the addition formula
- [Cardinality of a right-open interval of natural numbers](../../../../Order/intervals-and-graded-orders/finitary-intervals/consecutive-enumeration-of-finite-natural-interv/cardinality-of-a-right-open-natural-interval.md), for initial segments and consecutive gaps

## Related topics

- [Equicardinality defines addition and multiplication in WMSO of the naturals](equicardinality-defines-addition-and-multiplication-in-wmso-of-the-naturals.md), the same criteria over $(\mathbb N,<)$

## Expansion

The formulas and their correctness are derived here. A good expansion compares them with the proof of Proposition 4.4 in the source below, with an exact locator.

## Sources

The formulas and the proof are derived here; the proof is in the commit message.

- Alexis Bès, "Expansions of MSO by cardinality relations", *Logical Methods in Computer Science* 9(4):18, 2013, doi:10.2168/LMCS-9(4:18)2013, proof of Proposition 4.4 (not read; unverified).
