# Diophantine roots reduce to failure of ordinary marking inclusion

An input describes a polynomial $f$ with integer coefficients in $n \ge 1$
variables. A yes instance has a root in $\mathbb N^n$, allowing zero
coordinates. The empty sum denotes zero.

Use the natural-number list code of [marking equivalence](marking-equivalence-and-comparison-nets/marking-equivalence.md).
Write the variable count $n$ followed by the term count $m$. For each
of the $m$ terms write its $n$ natural exponents in order and then
its coefficient code. Encode $c\in\mathbb Z$
by $2c$ for $c\ge 0$ and by $-2c-1$ otherwise. Reject missing or excess
entries and $n=0$.

There is a total map on binary natural numbers computed by a multi-stack
machine. It sends every input to a valid ordinary pair code for marked
Petri nets $A,B$ on the same nonempty set of places. On valid inputs,

$$
\bigl(\exists x\in\mathbb N^n,\ f(x)=0\bigr)
\quad\Longleftrightarrow\quad R(A)\not\subseteq R(B),
$$

where $R$ denotes the entire reachability set. Malformed inputs map to
pairs with $R(A)\subseteq R(B)$.

## Depends on

- [Inputs of Hilbert's tenth problem](../../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/h10-input.md)
- [Place/transition Petri nets](../../../place-transition-petri-nets.md)
- [Marking equivalence of Petri nets](marking-equivalence-and-comparison-nets/marking-equivalence.md) for the ordinary pair and list codes
- [Reachability set and reachability graph](../../../reachability-set-and-reachability-graph.md)
- [Mapping reductions computed by multi-stack machines](../../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Comparing polynomial values by inclusion of reachability sets](comparing-weak-polynomial-computations-by-inclusion.md)
- [Recursive functions are Turing-computable](../../../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/tm2-computable-of-computable.md)

## Expansion

Check the strict inequality that witnesses a root, including a zero
polynomial or a constant with absolute value one. Verify totality on
malformed inputs and the direction of inclusion.

## Sources

The coding convention and reduction are derived here. The
[survey credit](ordinary-marking-inclusion-is-undecidable.md#sources)
concerns the reduction of Hilbert's tenth problem to marking inclusion.
