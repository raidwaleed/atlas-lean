# Independent binary choices yield exponentially many matches modulo equality

Use the [seven-term E-graph](the-four-represented-classes-in-a-seven-term-matching-example.md)
with distinct constant symbols $a,b,c,e$, unary $g$, binary $f$ and

$$
E=\{g(a)=c,\ g(b)=c,\ f(c,e)=e\}.
$$

The represented terms are precisely the subterms of the equations. Write
$s\equiv_E t$ if $s,t$ have the same value in every model of $E$.
For an integer $n\ge1$ and distinct variables $x_1,\ldots,x_n$, set

$$
r_{n+1}=e,\qquad r_i=f(g(x_i),r_{i+1})\quad(i=n,\ldots,1),
\qquad p_n=r_1.
$$

Consider substitutions $\beta$ on $\{x_1,\ldots,x_n\}$ with arbitrary
ground terms as values. A match satisfies $\beta(p_n)\equiv_E e$.
Identify two matches when their values are $E$-equal at each of these
variables, ignoring any assignments outside this set.

Sending a function $\{x_1,\ldots,x_n\}\to\{a,b\}$ to its match class
is a bijection onto the classes of matches. There are exactly $2^n$
classes. Counting each function, constant and variable occurrence as one
node, $p_n$ has $3n+1$ nodes. The count is therefore exponential in the
pattern size even though the E-graph is fixed.

## Depends on

- [E-graph](e-graph.md) and [the seven represented terms](the-four-represented-classes-in-a-seven-term-matching-example.md)
- [Pattern and E-matching](pattern-and-e-matching.md), for substitutions and equality of their values on the pattern variables.

## Proof depends on

- [The four represented classes and the one-layer matching criterion](the-four-represented-classes-in-a-seven-term-matching-example.md)
- [Number of functions between finite sets](../../../../Combinatorics/elementary-enumeration/number-of-functions-between-finite-sets.md)

## Expansion

Separate the condition for each suffix to match from the existence and
uniqueness of a binary representative in every class.

## Sources

- L. de Moura and N. Bjørner, [*Efficient E-matching for SMT solvers*](https://leodemoura.github.io/files/ematching.pdf), Automated Deduction (CADE-21), LNCS 4603, Springer, 2007, pp. 183–198, Section 1 (not read; unverified), for the possibility of exponentially many matches. The bijection and exact count for this example are derived here.
