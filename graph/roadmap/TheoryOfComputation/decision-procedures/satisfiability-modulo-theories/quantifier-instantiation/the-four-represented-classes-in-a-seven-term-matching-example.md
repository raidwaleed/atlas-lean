# The four represented classes in a seven-term matching example

Take distinct constant symbols $a,b,c,e$, a unary function symbol $g$ and
a binary function symbol $f$. Form the E-graph $(E,T)$ where

$$
E=\{g(a)=c,\ g(b)=c,\ f(c,e)=e\},\qquad
T=\{a,b,c,e,g(a),g(b),f(c,e)\}.
$$

Thus $T$ consists of all subterms of the two sides of the equations.
Write $s\equiv_E t$ for equality of ground terms in every structure
satisfying $E$. The four equivalence classes on $T$ are exactly

$$
\{a\},\quad\{b\},\quad\{c,g(a),g(b)\},\quad\{e,f(c,e)\}.
$$

For all ground terms $u,v$, whether represented in $T$ or not,

$$
f(g(u),v)\equiv_E e
\quad\Longleftrightarrow\quad
(u\equiv_E a\ \text{or}\ u\equiv_E b)\ \text{and}\ v\equiv_E e.
$$

## Depends on

- [E-graph](e-graph.md), including the represented terms and their classes.
- [Equational consequence and E-algebras](../../../../Logic/first-order-logic/equational-logic/equational-consequence-and-e-algebras.md), for equality in all models of the equations.

## Proof depends on

- [Evaluation of terms in a structure](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/evaluation-of-first-order-terms.md), for separating the four classes.
- [Ground terms equal to a represented term](ground-terms-equal-to-a-represented-term.md), for the head symbols and corresponding arguments of unrepresented terms.

## Expansion

Distinguish separation of the represented classes from the necessity of
the argument conditions for arbitrary ground terms.

## Sources

- L. de Moura and N. Bjørner, [*Efficient E-matching for SMT solvers*](https://leodemoura.github.io/files/ematching.pdf), Automated Deduction (CADE-21), LNCS 4603, Springer, 2007, pp. 183–198, Section 1 (not read; unverified), for background on exponential match counts. The example and the class calculation are derived here.
