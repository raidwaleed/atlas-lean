# The halving loop is computed from the code of a polynomial

Use the codes of the inputs of [Hilbert's tenth problem over the integers](../../../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-z.md), with the predicate $H$ of that page, and the codes of loops of the page on [termination on integer inputs](termination-on-integer-inputs.md), with its predicates $T_>$ and $T_\ge$. There is a primitive recursive, hence computable, function $F:\mathbb N\to\mathbb N$ with the following values.

- If $c$ codes a valid input $(n,L)$, with $n\ge1$ and exactly $n$ exponents in every term of $L$, and $f$ is its polynomial, then $F(c)$ is a code of the [halving loop](halving-reduction.md) of $f$: the state $(x,t)$ with $N=n+1$, the matrix $\operatorname{diag}(1,\ldots,1,1/2)$ and the single guard polynomial $t-f(x)^2$, written as a list of terms.
- Otherwise $F(c)$ is the code of the loop with $N=1$, the matrix $(1)$ and the single guard polynomial $-1$, which stops at once on every input.

Consequently, for each comparison $s$ and every $c\in\mathbb N$, $T_s(F(c))$ holds if and only if $H(c)$ does not hold.

## Depends on

- [Hilbert's tenth problem over the integers is undecidable](../../../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-z.md), for the codes and the predicate $H$
- [Termination on integer inputs for a linear loop with polynomial guards](termination-on-integer-inputs.md), for the codes of loops
- [The halving loop of a polynomial terminates on integer inputs exactly when the polynomial has no integer root](halving-reduction.md), for the halving loop

## Proof depends on

- [The halving loop of a polynomial terminates on integer inputs exactly when the polynomial has no integer root](halving-reduction.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement in this form and its proof are derived here.
