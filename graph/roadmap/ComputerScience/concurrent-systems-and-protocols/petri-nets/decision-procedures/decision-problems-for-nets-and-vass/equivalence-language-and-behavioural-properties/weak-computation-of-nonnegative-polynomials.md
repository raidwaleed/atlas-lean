# Weak computation of nonnegative polynomials by ordinary Petri nets

Let $n$ be a natural number. Give a polynomial $P$ in $n$ variables
as a finite list of monomials with natural coefficients and exponents,
allowing the empty sum. An algorithm produces the places, transitions,
unit arcs and initial marking of an ordinary Petri net as follows.

The places split into control places, input places $X_1,\ldots,X_n$,
one output place $Y$ and work places. The only initial token is at the
entry control place. Each firing takes one control token and produces
one control token. No transition returns to the entry or leaves the
distinct exit control place.

For each $x\in\mathbb N^n$, consider the reachable markings with the
control token at the exit and with $x_j$ tokens in each $X_j$.

- Every such marking has at most $P(x)$ tokens in $Y$, regardless of
  the work places.
- For each natural number $y \le P(x)$ there is such a marking with
  $y$ tokens in $Y$ and all work places empty.

Thus the net generates the input tuple as part of its computation.
For $n=0$ there is just the empty tuple.

## Depends on

- [Place/transition Petri nets](../../../place-transition-petri-nets.md)
- [Reachability set and reachability graph](../../../reachability-set-and-reachability-graph.md)

## Proof depends on

- [Weak multiplication by token transfers](weak-multiplication-by-token-transfers.md)

## Expansion

Check copying for repeated variables, the treatment of constants and
the zero polynomial, and that every early exit respects the bound.
A source giving a proof of weak computation of Diophantine polynomials
by nets is still needed. Check which output and work-place conventions
that proof uses. Signed coefficients enter the reduction through two
polynomials with natural coefficients.

## Sources

The two exit conditions and construction are derived here. The
[survey credit](ordinary-marking-inclusion-is-undecidable.md#sources)
concerns the use of weak polynomial computation in Rabin's proof.
