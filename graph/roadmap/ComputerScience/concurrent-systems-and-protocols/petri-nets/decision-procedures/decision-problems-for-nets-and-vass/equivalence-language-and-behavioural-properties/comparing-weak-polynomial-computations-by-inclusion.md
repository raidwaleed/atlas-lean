# Comparing polynomial values by inclusion of reachability sets

Let $P,Q$ be polynomials with natural coefficients in the same $n$ variables,
where $n$ is a natural number. From the lists of monomials with their
coefficients and natural exponents, an algorithm constructs
two ordinary Petri nets $A,B$ with initial markings on the same finite
set of places such that

$$
R(A)\subseteq R(B)
\quad\Longleftrightarrow\quad
\forall x\in\mathbb N^n,\ P(x)\le Q(x).
$$

Here $R$ includes every reachable marking, including the initial one.
All places are compared, including control and work places. No projection
or final marking test is allowed. For zero variables the right side
compares two constants. All arcs have weight one.

## Depends on

- [Place/transition Petri nets](../../../place-transition-petri-nets.md)
- [Reachability set and reachability graph](../../../reachability-set-and-reachability-graph.md)

## Proof depends on

- [Weak computation of nonnegative polynomials by ordinary Petri nets](weak-computation-of-nonnegative-polynomials.md)

## Expansion

Check the matching of every intermediate marking and every completed
marking with leftover work tokens. Verify that matching a completed
marking with empty work places requires the same input tuple in the
second computation.

## Sources

This comparison is derived here using the linked weak computation
conditions. The [survey credit](ordinary-marking-inclusion-is-undecidable.md#sources)
concerns the reduction idea.
