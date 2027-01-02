# Finite blocks of consecutive innovations

Let $(X_s)_{s\in\mathbb Z}$ be a centered weakly stationary real or complex
process with finite second moments. In $L^2$ over its scalar field let
$M_s$ be the closed linear span of the $X_i$ with $i\le s$, and $P_M$ the
orthogonal projection onto $M$. Set $Z_s=X_s-P_{M_{s-1}}X_s$.
For $t\in\mathbb Z$ and $n\ge0$ an integer, put

$$
F_n=\operatorname{span}\{Z_{t-j}:0\le j<n\}.
$$

Then $M_t=F_n\oplus M_{t-n}$ is an orthogonal direct sum. Equivalently,
$F_n=M_t\cap M_{t-n}^{\perp}$. This includes the empty block $F_0=\{0\}$
and does not require positive innovation variance.

## Depends on

- [Past spaces and the backward shift of a weakly stationary process](stationary-past-spaces-and-backward-shift.md)
- [One-step innovations as a wandering subspace](one-step-innovations-as-a-wandering-subspace.md)
- [Orthogonal complement in a Hilbert space](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)
- [Closed subspaces as ranges of orthogonal projections](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)

## Proof depends on

- [Finite Wold decomposition](../../../../Analysis/operator-theory/bounded-operators/wold-decomposition/exists-wold-decomposition.md): apply the finite splitting to the restriction of the backward shift to $M_t$.
- [Past spaces and the backward shift of a weakly stationary process](stationary-past-spaces-and-backward-shift.md): the $n$th power of the restricted shift has range $M_{t-n}$.
- [One-step innovations as a wandering subspace](one-step-innovations-as-a-wandering-subspace.md): the wandering space is spanned by $Z_t$, and the shift sends each innovation in the past to its predecessor.
- [Projection onto the complementary orthogonal summand](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/projection-onto-the-complementary-summand.md): inside $M_t$, the complement of the older past is the range of $I-P_{M_{t-n}}$.

## Expansion

Formalize the orthogonal splitting for all block lengths, including a zero
wandering space.

## Sources

Derived from the finite Wold decomposition and the shift action on innovations.
