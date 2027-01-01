# Distances in the annihilating-ideal graph of a commutative ring

Let $R$ be a [commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md). The vertices of its [annihilating-ideal graph](annihilating-ideals-and-chain-conditions/ideal-vertices.md) are the nonzero ideals $I$ of $R$ for which there is a nonzero ideal $J$ of $R$ with $IJ = 0$; two different vertices $I$ and $J$ are adjacent if and only if $IJ = 0$.

Then for any two vertices $I$ and $J$ of this graph there is a path from $I$ to $J$ with at most three edges. In other words, if the graph has a vertex, then it is connected and its diameter is at most $3$.

## Expansion

If $I = J$ or $IJ = 0$, there is a path with at most one edge. Let $I$ and $J$ now be different vertices with $IJ \ne 0$. There are nonzero ideals $K$ and $L$ with $IK = 0$ and $JL = 0$, and $K$ and $L$ are vertices, too. Suppose first that $KL \ne 0$. Then $KL$ is a vertex with $I \cdot KL = 0$ and $J \cdot KL = 0$. It is different from $I$ and from $J$, because $IJ \ne 0$. So there is a path with two edges. Suppose now that $KL = 0$. Then any two consecutive members of the sequence $I, K, L, J$ are equal or adjacent. Leaving out repetitions gives a walk from $I$ to $J$ with at most three edges, and such a walk contains a path from $I$ to $J$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Behboodi and Rakeei for the connectedness of the annihilating-ideal graph and the bound on its diameter, compare the definition and the statement with it and give the place.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [The graph of ideals with nonzero annihilator](annihilating-ideals-and-chain-conditions/ideal-vertices.md), for the annihilating-ideal graph
- [The extended diameter of a simple graph](diameters-under-content-extensions/extended-diameter.md), for the diameter

## Proof depends on

- [A uniform distance bound gives a diameter bound](../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/ediam-le-of-edist-le.md), for the diameter
- [Connectedness by walks in a nonempty graph](../../../GraphTheory/paths-cycles-connectivity/reachability-and-connectedness/connected-iff.md), for connectedness

## Related topics

- [Distances in the nonempty zero-divisor graph](diameters-under-content-extensions/diameter-range.md), for the graph on elements

## Sources

- M. Behboodi and Z. Rakeei, *The annihilating-ideal graph of commutative rings I*, Journal of Algebra and its Applications 10 (2011), 727–739 (not read; unverified).
