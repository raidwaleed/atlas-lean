# A transverse intersection of two embedded submanifolds without boundary is an embedded submanifold

Let $M$ be a Hausdorff, second-countable smooth real manifold without boundary, of finite dimension $m$. Let $A$ and $B$ be embedded smooth submanifolds of $M$ without boundary, of codimensions $a$ and $b$; that is, $A$ and $B$ are subsets of $M$ with smooth structures for which the inclusions in $M$ are [smooth embeddings](../smooth-embeddings/smooth-embedding.md). For $x \in A$ regard $T_xA$ as a subspace of $T_xM$ by the differential of the inclusion, and likewise $T_xB$ for $x \in B$. Suppose that $A$ and $B$ are transverse:

$$T_xA + T_xB = T_xM \qquad \text{for every } x \in A \cap B.$$

If $A \cap B$ is not empty, then $a + b \le m$, the intersection $A \cap B$ is an embedded smooth submanifold of $M$ without boundary, of codimension $a + b$, and

$$T_x(A \cap B) = T_xA \cap T_xB \qquad \text{for every } x \in A \cap B.$$

## Expansion

The inclusion of $A$ in $M$ is transverse to $B$, and the inverse image of $B$ under it is $A \cap B$. The theorem on transverse inverse images makes $A \cap B$ an embedded submanifold of $A$, hence of $M$, and gives its dimension and its tangent spaces. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Guillemin and Pollack's book for the intersection of two transverse submanifolds, compare the statement with it and give the place.

## Depends on

- [Smooth embeddings](../smooth-embeddings/smooth-embedding.md)
- [The derivative of a map at a point](../../derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/the-derivative-of-a-map-at-a-point.md)
- [Transversality to a submanifold](transversality-to-a-submanifold.md)

## Proof depends on

- [A transverse inverse image and its tangent spaces](transverse-preimage-tangent-space.md)
- [Composition of immersions at a point over boundaryless models](../immersions/comp-2.md)

## Sources

- Victor Guillemin and Alan Pollack, *Differential Topology*, Prentice-Hall, 1974 (not read; unverified).
