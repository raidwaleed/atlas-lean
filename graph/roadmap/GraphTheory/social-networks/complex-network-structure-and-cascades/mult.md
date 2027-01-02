# Mult

The entry `mult σ i j` counts the labeled half-edges at vertex `i` whose partner under `σ` is
at vertex `j`. A loop at $i$ contributes two to the diagonal entry, one for each of its ends.

## Remarks

This is the multiplicity matrix of the multigraph of $\sigma$; for $i \ne j$ it counts the edges between $i$ and $j$.
