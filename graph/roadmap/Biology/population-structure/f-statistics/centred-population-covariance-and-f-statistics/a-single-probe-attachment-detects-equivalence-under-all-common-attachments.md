# A single probe attachment detects equivalence under all common attachments

Let $A_1,A_2$ be finite nonempty directed acyclic graphs with the same named inputs $I$ and outputs $B$ as in the [boundary transfer formula](boundary-transfer-of-frequencies-and-internal-drift-in-an-admixture-subgraph.md). Inputs are precisely the sources, and outputs include all sinks. Each name in $I\cap B$ denotes a single vertex in each graph. For each graph write $T$ for the matrix of input-to-output path weights and $K$ for the matrix of second moments of internal drift at the outputs.

A common attachment completes both graphs with the same finite sets of new vertices and edges, the same added lengths and proportions, and the same leaves with the same labels, including any leaves in $B$. Added edges run between new vertices, from new vertices to inputs or from outputs to new vertices. Both completions must be acyclic with one root, nonnegative lengths and proportions, incoming proportions summing to one at every non-root, and distinctly labeled leaves. Paths may exit and re-enter through later inputs.

Use square-integrable real root frequencies and pairwise orthogonal square-integrable edge increments of the prescribed squared norms. Compute the frequencies $p_v$ by the incoming-edge recurrence of the boundary transfer formula. The two models may use different measure spaces. No orthogonality to the root frequency is required. For labeled leaves $x,y$ compare the values

$$
f_2(x,y)=\int(p_x-p_y)^2\,d\mu
$$

computed separately in each model.

The **probe attachment** uses a new root $o$, a reference leaf $z$, and the following edges, all with proportion one:

- Add $o\to z$ of length zero.
- For each input $i$, add $o\to u_i$ of length one to a new vertex $u_i$, and edges of length zero from $u_i$ to $i$ and to a new leaf $q_i$.
- For each output $b$, add an edge of length zero from $b$ to a new leaf $y_b$, including when $b$ is an input.

Use distinct new vertices and the same distinct leaf labels in both completions. The following are equivalent:

1. The two matrices $T$ agree entry by entry, and so do the two matrices $K$.
2. For every common attachment and every pair of drift models, the two labeled-leaf $f_2$ matrices agree.
3. For the probe attachment alone, there exists a pair of drift models with equal labeled-leaf $f_2$ matrices.

## Depends on

- [Boundary transfer of frequencies and internal drift in an admixture subgraph](boundary-transfer-of-frequencies-and-internal-drift-in-an-admixture-subgraph.md), for $T$, $K$ and the attachment conventions.
- [Admixture-graph drift model](../patterson-s-f-statistics/drift-model.md)
- [Allele frequency of a population in the drift model](../patterson-s-f-statistics/freq.md)
- [f2 statistic](../patterson-s-f-statistics/f2.md)

## Proof depends on

- [Every finite acyclic digraph has a topological order](../../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/exists-is-topological-order.md), for expanding the reduced dependencies.
- [f2 in the drift model](../patterson-s-f-statistics/f2-freq.md)
- [Population frequencies are square integrable](../patterson-s-f-statistics/mem-lp-freq.md)
- [f3 in terms of f2](../patterson-s-f-statistics/f3-eq-f2.md), for polarization relative to the reference leaf.
- [Drift model on the edge set with given weights and lengths](../../admixture-graph-models/identifiability-of-admixture-graph-edge-lengths/of-len.md), for existence on both probe completions.

## Sources

- ATLAS, `library/Domains/Biology/PopulationGenetics/FStatistics.lean`, `DriftModel`, `DriftModel.freq` and `f2`, for the second-moment, frequency and $f_2$ conventions. The single-probe criterion is derived here.
