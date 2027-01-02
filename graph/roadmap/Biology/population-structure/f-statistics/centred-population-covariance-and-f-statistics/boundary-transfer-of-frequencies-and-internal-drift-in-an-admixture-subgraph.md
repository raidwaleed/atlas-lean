# Boundary transfer of frequencies and internal drift in an admixture subgraph

Let $A$ be a nonempty finite directed acyclic graph. Its inputs $I$ are all vertices with no incoming edges. Choose outputs $B$ containing every sink of $A$. An input may also be an output. Each edge $e$ has length $\ell_e\ge0$ and proportion $\gamma_e\ge0$. At each non-input the incoming proportions sum to one.

Give each directed path $\pi$ in $A$ weight $q(\pi)=\prod_{e\in\pi}\gamma_e$, with weight one for the empty path at a vertex. For $b,c\in B$, $i\in I$ and $e\in E(A)$, set

$$
T_{bi}=\sum_{\pi:i\to b}q(\pi),\qquad
L_{be}=\sum_{i\in I}\ \sum_{\substack{\pi:i\to b\\e\in\pi}}q(\pi),\qquad
K_{bc}=\sum_{e\in E(A)}L_{be}L_{ce}\ell_e.
$$

An attachment adds finitely many vertices and edges, possibly none. An added edge may join two new vertices, enter an input from a new vertex or leave an output for a new vertex. The completed graph must be acyclic with one root and distinctly labeled leaves. All lengths and proportions are nonnegative, and the incoming proportions at each non-root vertex sum to one. A path may leave $A$ and return at a later input.

On a measure space $(\Omega,\mu)$ let the root frequency $r$ and all edge increments $\delta_e$ be square-integrable real functions. The increments on distinct edges are orthogonal, with $\int\delta_e^2\,d\mu=\ell_e$. The node frequencies satisfy

$$
p_{\mathrm{root}}=r,\qquad p_v=\sum_{e=(u\to v)}\gamma_e(p_u+\delta_e)\quad(v\ne\mathrm{root}).
$$

For every such attachment and model, each row of $T$ sums to one, and the output frequencies satisfy

$$
p_b=\sum_{i\in I}T_{bi}p_i+\eta_b,\qquad
\eta_b=\sum_{e\in E(A)}L_{be}\delta_e,\qquad
\int\eta_b\eta_c\,d\mu=K_{bc}.
$$

For $b\in B\cap I$ the row of $T$ is the unit row at $b$ and $\eta_b=0$. The formula does not require the input frequencies to be independent of, or orthogonal to, the internal increments.

## Depends on

- [Acyclic digraph](../../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/is-acyclic.md)
- [Admixture-graph drift model](../patterson-s-f-statistics/drift-model.md)
- [Allele frequency of a population in the drift model](../patterson-s-f-statistics/freq.md), with lineage weights given by path sums on the completed graph.

## Proof depends on

- [Every finite acyclic digraph has a topological order](../../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/exists-is-topological-order.md)
- [Bilinearity of the second moment of drift increments](../patterson-s-f-statistics/integral-sum-mul-sum.md)

## Sources

- ATLAS, `library/Domains/Biology/PopulationGenetics/FStatistics.lean`, `DriftModel` and `DriftModel.freq`, for the second-moment and frequency conventions. The boundary transfer formula is derived here.
