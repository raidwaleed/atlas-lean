# Intron clusters from shared splice junctions

An intron is excised between its donor end $a$ and its acceptor end $b$, and is given by the pair $(a, b)$. Let $\mathcal{I}$ be a set of introns. Its [junction-sharing graph](intron-clusters-and-their-excision-proportions/junction-sharing-graph.md) has the vertex set $\mathcal{I}$ and an edge between two distinct introns whenever they share a splice junction: the same donor $a$ or the same acceptor $b$.

An **intron cluster** of $\mathcal{I}$ is a connected component of this graph with at least two vertices. So an intron that shares no splice junction with another intron of $\mathcal{I}$ is [in no cluster](mem-clusters-iff-has-neighbor.md). Two introns of a cluster need not share a splice junction with each other, since a path can join them through other introns.

In RNA-seq data, $\mathcal{I}$ consists of the introns of one group of overlapping introns on one strand that [split reads](split-read-counts.md) support with a minimum overhang into the exons on both sides. The definition takes any set of pairs, finite or not, and asks for none of these conditions, nor for $a < b$.

The filtering of the clusters by read counts and the excision proportions of a sample are on [their own pages](intron-clusters-and-their-excision-proportions/README.md).

## Remarks

Two introns sharing a donor (or an acceptor) are mutually exclusive uses of that splice site. This exclusivity does not extend through a whole component: the introns $(1, 3)$, $(1, 7)$ and $(5, 7)$ form one cluster, yet $(1, 3)$ and $(5, 7)$ are disjoint and can both be spliced out of one transcript. For a sample with positive total junction count in the cluster, the excision proportions are therefore shares of the observed junction counts in the cluster, not probabilities of mutually exclusive choices made by each molecule; they are comparable across samples without reference to annotated transcripts. For a finite graph, connected components are unique and are found in time linear in the number of vertices plus edges by breadth-first search. Removing a low-count intron can disconnect a component (when that intron was the only link between two groups of introns), which is why the procedure re-clusters after each filtering pass; since every pass removes at least one intron or stops, for finite $\mathcal I$ there are at most $\lvert\mathcal{I}\rvert$ removal passes.

## Sources

- Y. I. Li, D. A. Knowles, J. Humphrey, A. N. Barbeira, S. P. Dickinson, H. K. Im and J. K. Pritchard, "Annotation-free quantification of RNA splicing using LeafCutter", *Nature Genetics* 50 (2018), 151–158, Figure 1 and Online Methods "Identifying alternatively excised introns", <https://doi.org/10.1038/s41588-017-0004-9> (PMC5742080).
