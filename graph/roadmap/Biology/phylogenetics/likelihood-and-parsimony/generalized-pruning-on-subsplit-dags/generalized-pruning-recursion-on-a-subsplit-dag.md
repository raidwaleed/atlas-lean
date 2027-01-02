# Generalized pruning recursion on a subsplit DAG

**Subsplits and topologies.** Let $X$ be a totally ordered set of taxa. A *subsplit* is an ordered pair $t=(V,Z)$ of finite subsets of $X$, its left and right clades. The *root subsplit* of a rooted binary topology whose leaves carry distinct taxa is $(\{x\},\emptyset)$ when the topology is the single leaf $x$; otherwise it is $(V,Z)$, where $V$ and $Z$ are the taxon sets of the two subtrees at the root and $\min V<\min Z$. An edge from an internal node of a topology to one of its children is written $t\to s$, where $t$ and $s$ are the root subsplits of the subtrees at the two nodes.

**Marginal partial likelihood vectors.** Let $S$ be a finite set of states and $R$ a commutative semiring, for example $R=\mathbb R$. For subsplits $s$ and $t$ let $P(s\mid t)\in R$ be a weight and $M(t\to s)$ an $S\times S$ matrix over $R$, and for each taxon $x$ let $\mathrm{obs}_x\in R^S$ be a tip vector. For a topology $\tau$ with root subsplit $t$, let $P(\tau\mid t)$ be the product of the weights $P(s'\mid t')$ over the edges $t'\to s'$ of $\tau$, and let $p(\tau)\in R^S$ be the partial likelihood vector at the root of $\tau$ given by [Felsenstein's pruning recursion](../felsenstein-s-pruning-algorithm/prune.md), with the matrix $M(t'\to s')$ on each edge and the vector $\mathrm{obs}_x$ at the leaf $x$. The *marginal partial likelihood vector* of a subsplit $t=(V,Z)$ is

$$p(t)=\sum_{\tau}p(\tau)\,P(\tau\mid t),$$

the sum over the rooted binary topologies $\tau$ on the taxon set $V\cup Z$ with root subsplit $t$, each counted once. In particular $p((\{x\},\emptyset))=\mathrm{obs}_x$.

**Theorem.** Let $D$ be a finite set of subsplits, and let $t=(A,B)$ with $A$ and $B$ disjoint, finite and nonempty and $\min A<\min B$. Suppose that $P(s\mid t)=0$ for every subsplit $s\notin D$. Then

$$p(t)=\Big(\sum_{\substack{(V,Z)=s\in D\\V\cup Z=A}}\big(M(t\to s)\,p(s)\big)\,P(s\mid t)\Big)\circ\Big(\sum_{\substack{(V,Z)=s\in D\\V\cup Z=B}}\big(M(t\to s)\,p(s)\big)\,P(s\mid t)\Big),$$

where $\circ$ is the entrywise product.

A *subsplit DAG* has the root subsplits of all subtrees of the topologies in a given finite collection as its nodes, and an edge $t\to s$ when $t$ has two nonempty clades and the taxon set of $s$ is one of them. When $D$ is its set of nodes and $t\in D$, the two sums run over the edges out of the left and the right clade of $t$.

In the source the set $X$ is finite, a clade is a nonempty subset of $X$, and a subsplit of a clade $W$ is an unordered pair of disjoint clades with union $W$; the leaf subsplits $\{\{x\},\emptyset\}$ and one root subsplit $\{X,\emptyset\}$ are added. There the left clade of a subsplit with two nonempty clades is the lexicographically smaller one; of two disjoint nonempty clades, compared as increasing lists, it is the one with the smaller least taxon. A leaf subsplit is written $(\{x\},\emptyset)$. In the source the weights $P(s\mid t)$ are conditional probabilities of the child subsplits, each edge $t\to s$ of the DAG carries one branch length $\theta(t\to s)$, the substitution model gives the transition matrix $M(t\to s)=P(\theta(t\to s))$, and $\mathrm{obs}_x$ is the indicator vector of the state observed at the leaf $x$. This is not part of the formal statement.

See [Per-edge marginal likelihood on a subsplit DAG](per-edge-marginal-likelihood-on-a-subsplit-dag.md) for the likelihood of a single edge, and [Postorder computation of the marginal partial likelihood vectors of a subsplit DAG](postorder-computation-of-marginal-partial-likelihood-vectors.md) for all nodes at once.

## Proof sketch

Joining a topology $\tau_1$ on $A$ and a topology $\tau_2$ on $B$ at a new root gives each topology $\tau$ with root subsplit $t=(A,B)$ exactly once. Let $s_1$ and $s_2$ be the root subsplits of $\tau_1$ and $\tau_2$. The pruning recursion gives $p(\tau)=\big(M(t\to s_1)\,p(\tau_1)\big)\circ\big(M(t\to s_2)\,p(\tau_2)\big)$, and the weight factorizes as $P(\tau\mid t)=P(s_1\mid t)\,P(\tau_1\mid s_1)\,P(s_2\mid t)\,P(\tau_2\mid s_2)$. The sum over $\tau$ is therefore the entrywise product of a sum over $\tau_1$ and a sum over $\tau_2$. Grouping $\tau_1$ by $s_1$ and $\tau_2$ by $s_2$ gives the two sums of the theorem, since the subsplits outside $D$ have weight zero.

## Sources

- Jun SH, Nasif H, Jennings-Shaffer C, Rich DH, Kooperberg A, Fourment M, Zhang C, Suchard MA, Matsen FA, "A topology-marginal composite likelihood via a generalized phylogenetic pruning algorithm", Algorithms Mol Biol 2023 Jul 31;18:10, Equations (7)-(10), Lemma 1, <https://doi.org/10.1186/s13015-023-00235-1>, PMCID PMC10391877.
