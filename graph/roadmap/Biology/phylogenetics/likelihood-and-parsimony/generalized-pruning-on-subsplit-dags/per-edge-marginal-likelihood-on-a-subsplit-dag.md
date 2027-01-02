# Per-edge marginal likelihood on a subsplit DAG

Subsplits, root subsplits, edges $t\to s$ of a topology, the weights $P(\tau\mid t)$ and the vectors $p(\tau)$ and $p(t)$ are those of [Generalized pruning recursion on a subsplit DAG](generalized-pruning-recursion-on-a-subsplit-dag.md), with real weights, matrices and vectors.

**Nodes and prior.** Let $X$ be a totally ordered set of taxa, $L\subseteq X$ finite, and $D$ a finite set of subsplits, each of them either $(\{x\},\emptyset)$ for a taxon $x$ or $(V,Z)$ with $V$ and $Z$ disjoint and nonempty and $\min V<\min Z$. The taxon set of $(V,Z)$ is $V\cup Z$. Let $P_0(q)$ and $P(s\mid t)$ be nonnegative real weights such that

- $P_0(q)=0$ unless $q\in D$ and $q$ has taxon set $L$, and $\sum_{q}P_0(q)=1$;
- for every $t=(V,Z)\in D$ with $Z\ne\emptyset$, $P(s\mid t)=0$ unless $s\in D$ and the taxon set of $s$ is $V$ or $Z$, and for each of the two clades $C\in\{V,Z\}$ the weights $P(s\mid t)$ of the $s\in D$ with taxon set $C$ sum to $1$.

A *topology of $D$* is a rooted binary topology on $L$ for which the root subsplits of all subtrees, the single leaves included, lie in $D$. Its prior weight is $P(\tau)=P_0(q)\,P(\tau\mid q)$, where $q$ is its root subsplit.

**Likelihoods.** Let $S$ be a finite set of states, $M(t\to s)$ a real $S\times S$ matrix for each pair of subsplits, $\mathrm{obs}_x\in\mathbb R^S$ a tip vector for each taxon $x$, and $\pi\in\mathbb R^S$ a root vector. The likelihood of a topology is $\mathcal L(\tau)=\sum_{a\in S}\pi_a\,p(\tau)_a$. For subsplits $t$ and $s$ the *per-edge marginal likelihood* is

$$\ell(t\to s)=\sum_{\tau\ni t\to s}\mathcal L(\tau)\,\frac{P(\tau)}{P(t\to s)},\qquad P(t\to s)=\sum_{\tau\ni t\to s}P(\tau),$$

both sums over the topologies of $D$ that contain the edge $t\to s$; a quotient with denominator zero is $0$.

**Rootward contexts.** A *context* $c$ of the edge $t\to s$ is what remains of a topology of $D$ that contains $t\to s$ when the subtree with root subsplit $s$ is removed; two topologies that differ only in that subtree have the same context.

- $P(c)$ is the product of $P_0$ at the root subsplit and of the weights $P(s'\mid t')$ of all edges of the topology other than $t\to s$ and the edges below $s$.
- Let $t_0,t_1,\dots,t_k=t$ be the path from the root to $t$, and let $\sigma_j$ be the subtree at the child of $t_j$ that does not lie on the path to $s$, with root subsplit $q_j$. Put $o_0=\pi$ and, for $j\lt k$ and $b\in S$,

    $$o_{j+1}(b)=\sum_{a\in S}o_j(a)\,M(t_j\to t_{j+1})_{ab}\,\big(M(t_j\to q_j)\,p(\sigma_j)\big)_a.$$

    The *rootward partial likelihood vector* of $c$ is $r_c(a)=o_k(a)\,\big(M(t\to q_k)\,p(\sigma_k)\big)_a$.

For the edge $t\to s$, summing over its contexts $c$, put

$$r(t)=\sum_{c}r_c\,P(c),\qquad P(t)=\sum_{c}P(c).$$

**Theorem.** Let $t,s\in D$ be such that the taxon set of $s$ is one of the two clades of $t$, and suppose that $P(t)\ne0$ and $P(s\mid t)\ne0$. Then

$$\ell(t\to s)=\frac{r(t)^{\top}M(t\to s)\,p(s)}{P(t)}.$$

For $t,s\in D$ as in the theorem, the vector $r(t)$ and the weight $P(t)$ depend on $s$ only through its taxon set: they are the same for all $s\in D$ that have the same clade of $t$ as taxon set. This is not part of the formal statement.

Suppose that the matrices $M(t\to s)$ are the transition matrices of a substitution model with a branch length on each edge, that $\pi$ is its root distribution, and that the tip vectors are the likelihoods of the observations at a site. For several sites and a given edge $t\to s$ with $P(t)\ne0$ and $P(s\mid t)\ne0$, the product of the per-edge marginal likelihoods over the sites is a composite likelihood for the branch length of this edge, which varies while the other branch lengths are fixed. So the branch lengths can be optimized one edge at a time. This is not part of the formal statement.

If $L$ has at least two taxa, the source has a root subsplit $\rho=\{L,\emptyset\}$ with an edge $\rho\to q$ to the root subsplit $q$ of each topology; $P_0(q)$ is then the conditional probability $P(q\mid\rho)$, and $P(\tau)$ is the product of the weights $P(s\mid t)$ over all edges $t\to s$ of $\tau$, the edge $\rho\to q$ included. For this edge there is a similar identity: if $P_0(q)\ne0$, then the sum of $\mathcal L(\tau)\,P(\tau)/P_0(q)$ over the topologies $\tau$ of $D$ with root subsplit $q$ is $\sum_{a\in S}\pi_a\,p(q)_a$. This is not part of the formal statement.

## Remarks

If $D$ is the set of the root subsplits of all subtrees of one topology on $L$, then the recursion for $p$ and the identity of the theorem reduce to the classical two-pass pruning algorithm. This is not part of the formal statement.

## Proof sketch

Let $\tau$ be a topology of $D$ that contains $t\to s$, with context $c$ and subtree $\tau_s$ at $s$. Pruning across the edge gives $\mathcal L(\tau)=r_c^{\top}M(t\to s)\,p(\tau_s)$, and the prior weight splits as $P(\tau)=P(c)\,P(s\mid t)\,P(\tau_s\mid s)$. Every context can be combined with every topology $\tau_s$ with root subsplit $s$ whose subsplits lie in $D$, and the weights $P(\tau_s\mid s)$ of these sum to $1$, so $P(t\to s)=P(t)\,P(s\mid t)$. A topology with root subsplit $s$ that has a subsplit outside $D$ has $P(\tau_s\mid s)=0$. Dividing by $P(t\to s)$ and summing over $c$ and $\tau_s$ separately gives $r(t)$ and $p(s)$.

## Sources

- Jun SH, Nasif H, Jennings-Shaffer C, Rich DH, Kooperberg A, Fourment M, Zhang C, Suchard MA, Matsen FA, "A topology-marginal composite likelihood via a generalized phylogenetic pruning algorithm", Algorithms Mol Biol 2023 Jul 31;18:10, Equations (22)-(26), Lemma 3, <https://doi.org/10.1186/s13015-023-00235-1>, PMCID PMC10391877.
