# Postorder computation of the marginal partial likelihood vectors of a subsplit DAG

Let $X$ be a nonempty totally ordered set of taxa. Subsplits, the finite set $S$ of states, the commutative semiring $R$, the weights $P(s\mid t)\in R$, the matrices $M(t\to s)$, the tip vectors $\mathrm{obs}_x$ and the marginal partial likelihood vectors $p(t)$ are those of [Generalized pruning recursion on a subsplit DAG](generalized-pruning-recursion-on-a-subsplit-dag.md). The taxon set of a subsplit $(V,Z)$ is $V\cup Z$.

**Theorem.** Let $D$ be a finite set of subsplits, each of them either $(\{x\},\emptyset)$ for a taxon $x$ or $(V,Z)$ with $V$ and $Z$ disjoint and nonempty and $\min V<\min Z$. Suppose that $P(s\mid t)=0$ whenever $t\in D$ and $s\notin D$. A *postorder* of $D$ lists each node once and lists $s\in D$ before $t=(V,Z)\in D$ whenever $Z\ne\emptyset$ and the taxon set of $s$ is $V$ or $Z$. Go through the list once. At a node $(\{x\},\emptyset)$ store $q(t)=\mathrm{obs}_x$, and at each other node $t=(V,Z)$ store

$$q(t)=\Big(\sum_{\substack{(A,B)=s\in D\\A\cup B=V}}\big(M(t\to s)\,q(s)\big)\,P(s\mid t)\Big)\circ\Big(\sum_{\substack{(A,B)=s\in D\\A\cup B=Z}}\big(M(t\to s)\,q(s)\big)\,P(s\mid t)\Big),$$

computed from the vectors stored before, where $\circ$ is the entrywise product. A postorder of $D$ exists, and for every postorder the vector stored at each $t\in D$ is $p(t)$.

When $D$ is the set of nodes of a subsplit DAG, a postorder of $D$ is a postorder traversal of the DAG: each node comes after all nodes to which it has an edge.

## Proof sketch

If $s$ has to stand before $t$, then the taxon set of $s$ is strictly smaller than that of $t$, so ordering $D$ by the size of the taxon set gives a postorder. The formula for $q(t)$ uses only the vectors of nodes $s$ that have to stand before $t$, which are known when $t$ is reached. By induction along the list each stored vector is $p(t)$, since the recursion holds at every node with two nonempty clades and $p((\{x\},\emptyset))=\mathrm{obs}_x$.

The proof uses [Generalized pruning recursion on a subsplit DAG](generalized-pruning-recursion-on-a-subsplit-dag.md).

## Sources

- Jun SH, Nasif H, Jennings-Shaffer C, Rich DH, Kooperberg A, Fourment M, Zhang C, Suchard MA, Matsen FA, "A topology-marginal composite likelihood via a generalized phylogenetic pruning algorithm", Algorithms Mol Biol 2023 Jul 31;18:10, Lemma 1, <https://doi.org/10.1186/s13015-023-00235-1>, PMCID PMC10391877.
