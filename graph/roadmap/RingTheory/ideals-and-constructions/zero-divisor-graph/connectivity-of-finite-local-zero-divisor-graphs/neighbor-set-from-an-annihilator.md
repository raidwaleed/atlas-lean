# The neighbor set of a zero divisor from its annihilator

**Lemma (unpacking Akhtar and Lee, §2, Definition 2.1, p. 416).** Let $R$ be a finite commutative ring with identity $1\ne 0$, and let $x$ be a [nonzero zero divisor](../vertex.md). Write $N_{\Gamma_R}(x)$ for the set of neighbors of $x$ in the [zero-divisor graph](../zero-divisor-graph.md), viewed as a subset of $R$, and put $\operatorname{ann}(x)=\{y\in R:yx=0\}$. Then

$$N_{\Gamma_R}(x)=\operatorname{ann}(x)\setminus\{0,x\}.$$

## Proof

A neighbor of $x$ is a vertex, so it is nonzero; by [Adjacency in the zero-divisor graph](../adj-iff.md) it is distinct from $x$ and has product zero with $x$. Conversely, if $y$ belongs to the set on the right, then $x\ne 0$ and $yx=0$ witness that $y$ is a zero divisor, and $y\ne0$. Thus $y$ is a vertex, by [Vertices are the nonzero zero divisors](../exists-vertex-iff.md), and since $y\ne x$ and $yx=0$, it is adjacent to $x$.

## Related results

- [Counting the neighbors of a zero divisor by its annihilator](degree-from-an-annihilator.md)

## Sources

- R. Akhtar and L. Lee, [*Connectivity of the zero-divisor graph for finite rings*](https://doi.org/10.2140/involve.2016.9.415), *Involve* 9 (2016), 415–422, §2, p. 416, Definition 2.1 and the two paragraphs immediately following it.
