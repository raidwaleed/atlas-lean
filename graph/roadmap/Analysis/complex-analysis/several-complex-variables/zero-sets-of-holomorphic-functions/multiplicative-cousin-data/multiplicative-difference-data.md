# Multiplicative Cousin data

Let $n\ge0$, let $U\subseteq\mathbb C^n$, and let $(U_i)_{i\in I}$ be a family of subsets of $\mathbb C^n$. For each pair $i,j\in I$ let $h_{ij}$ be a complex function on $U_i\cap U_j$. The functions $h_{ij}$ are called multiplicative Cousin data on the cover $(U_i)_{i\in I}$ of $U$ when

- every $U_i$ is open and $\bigcup_{i\in I}U_i=U$;
- every $h_{ij}$ is holomorphic on $U_i\cap U_j$, that is, complex differentiable at each point of this open set;
- $h_{ij}h_{ji}=1$ on $U_i\cap U_j$ for all $i,j\in I$;
- $h_{ij}h_{jk}h_{ki}=1$ on $U_i\cap U_j\cap U_k$ for all $i,j,k\in I$.

The indices may coincide, and an empty overlap imposes no condition.

See [Holomorphic splitting of multiplicative Cousin data](holomorphic-splitting-of-cousin-data.md) for the quotients $a_i/a_j$, and [Solvability of the multiplicative Cousin problem](solvability-of-the-multiplicative-cousin-problem.md) for the problem on $U$.

## Remarks

For multiplicative Cousin data, $U$ is open, as a union of open sets. Each $h_{ij}$ has no zero on $U_i\cap U_j$, since $h_{ij}h_{ji}=1$ there. The conditions with equal indices give $h_{ii}^2=h_{ii}^3=1$, so that $h_{ii}=1$ on $U_i$. This is not part of the definition.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §4.6, Definition 4.6.7, p. 154.

## Related topics

- [Hermitian holomorphic line bundles in local frames](../../../../../AlgebraicGeometry/arakelov-geometry/arithmetic-positivity-and-volumes/hermitian-lines.md): its nonzero changes of frame satisfy a multiplicative cocycle identity, but its metric compatibility is not an assumption on Cousin data, and it does not assert that all such data split.
