# Finiteness of the maximal spectrum under prime absorbance

Let $R$ be a commutative ring with $1\ne 0$. Suppose $R$ has [prime absorbance](absorbing-prime-intersections.md): for every [prime ideal](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md) $\mathfrak p$ and every family of prime ideals $(\mathfrak q_i)_{i\in I}$, possibly infinite,

$$
\bigcap_{i\in I}\mathfrak q_i\subseteq\mathfrak p
\quad\Longrightarrow\quad
\mathfrak q_i\subseteq\mathfrak p\text{ for some }i\in I.
$$

Then $\operatorname{Max}(R)$, the set of [maximal ideals](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md) of $R$, is finite. The conclusion concerns maximal ideals, not all prime ideals.

The same holds for the zero ring, which has no prime ideals and no maximal ideals.

## Proof sketch

For $R\ne0$ give $\operatorname{Max}(R)$ the subspace topology from $\operatorname{Spec}(R)$; [every maximal ideal is prime](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal-is-prime.md). Let $\mathfrak m$ be a maximal ideal. Since $R$ has prime absorbance, by [When the primes below each prime form a principal open](principal-open-generizations.md) the prime ideals contained in $\mathfrak m$ form a principal open subset of $\operatorname{Spec}(R)$. The only maximal ideal among them is $\mathfrak m$ itself, so $\{\mathfrak m\}$ is relatively open in $\operatorname{Max}(R)$. These singletons cover $\operatorname{Max}(R)$, which is quasicompact by [Quasicompactness of the maximal ideal subspace](quasicompactness-of-the-maximal-ideal-subspace.md). So finitely many of them cover it, and $\operatorname{Max}(R)$ is finite; see [Compactness by finite subcovers](../../../../../Topology/compactness/compact-subsets/finite-subcover.md).

## Sources

- A. Tarizadeh and J. Chen, [*Avoidance and absorbance*](https://arxiv.org/pdf/2006.12332v1), *Journal of Algebra* 582 (2021), 88–99, arXiv:2006.12332v1 (22 June 2020), §4, Corollary 4.4, p. 7, and its proof on p. 8 (not read; unverified).
