# Lognormal law of the number of root ancestral configurations

**Setting.** A gene tree and a species tree have the same finite rooted binary topology $t$ with $n\ge1$ leaves, and there is one gene copy per species. A *root configuration* is a set of gene lineages that can be present just below the root of the species tree. Let $R(t)$ be the number of [root configurations](../../../../../coalescent-theory/multispecies-coalescent/lattices-of-ancestral-configurations/subtree-root-config.md), with $R(t)=0$ for a single leaf. Let $T(t)$ be the sum of $R(u)$ over the subtrees $u$ of $t$ rooted at all its nodes.

The topology is random, in one of two models on ordered binary trees, in which the two children of a node are told apart and leaves carry no labels:

- *uniform model*: each of the $C_{n-1}$ ordered binary trees with $n$ leaves has the same probability, where $C_k=\frac1{k+1}\binom{2k}k$ is the $k$-th Catalan number;
- *Yule–Harding model*: starting from a single leaf, $n-1$ times, a leaf chosen uniformly at random among the current leaves is replaced by a node with two leaves.

Write $R_n$ and $T_n$ for $R(t)$ and $T(t)$ at a random $t$ with $n$ leaves. Here $f_n\sim g_n$ means $f_n/g_n\to1$ as $n\to\infty$.

**Theorem.**

1. *(Recursive law.)* In both models $R_1=0$. Let $n\ge2$. The left subtree of the root has $j$ leaves, $1\le j\le n-1$, with probability

$$
p_n(j)=\frac{C_{j-1}C_{n-j-1}}{C_{n-1}}\ \text{(uniform)},\qquad p_n(j)=\frac1{n-1}\ \text{(Yule–Harding)},
$$

and for every integer $k\ge0$

$$
\mathbb P[R_n=k]=\sum_{j=1}^{n-1}p_n(j)\,\mathbb P\big[(R_j+1)(R'_{n-j}+1)=k\big],
$$

where $R'_{n-j}$ is independent of $R_j$ and has the law of the number of root configurations for $n-j$ leaves in the same model.

2. *(Lognormal law.)* For each of the two models there are constants $\mu>0$ and $\sigma^2>0$ with $\mathbb E[\log R_n]\sim\mu n$ and $\mathbb V[\log R_n]\sim\sigma^2n$, and for every real $x$

$$
\mathbb P\left[\frac{\log R_n-\mathbb E[\log R_n]}{\sqrt{\mathbb V[\log R_n]}}\le x\right]\longrightarrow\frac1{\sqrt{2\pi}}\int_{-\infty}^xe^{-s^2/2}\,ds .
$$

Here $\log0=0$, and the quotient is $0$ when the variance is $0$.

3. *(Yule–Harding moments.)* Let $k_e=1/(1-e^{-2\pi\sqrt3/9})$. There is a constant $k_v>1$ such that, in the Yule–Harding model, $\mathbb E[R_n]\sim k_e^n$ and $\mathbb V[R_n]\sim k_v^n$, and

$$
\limsup_{n\to\infty}\frac{\log\mathbb E[T_n]}n=\log k_e,\qquad \limsup_{n\to\infty}\frac{\log\mathbb V[T_n]}n=\log k_v,
$$

with $\log0=-\infty$ in these two formulas.

See [Numerical constants in the lognormal laws of root ancestral configurations](numerical-constants-in-the-lognormal-laws-of-root-ancestral-configurations.md) for the values of $\mu$, $\sigma^2$ and $k_v$.

## Remarks

- For a gene tree and a species tree, an *ancestral configuration* at an internal node of the species tree is a set of gene lineages that can be present just below that node; the root configurations are those at the root. Here the two trees have the same labeled topology, and $T(t)$ is the total number of ancestral configurations over all nodes. The number of ancestral configurations measures the cost of computing gene tree probabilities under the multispecies coalescent from these configurations.
- The conventions in item 2 do not matter for large $n$: $R_n\ge1$ for $n\ge2$, and the variance is positive for large $n$, since it is asymptotic to $\sigma^2n$.
- The uniform model gives the same law of $R_n$ as the uniform distribution on labeled topologies. An unordered topology with $s$ nodes whose two subtrees are isomorphic has $n!/2^s$ leaf labelings and $2^{n-1-s}$ orderings, and the quotient $n!/2^{n-1}$ of these numbers does not depend on the topology.
- The Yule–Harding model gives the same law of $R_n$ as the Yule–Harding distribution on labeled topologies. It is also the law of the ordered tree of a uniformly random ordered history: the $n-1$ successive choices of a leaf give $(n-1)!$ equally likely histories.
- In the Yule–Harding model the total number $T_n$ has the same exponential growth rates as $R_n$: both upper limits in item 3 are limits, so $\mathbb E[T_n]^{1/n}\to k_e$ and $\mathbb V[T_n]^{1/n}\to k_v$. Indeed, a tree with $n$ leaves has $2n-1$ nodes, and none of its subtrees has more root configurations than the tree itself, so $R_n\le T_n\le(2n-1)R_n$. Since $k_e^2<k_v$, the squares of the means are negligible in the variances. This is derived here.
- Numerically, $k_e\approx1.4253868$.

These remarks are not part of the formal statement.

## Proof sketch

(outline; not compared with the source's proof)

Let $n\ge2$. The root of the species tree sees, from each root subtree, either the single lineage that has coalesced at that subtree's root or one of its own root configurations, hence the product of $(R+1)$ factors. Taking logarithms turns the multiplicative recursion into an additive one, $\log(R_n) = \log(R_{I_n}+1) + \log(R^*_{n-I_n}+1)$, where $I_n$ is the number of leaves of the left root subtree and $R_{I_n}$ and $R^*_{n-I_n}$ are the numbers of root configurations of the left and the right root subtree, to which central limit theorems for additive functionals of random split trees apply, giving linear mean and variance. The mean growth $k_e$ comes from singularity analysis of the generating function.

(derived here from the prerequisites; not the source's proof)

Let again $n\ge2$. Just below the root of the species tree, each of the two root subtrees contributes either the single lineage in which its genes have all coalesced, or one of its own root configurations. So $R=(R_{\text{left}}+1)(R_{\text{right}}+1)$, and taking logarithms turns this into an additive recursion with an extra term $\log(1+1/R)\le\log2$ for each root subtree with at least two leaves. To such recursions central limit theorems for additive functionals of random trees apply. For the mean in the Yule–Harding model, the function $W(z)=\sum_{n\ge1}(\mathbb E[R_n]+1)z^{n-1}$ satisfies $W'=W^2+(1-z)^{-2}$ and $W(0)=1$, and its singularity nearest to $0$ is a simple pole at $1/k_e$ with residue $-1$. The second moment is treated in the same way.

## Sources

- Filippo Disanto, Michael Fuchs, Ariel R. Paningbatan and Noah A. Rosenberg, "The distributions under two species-tree models of the number of root ancestral configurations for matching gene trees and species trees", arXiv:2006.09106 (2020), Propositions 1-7, <https://doi.org/10.48550/arXiv.2006.09106>.
