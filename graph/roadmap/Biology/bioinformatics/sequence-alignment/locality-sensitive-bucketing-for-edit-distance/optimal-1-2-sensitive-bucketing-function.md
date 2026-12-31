# Optimal (1, 2)-sensitive bucketing function

**Setting.** Fix an alphabet $\Sigma$ with $|\Sigma| > 1$ and $n \ge 1$, and let $S_n = \Sigma^n$ with the Levenshtein (edit) distance $\operatorname{edit}$. For a set $B$ of buckets, a bucketing function is a map $f : S_n \to \mathcal{P}(B)$. For integers $0 \le d_1 < d_2$, $f$ is **$(d_1, d_2)$-sensitive** if for all $s, t \in S_n$

$$\operatorname{edit}(s,t) \le d_1 \Rightarrow f(s) \cap f(t) \neq \emptyset, \qquad \operatorname{edit}(s,t) \ge d_2 \Rightarrow f(s) \cap f(t) = \emptyset.$$

Requiring $|f(s)| = 1$ for all $s$ recovers deterministic locality-sensitive hashing. Write $N^d_n(s) = \{t \in S_n : \operatorname{edit}(s,t) \le d\}$.

**Lemma 1 (packing lower bound).** If $N^{d_1}_n(s)$ contains $x$ sequences with pairwise edit distance at least $d_2$, then every $(d_1,d_2)$-sensitive $f$ has $|f(s)| \ge x$.

**Theorem 1.** Let $B = \{1, \dots, n|\Sigma|^{n-1}\}$. There is a $(1,2)$-sensitive bucketing function $f : S_n \to \mathcal{P}(B)$ with $|f(s)| = n$ for every $s \in S_n$, and every bucket contains exactly $|\Sigma|$ sequences. No $(1,2)$-sensitive bucketing function exists with fewer buckets, or with $|f(s)| < n$ for some $s$.

Such an $f$ is given by the following numbering. Order the letters as $\sigma_1<\dots<\sigma_{|\Sigma|}$ and scan the sequences of $S_n$ in lexicographic order, each from left to right. Each occurrence of $\sigma_1$, at a position $i$ of a sequence $r$, opens the next bucket, numbered from $1$, which consists of the $|\Sigma|$ sequences obtained from $r$ by putting any letter at position $i$. So $f(s)$ consists, for $i=1,\dots,n$, of the bucket that $s$ with its $i$-th letter replaced by $\sigma_1$ opens at position $i$.

Moreover, for this $f$ the $n$ bucket numbers of any given $s$ can be computed directly in $O(n)$ arithmetic operations, with a constant that depends on neither $n$ nor $\Sigma$. So the restriction of $f$ to any finite $X \subseteq S_n$ (for example the $n$-mers of a genome) is computable in $O(n|X|)$ arithmetic operations. Here an addition, a multiplication or a comparison with zero counts as one operation, whatever the size of the numbers.

## Sources

- K. Chen, M. Shao, "Locality-sensitive bucketing functions for the edit distance", Algorithms for Molecular Biology 18 (2023) 7, Lemmas 1–5 and Theorem 1, <https://doi.org/10.1186/s13015-023-00234-2>, PMCID PMC10367278.
