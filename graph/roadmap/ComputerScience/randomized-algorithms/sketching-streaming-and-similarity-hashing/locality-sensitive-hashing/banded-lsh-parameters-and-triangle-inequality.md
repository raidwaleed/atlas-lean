# Banded LSH parameters and Charikar's triangle inequality

For natural numbers $L$ and $k$ and a real number $p$ let $s(p) = 1 - (1 - p^k)^L$, and let $\log$ be the natural logarithm.

1. If $0 \le p \le 1$, $\delta > 0$ and $\log(1/\delta) \le Lp^k$, then $1 - \delta \le s(p)$.
2. If $0 \le p \le 1$, then $s(p) \le Lp^k$.
3. Let $h$ be a random hash function on a set $X$ with values in a finite set, and let the family be [locality-sensitive](locality-sensitive-hash-families.md) for a real-valued distance $d$ on $X$ with cutoffs $d_1 < d_2$ and probabilities $0 \le p_2 < p_1 \le 1$: every collision event $\{h(x) = h(y)\}$ is measurable, its probability is at least $p_1$ if $d(x, y) \le d_1$, and it is at most $p_2$ if $d(x, y) \ge d_2$. Then for all $\delta, \delta' > 0$ there are a natural number $k$ and $L = \max(0, \lceil\log(1/\delta)/p_1^k\rceil)$ such that, for $L$ bands of $k$ rows of independently drawn hash functions, every pair with $d(x, y) \le d_1$ becomes a [candidate](band-candidate.md) with probability at least $1 - \delta$, and every pair with $d(x, y) \ge d_2$ becomes one with probability at most $\delta'$.
4. (Charikar) For any family of hash functions indexed by seeds drawn from a probability measure, with measurable collision events, $D(x, y) = 1 - \Pr[h(x) = h(y)]$ satisfies the triangle inequality $D(x, z) \le D(x, y) + D(y, z)$.
5. For subsets $A$, $B$, $C$ of a finite linearly ordered set such that $A \cup B$, $B \cup C$ and $A \cup C$ are nonempty, the Jaccard distance $J(A, B) = 1 - |A \cap B|/|A \cup B|$ satisfies $J(A, C) \le J(A, B) + J(B, C)$.

## Remarks

When $p$ is the probability that a single hash function makes a pair collide, $s(p)$ is the [banding probability](banding-prob.md): the probability that the pair becomes a candidate for $L$ bands of $k$ rows of independently drawn hash functions. This is not part of the formal statement.

Part 3 also holds for a hash family that is $(p_1, p_2)$-sensitive for relations near/far with $0 \le p_2 < p_1 \le 1$, and for hash values in any set. Here near and far are two relations on $X$, the collision event of every near pair and of every far pair is measurable, near pairs collide with probability at least $p_1$, and far pairs collide with probability at most $p_2$. Then for all $\delta, \delta' > 0$ there are a natural number $k$ and $L = \max(0, \lceil\log(1/\delta)/p_1^k\rceil)$ such that, for $L$ bands of $k$ rows of independently drawn hash functions, near pairs become candidates with probability at least $1 - \delta$ and far pairs with probability at most $\delta'$. The reason is that the argument for part 3 uses only these two bounds on the probability of a collision. This is not part of the formal statement.

## Proof sketch

(outline; not compared with the source's proof)

For part 1, $0 \le 1 - p^k \le e^{-p^k}$, so $(1 - p^k)^L \le e^{-Lp^k} \le \delta$. Part 2 is the union bound over the bands, or Bernoulli's inequality.

For part 3, a pair that one hash function makes collide with probability $p$ becomes a candidate with probability $s(p)$, and $s$ is nondecreasing on $[0, 1]$. The choice of $L$ gives $\log(1/\delta) \le Lp_1^k$, so part 1 gives the bound for near pairs. For far pairs, part 2 gives the bound $Lp_2^k$, and $L \le \max(\log(1/\delta), 0)/p_1^k + 1$, so

$$
Lp_2^k \le \max(\log(1/\delta), 0)\,(p_2/p_1)^k + p_2^k.
$$

The right-hand side tends to $0$ as $k$ grows, since $0 \le p_2/p_1 < 1$ and $0 \le p_2 < 1$.

Part 4 follows from $\{h(x) \ne h(z)\} \subseteq \{h(x) \ne h(y)\} \cup \{h(y) \ne h(z)\}$. Part 5 is part 4 for the [min-hash](../minhash-and-jaccard-similarity/min-hash.md) of a set under a uniformly random permutation, because two sets with nonempty union have the same min-hash with probability $|A \cap B|/|A \cup B|$; see [MinHash collision probability](../minhash-and-jaccard-similarity/uniform-on-min-hash-collision.md).

## Related topics

- [Amplification of locality-sensitive families by banding](amplification-of-locality-sensitive-families-by.md)

## Sources

- M. S. Charikar, "Similarity Estimation Techniques from Rounding Algorithms", Proceedings of the 34th ACM Symposium on Theory of Computing, 2002.
- J. Leskovec, A. Rajaraman and J. D. Ullman, "Mining of Massive Datasets", Cambridge University Press, 2020.
- P. Indyk and R. Motwani, "Approximate Nearest Neighbors: Towards Removing the Curse of Dimensionality", Proceedings of the 30th ACM Symposium on Theory of Computing, 1998.
