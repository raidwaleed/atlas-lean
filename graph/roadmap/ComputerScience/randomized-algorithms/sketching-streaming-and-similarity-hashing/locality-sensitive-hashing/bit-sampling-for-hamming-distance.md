# Bit sampling for the Hamming distance

Let $n \ge 1$, and consider the words $x = (x_1, \dots, x_n)$ of length $n$ over an alphabet, finite or infinite. The Hamming distance $d_H(x, y)$ is the number of positions $i$ with $x_i \ne y_i$. Hash a word $x$ by its letter $x_i$ at a coordinate $i$ drawn uniformly from $\{1, \dots, n\}$. Then two words $x$ and $y$ collide with probability exactly

$$
\Pr_i[x_i = y_i] = 1 - \frac{d_H(x, y)}{n}.
$$

Hence, if the alphabet is finite, bit sampling is $(r_1, r_2, 1 - r_1/n, 1 - r_2/n)$-[sensitive](locality-sensitive-hash-families.md) for the Hamming distance for all real numbers $r_1 < r_2$.

## Proof sketch

(outline; not compared with the source's proof)

The hashes collide exactly when the sampled coordinate is one of the $n - d_H(x, y)$ positions where the words agree.

## Remarks

The alphabet is finite in the second part because a locality-sensitive family has its hash values in a finite set.

The two bounds hold over any alphabet: for all real numbers $r_1 < r_2$, two words at Hamming distance at most $r_1$ collide with probability at least $1 - r_1/n$, and two words at Hamming distance at least $r_2$ collide with probability at most $1 - r_2/n$. This follows from the exact probability of a collision. In this sense bit sampling is $(r_1, r_2, 1 - r_1/n, 1 - r_2/n)$-sensitive for the Hamming distance whenever $r_1 < r_2$, also over an infinite alphabet. This is not part of the formal statement.

## Related topics

- [Approximate near neighbours in Hamming space by bit sampling](../approximate-near-neighbor-search/hamming-near-neighbors-by-bit-sampling.md)

## Sources

- P. Indyk and R. Motwani, "Approximate Nearest Neighbors: Towards Removing the Curse of Dimensionality", Proceedings of the 30th ACM Symposium on Theory of Computing, 1998.
- J. Leskovec, A. Rajaraman and J. D. Ullman, "Mining of Massive Datasets", Cambridge University Press, 2020.
