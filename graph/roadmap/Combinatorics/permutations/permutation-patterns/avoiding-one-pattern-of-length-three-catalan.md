# Permutations avoiding a pattern of length three are counted by the Catalan numbers

Let $p = p_1 p_2 p_3$ be one of the six permutations of $\{1, 2, 3\}$, in one-line notation, and let $n \ge 0$ be an integer. A permutation $w = w_1 \cdots w_n$ of $\{1, \dots, n\}$ avoids $p$ if there are no positions $i_1 < i_2 < i_3$ such that, for all $a, b \in \{1, 2, 3\}$, $w_{i_a} < w_{i_b}$ if and only if $p_a < p_b$. The number of permutations of $\{1, \dots, n\}$ that avoid $p$ is the [Catalan number](../../catalan-numbers-lattice-paths/catalan-numbers/catalan-numbers-by-convolution/the-catalan-numbers-by-convolution.md)

$$C_n = \frac{1}{n+1} \binom{2n}{n}.$$

In particular, this number does not depend on $p$.

## Expansion

Reversing a word and replacing each letter $j$ by $n + 1 - j$ carry $132$ to $231$, $312$ and $213$, and $123$ to $321$, so it is enough to treat $132$ and $123$. For $n \ge 1$, a permutation $L\,n\,R$ avoids $132$ exactly when each letter of $L$ is greater than each letter of $R$ and both $L$ and $R$ avoid $132$; so the numbers for $132$ satisfy the recurrence $C_{m+1} = \sum_{i=0}^{m} C_i C_{m-i}$ with $C_0 = 1$, which defines the Catalan numbers; their closed form is a known theorem. To compare $123$ with $132$, following Simion and Schmidt (not read; unverified), fix the positions and the values of the left-to-right minima of a permutation. Among the permutations with these minima exactly one avoids $123$, the one whose other letters decrease, and exactly one avoids $132$, the one in which each other position receives, from left to right, the smallest unused letter that is greater than the minimum so far. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Simion and Schmidt's article for the number of permutations avoiding one pattern of length three, compare the statement with it and give the place.

## Depends on

- [The Catalan numbers by convolution](../../catalan-numbers-lattice-paths/catalan-numbers/catalan-numbers-by-convolution/the-catalan-numbers-by-convolution.md)

## Proof depends on

None.

## Sources

- R. Simion and F. W. Schmidt, "Restricted permutations", *European Journal of Combinatorics* 6 (1985), 383–406 (not read; unverified).
