# Manacher's algorithm for all palindromic radii

Let $w$ be a word of length $n\ge0$ over any alphabet, with positions $0,\dots,n-1$, and write $\mathrm{rad}_w(c)$ for its [maximal palindromic radius](maximal-palindromic-radius.md) at the center $c\in\{0,\dots,2n\}$. **Manacher's algorithm** scans the centers $c=0,1,\dots,2n$ in this order. It maintains a center $C$ whose maximal palindrome reaches furthest right, and the end $R$ of that palindrome, the position after its last letter; at first $C=R=0$. At a center $c<2R$ it starts with the radius $\min(\mathrm{rad}_w(2C-c),\,R-\lceil c/2\rceil)$, otherwise with $0$, and extends it by direct comparisons of the two letters outside while they exist and are equal. It replaces $C$ and $R$ only when the new palindrome ends further right.

There is an absolute constant $K$ such that a fixed [word-RAM](../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md) program for this algorithm, on every such word, halts after at most $K(n+1)$ instructions, with $\mathrm{rad}_w(c)$ written for all $2n+1$ centers $c$, together with the start and the length of a longest palindromic factor of $w$.

Here the words have $b$ bits, for any $b$ with $3n+2\le2^b$, and the memory has $3n+2$ cells. The input is $n$ followed by one word for each letter of $w$, with equal words exactly for equal letters, and all other cells are zero at the start.

## Remarks

**Manacher's algorithm.** It computes $\mathrm{rad}_w(c)$ for all $2n + 1$ centers and the span of a longest palindromic factor, and on the word RAM it runs in $O(n + 1)$ instructions. This holds also with a memory of more than $3n+2$ cells whose addresses fit into a word, if the cells after the input are zero at the start: the run above uses only the first $3n+2$ cells, so it is the same. This is not part of the formal statement.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

Inside the current palindrome, the factor about $c$ mirrors the factor about $2C - c$, which justifies the initialization. If the mirror initialization ends short of the old $R$, reflection rules out a successful next comparison. Each successful comparison reaches a distinct exclusive right end point beyond the $R$ stored at the start of the center, and the update after the center records the last one; so at most $n$ comparisons succeed. At most one mismatch per center gives at most $2n+1$ failures.

## Sources

- G. Manacher, "A New Linear-Time On-Line Algorithm for Finding the Smallest Initial Palindrome of a String", Journal of the ACM 22(3), 1975.
- A. Apostolico, D. Breslauer and Z. Galil, "Parallel Detection of All Palindromes in a String", Theoretical Computer Science 141(1-2), 1995.
