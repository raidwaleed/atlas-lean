# Distances along a substitution path

Let $x,y$ be words of the same length $n\ge 0$ over an alphabet with decidable equality. A *substitution* changes the symbol at exactly one position of a word to a different symbol of the alphabet. The [Hamming distance](triangle-inequality-for-hamming-distance.md) $d_H$ of two words of length $n$ is the number of positions where they differ. List the positions where $x$ and $y$ differ as $i_1,\ldots,i_L$, in any order without repetition, so that $L=d_H(x,y)$. Put $u_0=x$, and for $1\le k\le L$ form $u_k$ from $u_{k-1}$ by setting position $i_k$ to $y_{i_k}$ and leaving all other positions unchanged.

Then $u_L=y$, and each step from $u_{k-1}$ to $u_k$ is a substitution. For $0\le p\le q\le L$ the words $u_p$ and $u_q$ differ exactly at the positions $i_{p+1},\ldots,i_q$, so

$$
d_H(u_p,u_q)=q-p .
$$

In particular, let any subset of the indices $0,\ldots,L$ be retained in increasing order. Two neighbours $u_p$ and $u_q$ in the retained sequence differ in just one position if and only if $q=p+1$, that is, if no index between them was dropped.

For $x=y$, including words of length zero, the path consists of $u_0$ only.

## Proof sketch

The word $u_k$ has the symbol of $y$ at the positions $i_1,\ldots,i_k$ and the symbol of $x$ at all other positions. Compare $u_p$ and $u_q$ position by position. They agree outside $i_{p+1},\ldots,i_q$. At these positions $u_p$ has the symbol of $x$ and $u_q$ has the symbol of $y$, which are different. So the positions where they differ form the [finite set](../../../SetTheory/finite-sets/finite-set.md) $\{i_{p+1},\ldots,i_q\}$, and it has $q-p$ elements because the list has no repetition. The case $q=p+1$ gives the single steps, and $u_L=y$ because the list contains every position where $x$ and $y$ differ.

## Related results

- [Hamming distance is the least number of substitutions](hamming-distance-is-the-least-number-of-substitutions.md)

## Sources

- R. W. Hamming, "Error Detecting and Error Correcting Codes", Bell System Technical Journal 29 (1950), 147–160, DOI 10.1002/j.1538-7305.1950.tb00463.x: background for the distance, in the binary case (not read; unverified).

The statement and its proof are derived here, for words of fixed length.
