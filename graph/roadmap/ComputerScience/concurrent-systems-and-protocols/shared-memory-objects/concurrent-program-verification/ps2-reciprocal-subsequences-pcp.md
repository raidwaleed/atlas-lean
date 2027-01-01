# Reciprocal subsequences in the Post correspondence problem

Let $((u_1,v_1),\ldots,(u_n,v_n))$ be an instance of the [Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md) with $n\ge 1$ and all words nonempty over a finite alphabet. Let $I=(i_1,\ldots,i_k)$ and $J=(j_1,\ldots,j_m)$ be finite index sequences with entries in $\{1,\ldots,n\}$ and $k\ge 1$. Put $V(I)=v_{i_1}\cdots v_{i_k}$ and $U(J)=u_{j_1}\cdots u_{j_m}$. Suppose each of $I$ and $J$ is a subsequence of the other, and each of $V(I)$ and $U(J)$ is a subsequence of the other. Here a sequence is a subsequence of another if some strictly increasing map from its positions to the positions of the other preserves the entries. Then:

1. $I=J$ and $V(I)=U(J)$; in particular $k=m$, and $V(I)$ and $U(J)$ have the same length;
2. any four strictly increasing maps that show these subsequence relations are onto, so they use every position;
3. the dominoes $(u_{i_1},v_{i_1}),\ldots,(u_{i_k},v_{i_k})$ form a nonempty solution of the instance, so the instance is solvable.

## Proof sketch

Each of two sequences that are subsequences of each other is at most as long as the other, so their finite lengths are equal. A strictly increasing map between the positions of two sequences of the same finite length is the identity on positions.

## Sources

- Parosh Aziz Abdulla, Mohamed Faouzi Atig, Adwait Godbole, Shankara Narayanan Krishna and Viktor Vafeiadis, "The Decidability of Verification under PS 2.0", ESOP (2021), doi:10.1007/978-3-030-72019-3_1; arXiv:2007.09944v5, Section 3, proof of Theorem 3.1, pp. 1:11–1:12 (equality of the two index streams and of the two concatenated letter streams).
