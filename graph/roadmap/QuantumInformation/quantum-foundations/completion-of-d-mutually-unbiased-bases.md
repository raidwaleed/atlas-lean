# Completion of d mutually unbiased bases in dimension d

Let $d\ge2$ be an integer. Two orthonormal bases $B$ and $B'$ of $\mathbb C^d$ are *mutually unbiased* if $|\langle u,v\rangle|^2=1/d$ for all $u\in B$ and $v\in B'$. Let $B_1,\dots,B_k$ be orthonormal bases of $\mathbb C^d$, any two of which are mutually unbiased.

1. Then $k\le d+1$.
2. If $k=d$, there is an orthonormal basis $B_{d+1}$ of $\mathbb C^d$ that is mutually unbiased to each of $B_1,\dots,B_d$. It is unique up to the order of its vectors and multiplication of each vector by a complex number of modulus one.

So the largest number of pairwise mutually unbiased bases of $\mathbb C^d$ is never equal to $d$. For $d=6$ this means that six pairwise mutually unbiased bases exist if and only if seven exist. The statement does not say that either family exists.

## Depends on

- [Every finite-dimensional real or complex inner product space has an orthonormal basis](../../Analysis/hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md)

## Proof depends on

- [The traceless diagonal spaces of mutually unbiased bases are orthogonal](traceless-diagonal-spaces-of-unbiased-bases-are-orthogonal.md), for item 1 and the dimension of the remaining space
- [For d mutually unbiased bases, conjugation by the remaining space is a projection](conjugation-sum-for-d-unbiased-bases-is-a-projection.md)
- [Fixed points of a unital sum of Hermitian conjugations](fixed-points-of-a-unital-sum-of-hermitian-conjugations.md)
- [Simultaneous diagonalization theorem](../not-yet-classified/part-01/commute-iff-exists-orthonormal-basis-for.md), for a common orthonormal eigenbasis of commuting Hermitian matrices

## Expansion

First compare item 1 with W. K. Wootters and B. D. Fields, *Optimal state-determination by mutually unbiased measurements* (Annals of Physics 191, 1989) (not read; unverified), and item 2 with M. Weiner, *A gap for the maximum number of mutually unbiased bases* (Proceedings of the American Mathematical Society 141, 2013) (not read; unverified). The three steps, the orthogonality of the traceless diagonal matrices of the bases, the projection given by the sum of conjugations by an orthonormal basis of the remaining space, and the commutation of its fixed matrices with the $a_j$, have pages, listed above. It remains to settle them.

## Sources

- The statements are known; the proofs given with this page are derived here.
