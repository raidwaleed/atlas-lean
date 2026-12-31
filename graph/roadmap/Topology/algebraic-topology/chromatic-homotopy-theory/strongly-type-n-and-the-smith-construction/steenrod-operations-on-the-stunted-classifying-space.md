# The operations $Q_i$ and $P_t^0$ on the stunted classifying space at an odd prime

Let $p$ be an odd prime and $n$ a positive integer. Take $B$, its skeleta and $X=B_2^{2p^n}=B^{2p^n}/B^1$ as in [Stunted classifying space of the cyclic group of prime order](stunted-classifying-space.md), and let $Q_i$ and $P_t^0$ be the operations of the [mod-$p$ Steenrod algebra](../../stable-homotopy-theory/steenrod-algebra-and-adams-spectral-sequence/steenrod-algebra.md) named in [Strongly type n](strongly-type-n.md); $Q_0$ is the Bockstein $\beta$. Let $y$ be a generator of $H^1(B;\mathbb F_p)$ and put $x=Q_0(y)=\beta y$. Then $x$ generates $H^2(B;\mathbb F_p)$, so that $H^*(B;\mathbb F_p)=\mathbb F_p[x]\otimes\Lambda(y)$ as in [the mod $p$ cohomology ring of $B$](mod-p-cohomology-of-the-classifying-space-at-an-odd-prime.md), and for all integers $i\ge0$, $t\ge1$ and $k\ge0$, with coefficients read modulo $p$,

$$
\begin{aligned}
Q_i(x^k)&=0, & Q_i(yx^k)&=x^{k+p^i},\\
P_t^0(x^k)&=k x^{k+p^t-1}, & P_t^0(yx^k)&=k yx^{k+p^t-1}.
\end{aligned}
$$

The reduced cohomology $\widetilde H^*(X;\mathbb F_p)$ has a basis whose elements pull back, along the quotient map $B^{2p^n}\to X$, to the restrictions to $B^{2p^n}$ of the classes $x^k$ for $1\le k\le p^n$ and $yx^k$ for $1\le k\le p^n-1$, one element for each of these classes. On this basis $Q_i$ and $P_t^0$ act by the formulas above, where a class outside these ranges stands for zero.

## Depends on

- [Stunted classifying space of the cyclic group of prime order](stunted-classifying-space.md)
- [Mod $p$ cohomology ring of a classifying space of $\mathbb Z/(p)$ at an odd prime](mod-p-cohomology-of-the-classifying-space-at-an-odd-prime.md)
- [Strongly type n](strongly-type-n.md), for the notation $Q_i$ and $P_t^0$.
- [The mod-p Steenrod algebra](../../stable-homotopy-theory/steenrod-algebra-and-adams-spectral-sequence/steenrod-algebra.md)
- [Milnor dual Steenrod algebra](../../stable-homotopy-theory/steenrod-algebra-and-adams-spectral-sequence/milnor-dual-steenrod-algebra.md)

## Proof depends on

- [The cohomology long exact sequence of a pair](../../homology-cohomology/cohomology-long-exact-sequence-pair.md)
- [Cartan formula for Steenrod operations](../../stable-homotopy-theory/steenrod-algebra-and-adams-spectral-sequence/cartan-formula-steenrod-operations.md)
- [The cellular chain complex of a CW complex](../../homology-cohomology/cellular-chain-complex.md)

## Sources

- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Annals of Mathematics Studies 128, Princeton University Press, 1992, §6.2, p. 61 (not read; unverified), for $Q_0$ as the Bockstein, the element dual to $\tau_0$; proof of Lemma 6.2.6, p. 64 (not read; unverified), for the basis of $\widetilde H^*(X;\mathbb F_p)$ and the action of $Q_i$ and $P_t^0$. Page numbers refer to the author's posted PDF dated 17 November 2026.
