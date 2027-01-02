# Centralizer of an element of the base factor in a restricted wreath product

Let $B$ and $A$ be groups and let $G = B \wr A$ be their [restricted wreath product](../../soluble-finite-groups/solubility-nilpotency-and-subnormality/restricted-wreath.md), with base group $N$, the finitely supported functions $A \to B$, and with $A$ acting on $N$ by shifting. Identify each element $b$ of the *base factor* $B$ with the function that has the value $b$ at the identity of $A$ and the value $1$ elsewhere.

**Lemma (Kharlampovich and Miasnikov).** If $B$ is [abelian](../../group-basics/abelian-group.md), then for every $b \in B$ with $b \ne 1$ the [centralizer](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md) of $b$ in $G$ is $N$:

$$
C_G(b) = \{\, g \in G : gb = bg \,\} = N.
$$

## Proof sketch

Let $g = (f, a)$ with $f \in N$ and $a \in A$. The shift by $a$ carries $b$ to the function with the value $b$ at $a$ and the value $1$ elsewhere. Since $B$ is abelian, conjugation by $f$ changes no function in $N$, so $gbg^{-1}$ is this function. As $b \ne 1$, it equals $b$ exactly when $a = 1$, that is, when $g \in N$. This argument is derived here.

## Sources

- O. Kharlampovich and A. Miasnikov, "The Diophantine problem in iterated wreath products of free abelian groups is undecidable", *International Journal of Algebra and Computation*, Online Ready (published online 14 May 2026), pp. 1–14, doi:10.1142/S0218196726400096 (not read; unverified); read in arXiv:2502.09442v1, <https://arxiv.org/abs/2502.09442v1>: §2.1, property 3) of wreath products and its proof, p. 3.
