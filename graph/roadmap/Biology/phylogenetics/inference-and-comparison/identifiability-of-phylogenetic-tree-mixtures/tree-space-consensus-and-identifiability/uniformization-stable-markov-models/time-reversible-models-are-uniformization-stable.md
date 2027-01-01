# Uniformization stability of time-reversible models

**Setting.** Let $\mathcal L_n$ be the real $n\times n$ matrices with zero row sums and $\mathcal L_n^+$ the rate matrices, that is, the matrices in $\mathcal L_n$ with nonnegative off-diagonal entries. A set $\mathcal M\subseteq\mathcal L_n^+$ is [uniformization stable](is-uniformization-stable.md) if $e^{Qt}-I_n\in\mathcal M$ for all $Q\in\mathcal M$ and $t\ge0$. It is [linear](is-linear-markov-model.md) if $\mathcal M=\mathcal L\cap\mathcal L_n^+$ for a linear subspace $\mathcal L\subseteq\mathcal L_n$.

A strictly positive distribution is a vector $\pi=(\pi_1,\dots,\pi_n)$ with $\pi_i>0$ for all $i$ and $\sum_i\pi_i=1$; let $D(\pi)=\mathrm{diag}(\pi)$. A rate matrix $Q=(q_{ij})$ is time-reversible with respect to $\pi$ if it satisfies detailed balance $\pi_iq_{ij}=\pi_jq_{ji}$ for all $i,j$, i.e. $D(\pi)Q=Q^TD(\pi)$.

- $\mathrm{GTR}_\pi^+$ is the set of the rate matrices that are time-reversible with respect to $\pi$, and the general time-reversible model is $\mathrm{GTR}^+=\bigcup_\pi\mathrm{GTR}_\pi^+$, the union over the strictly positive distributions $\pi$.
- The Tamura–Nei 1993 model, on the four states $A,C,G,T$, is the set of the rate matrices for which there are a strictly positive distribution $\pi$ and numbers $\kappa_1,\kappa_2,\mu\ge0$ such that $q_{ij}=\kappa_1\pi_j$ if $\{i,j\}=\{A,G\}$, $q_{ij}=\kappa_2\pi_j$ if $\{i,j\}=\{C,T\}$, and $q_{ij}=\mu\pi_j$ for all other pairs $i\ne j$.
- For a permutation group $G\le S_n$, $\mathrm{TR}^+_{(\pi,G)}$ is the set of the rate matrices with $q_{ij}=s_{ij}\pi_j$ for $i\ne j$, where $S=(s_{ij})$ is a real symmetric matrix with $s_{\sigma(i)\sigma(j)}=s_{ij}$ for all $i,j$ and all $\sigma\in G$. The $G$-equivariant time-reversible model is $\mathrm{TR}_G^+=\bigcup_\pi\mathrm{TR}^+_{(\pi,G)}$, the union over the strictly positive distributions $\pi$.

**Theorem.**

1. For each strictly positive distribution $\pi$, $\mathrm{GTR}_\pi^+$ is uniformization stable.
2. The general time-reversible model $\mathrm{GTR}^+$ is uniformization stable, and for $n>2$ it is not a linear model.
3. The Tamura–Nei 1993 model is uniformization stable.
4. For a permutation group $G\le S_n$, the $G$-equivariant time-reversible model $\mathrm{TR}_G^+$ is uniformization stable if and only if $\mathrm{TR}^+_{(\pi,G)}$ is uniformization stable for each strictly positive distribution $\pi$.

## Proof sketch

The zero row sum matrices $Q$ with $D(\pi)Q=Q^TD(\pi)$ form a Jordan algebra $\mathrm{GTR}_\pi$; see [Jordan algebra of time-reversible zero row sum matrices](jordan-algebra-of-time-reversible-matrices.md). With $L_{ij}=E_{ij}-E_{ii}$, where $E_{ij}$ is the matrix unit, $\mathrm{GTR}_\pi$ is spanned by its own rate matrices $\hat L_{ij}=\pi_jL_{ij}+\pi_iL_{ji}$ for $i\ne j$, so it is the span of the linear model $\mathrm{GTR}_\pi^+$, and [the equivalence theorem](uniformization-stability-is-equivalent-to-a-jordan-algebra.md) gives item 1. The first part of item 2 follows because $\mathrm{GTR}^+$ is the union of the uniformization stable models $\mathrm{GTR}_\pi^+$. For $n>2$ an explicit sum of two matrices in $\mathrm{GTR}^+$ that is not in $\mathrm{GTR}^+$ shows non-linearity. For each fixed $\pi$ the Tamura–Nei matrices form a linear model whose span is a Jordan algebra, giving item 3.

## Remarks

For $n\ge3$ the ordinary product of two matrices of $\mathrm{GTR}_\pi$ need not lie in $\mathrm{GTR}_\pi$, and $\mathrm{GTR}_\pi^+$ is not a Lie–Markov model, that is, $\mathrm{GTR}_\pi$ is not closed under the commutator $AB-BA$: such a commutator $C$ satisfies $D(\pi)C=-C^TD(\pi)$, so it lies in $\mathrm{GTR}_\pi$ only if it is $0$. This is not part of the formal statement.

The source's claims beyond the statement above.

For $n=2$ every rate matrix with $q_{12}>0$ and $q_{21}>0$ is time-reversible, with $\pi$ proportional to $(q_{21},q_{12})$.

The symmetry is imposed on the exchangeabilities, not on the stationary distribution. With $S$ chosen to have zero diagonal, $Q(S,\pi)$ the zero-row-sum matrix with off-diagonal entries $s_{ij}\pi_j$, and $e_iK_\sigma=e_{\sigma(i)}$, the condition is $K_\sigma^{-1}Q(S,\pi)K_\sigma=Q(S,\pi K_\sigma)$ for every $\sigma\in G$. Indeed the off-diagonal entries give exactly the invariance of $S$ since each $\pi_j$ is positive. The action preserves the union over $\pi$, not necessarily an individual slice. This is the distinction from the equivariant models of Draisma and Kuttler noted in Section 3.1 of the source.

For the group $G=D_4$ of the permutations of $A,C,G,T$ that preserve the partition $\{\{A,G\},\{C,T\}\}$, the model $\mathrm{TR}_G^+$ is the HKY model, which is not uniformization stable, since the span of the model $\mathrm{HKY}_\pi=\mathrm{TR}^+_{(\pi,G)}$ is not a Jordan algebra when $\pi_A+\pi_G\ne\pi_C+\pi_T$.

## Sources

- L. Cooper, J. Sumner, "Uniformization stable Markov models and their Jordan algebraic structure", arXiv:2105.03558 (2021), <https://doi.org/10.48550/arXiv.2105.03558>. Section 3 (Lemmas 3.1, 3.2, 3.7; Theorems 3.3, 3.5; Corollary 3.4; Definition 3.6).
