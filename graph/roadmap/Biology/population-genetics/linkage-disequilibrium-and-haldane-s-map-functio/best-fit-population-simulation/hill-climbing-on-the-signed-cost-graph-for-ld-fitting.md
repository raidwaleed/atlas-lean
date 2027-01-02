# Acyclicity of the signed cost graph and invariants of its moves for fitting linkage disequilibrium

**Setting.** A binary matrix has $n\ge0$ rows, the haplotypes, and $k\ge0$ assigned columns. A further binary column $y$ is to be fitted. For a pattern $Z\in\{0,1\}^k$ let $f(Z)$ and $t(Z)$ be the numbers of rows that have the pattern $Z$ in the assigned columns and the entry $0$, respectively $1$, in $y$. Put

$$
c(0,1)=-1,\qquad c(1,0)=1,\qquad c(0,0)=c(1,1)=0.
$$

**Signed cost graph.** Let $G_1,\dots,G_k$ be integers, the target deviations. The signed cost graph has the $2^k$ patterns as vertices. It has an edge $Z_1\to Z_2$ when for every $l$ the number $c(Z_1[l],Z_2[l])$ is $0$ or equal to the sign of $G_l$, and it is not $0$ for at least one $l$. The sign of $0$ is $0$.

**Moves.** For patterns $Z_1,Z_2$ and an integer $x\ge0$, a move $\mathrm{Move}(Z_1\to Z_2,x)$ changes the column $y$ as follows: it replaces the $0$ by a $1$ in $x$ rows with pattern $Z_1$, and the $1$ by a $0$ in $x$ rows with pattern $Z_2$. The pair of patterns need not be an edge of the signed cost graph.

**Linkage disequilibrium.** For $n\ge1$ and an assigned column $l$ let $D_l$ be the [gametic linkage disequilibrium](../../../quantitative-genetics/dominance-linkage-disequilibrium/ld-d.md) between the entry in the column $l$ and the entry in $y$ of a row drawn uniformly at random. Let $p_l$ and $p$ be the proportions of $1$s in the column $l$ and in $y$, and let $Q_{10}$ be the number of rows with a $1$ in the column $l$ and a $0$ in $y$.

**Theorem.**

1. The signed cost graph has no directed cycle.
2. Every move leaves $f(Z)+t(Z)$ unchanged for every pattern $Z$, and leaves $\sum_Zt(Z)$ unchanged.
3. After any finite sequence of moves, $\sum_Zt(Z)$ is the number of $1$s in the column $y$ before the moves. For $n\ge1$ the proportion of $1$s in $y$, its allele frequency, is the same as before the moves.
4. If $n\ge1$, then for every assigned column $l$

$$
D_l=\frac1n\bigl(n\,p_l\,(1-p)-Q_{10}\bigr),
$$

   and every move $\mathrm{Move}(Z_1\to Z_2,x)$ adds $x\,c(Z_1[l],Z_2[l])$ to $n\,D_l$.

See [Linear running time of the signed hill climb for one column and a fixed number of assigned columns](linear-time-of-the-signed-hill-climb.md).

## Remarks

A move $\mathrm{Move}(Z_1\to Z_2,x)$ exists exactly when $x\le\min(f(Z_1),t(Z_2))$.

The graph and the moves are used to look, one column at a time, for a haplotype matrix with prescribed allele frequencies whose pairwise linkage disequilibria are close to target values. Along an edge of the signed cost graph a move changes each $n\,D_l$ by $0$ or in the direction of the sign of $G_l$.

Let $D_l^{\mathrm{target}}$ be the value prescribed for $D_l$. For $n\ge1$ the source takes as target deviation the target on the count scale, $n\,D_l^{\mathrm{target}}$. This fixed number is not to be confused with the running value $n\,D_l$, which starts at its value for the column $y$ before the moves and changes by $x\,c(Z_1[l],Z_2[l])$ in a move $\mathrm{Move}(Z_1\to Z_2,x)$. Only the sign of the target enters the signed cost graph. Thus, even if $n\,D_l^{\mathrm{target}}$ is not an integer, one may take $G_l=\operatorname{sign}(n\,D_l^{\mathrm{target}})$ for the edge test.

These remarks are not part of the formal statement.

## Proof sketch

Along every edge the sum $\sum_l\operatorname{sign}(G_l)\,Z[l]$ drops by the number of the $l$ with $c(Z_1[l],Z_2[l])\ne0$, so a directed cycle is impossible. A move does not change the assigned columns, and it creates as many $1$s in $y$ as it removes.

## Sources

- L. Parida and N. Haiminen, *SimBA: simulation algorithm to fit extant-population distributions*, BMC Bioinformatics 16 (2015), 82, Problem $k$-CMP, Eqs. (5)–(9), Lemmas 1 and 2 and Corollary 1. <https://doi.org/10.1186/s12859-015-0525-0> (PMCID: PMC4372275)
