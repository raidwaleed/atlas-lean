# Linear running time of the signed hill climb for one column and a fixed number of assigned columns

**Setting.** Let $k\ge0$ be fixed. Given are a binary matrix with $n\ge0$ rows and $k$ columns, integers $G_1,\dots,G_k$ and a binary column $y_0$ of length $n$. The [signed cost graph and its moves](hill-climbing-on-the-signed-cost-graph-for-ld-fitting.md) are formed from these data, with $f(Z)$ and $t(Z)$ the numbers of rows with pattern $Z$ and the entry $0$, respectively $1$, in the current column $y$, with the costs $c$, and with the linkage disequilibrium $D_l(y)$ between the assigned column $l$ and $y$.

**The hill climb.** Start with $y=y_0$ and counters $\Delta_1=\dots=\Delta_k=0$. For every pattern and every bit keep a stack of the rows with this pattern and this entry in $y$, at the start in the order of the rows with the first one on top. Go through the ordered pairs of patterns in a fixed order up to the first edge $Z_1\to Z_2$ of the signed cost graph with $f(Z_1)>0$ and $t(Z_2)>0$. If there is one, carry out a move $\mathrm{Move}(Z_1\to Z_2,1)$ with the two rows on top of the stacks of $(Z_1,0)$ and $(Z_2,1)$, put each of them on top of its new stack, add $c(Z_1[l],Z_2[l])$ to $\Delta_l$ for every $l$, and begin a new search. If there is none, stop.

**Count of the steps.** The preparation costs $4^k(2k+1)+2\cdot2^k+2k+n(k+4)$ steps. A search costs $4k+5$ steps for each pair that fails the test and $4k+5$ steps for the pair that passes it or for the end of the list. A move costs $4k+6$ steps, and the output of the column and the counters costs $n+k$ steps.

**Theorem.** There is a constant $C$ that depends only on $k$ such that for every $n$, every matrix, all $G_1,\dots,G_k$ and every $y_0$ the hill climb stops after at most $nk$ moves and at most $C(n+1)$ steps. Its final column $y$ and counters $\Delta_l$ satisfy:

1. for every edge $Z_1\to Z_2$ of the signed cost graph, $f(Z_1)=0$ or $t(Z_2)=0$;
2. if $n\ge1$, then $y$ and $y_0$ have the same proportion of $1$s;
3. if $n\ge1$, then $n\,D_l(y)=n\,D_l(y_0)+\Delta_l$ for every $l$.

## Remarks

The count of the steps models a machine on which each access to a table with direct addressing, each stack operation and each arithmetic operation on a row index or a counter has unit cost. The hill climb uses only the signs of $G_1,\dots,G_k$.

The first property says that no further move along an edge with $x\ge1$ is possible. It does not say that the final column is closest to the targets.

These remarks are not part of the formal statement.

## Proof sketch

For a pattern $Z$ let $r(Z)$ be the number of the $l$ with $G_l>0$ and $Z[l]=1$, or $G_l<0$ and $Z[l]=0$. Along every edge $Z_1\to Z_2$ we have $r(Z_2)<r(Z_1)$, so every move raises $\sum_Zt(Z)\,r(Z)$ by at least $1$. This sum lies between $0$ and $nk$, so there are at most $nk$ moves. Each search tests at most $4^k$ pairs, which does not depend on $n$.

## Sources

- L. Parida and N. Haiminen, *SimBA: simulation algorithm to fit extant-population distributions*, BMC Bioinformatics 16 (2015), 82, Problem $k$-CMP and Lemma 3. <https://doi.org/10.1186/s12859-015-0525-0> (PMCID: PMC4372275)
