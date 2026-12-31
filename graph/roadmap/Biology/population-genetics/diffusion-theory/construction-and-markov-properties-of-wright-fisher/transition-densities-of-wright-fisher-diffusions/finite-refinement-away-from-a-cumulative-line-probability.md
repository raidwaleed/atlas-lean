# Finite refinement away from a cumulative line probability

Fix real $\theta>0$ and $t>0$. Let $q_j^\theta(t)$ be the probability of $j$ lines at time $t$ for the pure-death chain entering from infinity, with jump rate $k(k+\theta-1)/2$ from $k$ to $k-1$ for $k\ge1$ and zero absorbing. For integers $K\ge j\ge0$, write $b_k(j)$ for the magnitude of term $k$ in the entrance series and put

$$
S_K(j)=\sum_{k=j}^K(-1)^{k-j}b_k(j),\qquad b_0(0)=1.
$$

Let $C_j$ be the first integer $i\ge0$ with $b_{j+i+1}(j)<b_{j+i}(j)$, and let $e_j$ be the least even integer at least $C_j$. For integers $m,r\ge0$ set

$$
F_m=\sum_{j=0}^m q_j^\theta(t),\qquad
L_{m,r}=\sum_{j=0}^m S_{j+e_j+2r+1}(j),\qquad
H_{m,r}=\sum_{j=0}^m S_{j+e_j+2r}(j).
$$

For each fixed $m$, the searches for $C_0,\ldots,C_m$ are finite. As $r$ increases, $L_{m,r}$ increases strictly to $F_m$ from below and $H_{m,r}$ decreases strictly to $F_m$ from above. For every real $u\ne F_m$, after finitely many refinements the comparison gives $u<L_{m,r}$ if $u<F_m$ and $u>H_{m,r}$ if $u>F_m$. Neither strict test succeeds at $u=F_m$.

## Depends on

- [Finite and entrance transition probabilities for the mutation line-count process](transition-probabilities-q-theta-n-t-of-the-non.md)
- [Decreasing tails of the line-of-descent series](line-of-descent-series-cutoffs.md)

## Proof depends on

- [Alternating-series bounds for the line-of-descent probabilities](alternating-series-bounds-for-q-n-t.md)
- [Limit of a finite sum](../../../../../Topology/topological-groups/limit-of-a-finite-sum.md)

## Expansion

The parity of the last included index is measured relative to $j$. The starting offsets can differ across the finitely many terms of $F_m$, but the refinement level $r$ is common to all of them.

## Sources

Derived here from the [alternating-series bounds](alternating-series-bounds-for-q-n-t.md) and the [entrance law](transition-probabilities-q-theta-n-t-of-the-non.md). The references on those pages are background only (not read; unverified).
