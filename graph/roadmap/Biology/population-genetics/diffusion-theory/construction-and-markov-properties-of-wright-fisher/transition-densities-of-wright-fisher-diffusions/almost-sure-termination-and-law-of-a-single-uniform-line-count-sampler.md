# Almost sure termination and law of a single-uniform line-count sampler

Fix real $\theta>0$ and $t>0$. Let $q_m^\theta(t)$ be the probability of $m$ lines at time $t$ in the pure-death chain entering from infinity. It jumps from $k$ to $k-1$ at rate $k(k+\theta-1)/2$ for $k\ge1$ and stays at zero once there.

For each integer $j\ge0$, let $b_k(j)$ be the magnitude of term $k$ in the entrance series for $q_j^\theta(t)$. Include $b_0(0)=1$ and write $S_K(j)=\sum_{k=j}^K(-1)^{k-j}b_k(j)$ for $K\ge j$. Search from $i=0$ for the first offset $C_j$ with $b_{j+i+1}(j)<b_{j+i}(j)$. Round $C_j$ up to the least even integer $e_j\ge C_j$.

Draw $U$ uniformly on $(0,1)$ once. Start at $m=r=0$. At each step use exact real arithmetic and comparisons, finding offsets only as needed for $0\le j\le m$. Compute

$$
L_{m,r}=\sum_{j=0}^m S_{j+e_j+2r+1}(j),\qquad
H_{m,r}=\sum_{j=0}^m S_{j+e_j+2r}(j).
$$

- If $U<L_{m,r}$, return $m$.
- If $U>H_{m,r}$, increase $m$ by one and reset $r$ to zero.
- Otherwise, including equality with either bound, keep $m$ and increase $r$ by one.

Repeat with the same $U$ until a value is returned. The procedure terminates almost surely after evaluating only finitely many series terms, including those used in the cutoff searches. For every integer $m\ge0$ the output law is exactly

$$
\mathbb P(\text{the procedure returns }m)=q_m^\theta(t).
$$

## Depends on

- [Finite and entrance transition probabilities for the mutation line-count process](transition-probabilities-q-theta-n-t-of-the-non.md)
- [Decreasing tails of the line-of-descent series](line-of-descent-series-cutoffs.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md) restricted to $(0,1)$ for the uniform draw.

## Proof depends on

- [Finite refinement away from a cumulative line probability](finite-refinement-away-from-a-cumulative-line-probability.md)
- [Countable subadditivity of a measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Lebesgue measure of an open interval](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/open-interval.md)

## Expansion

The two stopping questions are whether refinement resolves the current comparison and whether a finite index is accepted. At a fixed $m$, equality with a finite bound calls for another refinement. Equality with the cumulative probability itself is the exceptional case.

## Sources

Derived here from the [alternating-series bounds](alternating-series-bounds-for-q-n-t.md) and the [entrance law](transition-probabilities-q-theta-n-t-of-the-non.md). The references on those pages are background only (not read; unverified).
