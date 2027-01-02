# A moment bound from gaps at sign changes

Let $0\le x_1<\cdots<x_m\le1$, with $m\ge1$, and let $w_1,\ldots,w_m$ be nonzero real numbers with $r$ sign changes. Fix $0<\delta\le1$ such that $x_{i+1}-x_i\ge\delta$ whenever $w_iw_{i+1}<0$. For integers $j\ge0$ put $M_j=\sum_{i=1}^m w_i x_i^j$, with $x_i^0=1$. Then

$$\max_{0\le j\le r}|M_j|\ \ge\ (\delta/4)^r\sum_{i=1}^m |w_i|.$$

## Depends on

- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Number of sign changes in a list of reals](../../../../Algebra/zeros-of-polynomials/sturm-s-theorem/sign-changes.md)
- [A function on a nonempty finite set attains its maximum](../../../../SetTheory/finite-sets/bounds-and-extrema-of-finite-sets/exists-max-image.md)

## Proof depends on

- [Termwise comparison of finite sums](../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md): compare each new absolute weight to the old one times $\delta/2$.
- [Multiplying a finite sum by a constant](../../../../Algebra/big-operators/finite-sums-and-products-in-rings/mul-sum.md): factor the midpoint out of the weighted sum.
- [Last term of a sum over a range](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-range-succ.md): adding one term at a time gives the moment recurrence below.
- [Triangle inequality for pseudometric distance](../../../../Topology/metric-spaces/triangle-inequality-for-pseudometric-distance.md): on the real line, $|M_{j+1}-cM_j|\le |M_{j+1}|+c|M_j|$ for $c\ge0$.

## Expansion

Induct on $r$. When $r=0$ all signs agree, so $|M_0|=\sum_i|w_i|$. Otherwise choose an adjacent pair of opposite signs and let $c$ be the midpoint of its gap. Put $w'_i=(x_i-c)w_i$. All signs on the left reverse and all on the right stay fixed. Thus precisely the chosen change disappears; each remaining change still has gap at least $\delta$. No node lies inside the gap, so $\sum_i|w'_i|\ge(\delta/2)\sum_i|w_i|$.

For $0\le j<r$ the new moments satisfy

$$M'_j=M_{j+1}-cM_j,\qquad |M'_j|\le 2\max_{0\le h\le r}|M_h|,$$

since $0\le c\le1$. Apply the induction hypothesis to the new moments through order $r-1$ and divide by two.

## Sources

- The argument is derived here.
