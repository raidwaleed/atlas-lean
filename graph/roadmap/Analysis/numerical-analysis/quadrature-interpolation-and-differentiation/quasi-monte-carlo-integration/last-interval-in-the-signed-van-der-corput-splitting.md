# Last interval in the signed van der Corput splitting

Let $b\ge2$, $n\ge1$ and $a\ge0$ be integers satisfying $b^a\le n<b^{a+1}$. For $z\in[0,1]$ let $w$ be the nearest multiple of $b^{-a}$ to $z$, taking the larger one at a tie. Put $J=[\min(w,z),\max(w,z))$ and $\delta=|z-w|$. Write $A_n(J)$ for the number of $i$ with $0\le i<n$ and $\phi_b(i)\in J$. Then

$$\bigl|A_n(J)-n\delta\bigr|\le \left\lceil b^{a+1}\delta\right\rceil\le\left\lceil b/2\right\rceil.$$

The endpoint $z$ need not lie on any finite base-$b$ grid.

## Depends on

- [Radical inverse and the van der Corput sequence](radical-inverse-and-van-der-corput-sequence.md)
- [Natural-valued floor and ceiling](../../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/natural-valued-floor-and-ceiling/statement.md)
- [Nearest truncations in base b have digits of size at most b/2](nearest-truncations-give-signed-digits.md): the endpoint $w$ is the truncation at index $a+1$.

## Proof depends on

- [Nearest truncations in base b have digits of size at most b/2](nearest-truncations-give-signed-digits.md): $\delta\le b^{-a}/2$.
- [Halton sequence](halton-sequence.md): in dimension one the point with index $i$ is $\phi_b(i-1)$.
- [Counting Halton points in boxes aligned with the bases](halton-points-in-boxes-with-rational-corners.md): use the count bound for $n<b^{a+1}$ on the enclosing interval, not an exact grid assumption on $J$.

## Expansion

Extend from $w$ toward $z$ by the least whole number of finer cells that covers $J$. Check the direction with $z<w$ as well as $w<z$, and take the empty cover when $w=z$.

## Sources

Derived here from the nearest truncation and aligned interval estimates.
