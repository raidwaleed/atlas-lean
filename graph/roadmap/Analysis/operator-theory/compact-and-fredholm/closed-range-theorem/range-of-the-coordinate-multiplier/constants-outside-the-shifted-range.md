# Constants outside the shifted range

Let $M$ act on complex $L^2([0,1],dx)$ by $(Mf)(x)=xf(x)$, and let $I$ be the identity. If $\lambda\in[0,1]$, no nonzero constant function belongs to the range of $M-\lambda I$. Indeed, solving $(M-\lambda I)f=c$ for a constant $c\ne0$ would require the representative $c/(x-\lambda)$ away from $x=\lambda$, which is not square integrable on $[0,1]$. This includes both endpoints.

## Proof sketch

Compare $t^{-2}$ from below on $(0,1]$ with $t^r$ for $-1<r<0$; the [integrals](../../../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md) $1/(1+r)$ are unbounded as $r\downarrow-1$.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 9](https://www.math.ucdavis.edu/~hunter/book/ch9.pdf#page=5), World Scientific, §9.2, Example 9.5, p. 219, nonzero constant data for the shifted multiplication equation.
