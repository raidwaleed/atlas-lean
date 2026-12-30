# The residual of a product by a fused multiply-add with gradual underflow

Let $p\ge1$ and $q$ be integers, $\varepsilon=2^{-p}$ and $\eta=2^q$, and let $\mathrm{fl}=\mathrm{fl}_{p,q}$ be [rounding to nearest, ties to even, with gradual underflow](fl-in.md) and least exponent $q$, so that $\eta$ is the smallest positive number of the format. Let $a$ and $b$ be numbers of the form $m2^j$ with integers $m$ and $j$, $|m|<2^p$ and $j\ge q$, including $0$ (the numbers of the format with gradual underflow and least exponent $q$, subnormal ones included). Put

$$
h=\mathrm{fl}(ab),\qquad r=\mathrm{fl}(ab-h),
$$

where $r$ is one fused operation with a single rounding. Then

$$
|ab-(h+r)|\le\frac\eta2,\qquad |r|\le\varepsilon|ab|,\qquad |h|\le(1+\varepsilon)|ab|+\frac\eta2 .
$$

If $ab=0$, or if $\lfloor\log_2|a|\rfloor+\lfloor\log_2|b|\rfloor-2p+2\ge q$, then $ab=h+r$ exactly and $|h|\le(1+\varepsilon)|ab|$. With unbounded exponents this holds for all $a$ and $b$.

## Depends on

- [Round to nearest, ties to even, with gradual underflow](fl-in.md)
- [Floating-point numbers of a bounded format](is-float-in.md)

## Proof depends on

- [Gradual underflow does not change the rounding of multiples of the least spacing](rounding-integer-multiples-of-the-least-spacing.md)
- [Rounding to the nearest integer is within one half](abs-rne-sub-le-half.md)
- [Floating-point numbers round to themselves](fl-eq-self.md)

## Related results

- [Error-free transformation of a product via fused multiply-add](error-free-transformation-of-a-product-via-fused-multiply-ad.md), the exact case in a format that is also bounded above

## Expansion

Compare the exact case with the treatment of products in the article cited below.

## Sources

- T. Ogita, S. M. Rump and S. Oishi, *Accurate Sum and Dot Product*, *SIAM Journal on Scientific Computing* **26** (2005), no. 6, 1955–1988, <https://doi.org/10.1137/030601818>, Section 3 (not read; unverified): background, for the transformation of a product into a sum when underflow is allowed.
- The statement in this form and its proof are derived here.
