# Gradual underflow does not change the rounding of multiples of the least spacing

Let $p\ge1$ and $q$ be integers, let $\mathrm{fl}_p$ be [rounding to nearest, ties to even](fl.md), with unbounded exponents, and let $\mathrm{fl}_{p,q}$ be the same [with gradual underflow](fl-in.md) and least exponent $q$. If $z$ is an integer multiple of $2^q$, then $\mathrm{fl}_{p,q}(z)=\mathrm{fl}_p(z)$, and this number is an integer multiple of $2^q$.

In particular, let $a$ and $b$ be numbers of the form $m2^j$ with integers $m$ and $j$, $|m|<2^p$ and $j\ge q$, including $0$ (the numbers of the format with gradual underflow and least exponent $q$, subnormal ones included). Then $|\mathrm{fl}_{p,q}(a+b)-(a+b)|\le2^{-p}|a+b|$, also when $a$, $b$ or the sum is subnormal: an addition has no underflow error.

## Depends on

- [Round to nearest, ties to even](fl.md)
- [Round to nearest, ties to even, with gradual underflow](fl-in.md)
- [Floating-point numbers of a bounded format](is-float-in.md)

## Proof depends on

- [Floating-point numbers round to themselves](fl-eq-self.md)
- [The relative error bound](abs-fl-sub-le.md)

## Expansion

Look for the statement in a textbook on floating-point arithmetic and cite it with an exact locator.

## Sources

- T. Ogita, S. M. Rump and S. Oishi, *Accurate Sum and Dot Product*, *SIAM Journal on Scientific Computing* **26** (2005), no. 6, 1955–1988, <https://doi.org/10.1137/030601818>, Section 2 (not read; unverified): background, for the error of an addition when underflow is allowed.
- The statement in this form and its proof are derived here.
