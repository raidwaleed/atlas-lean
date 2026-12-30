# Forward error of Dot2

Let $x$ and $y$ be vectors of $n$ binary floating-point numbers. Write $d$ for their exact dot
product and $A$ for the sum of the absolute values of the exact products:

$$
d=\sum_{i=1}^n x_i y_i,\qquad A=\sum_{i=1}^n |x_i y_i|.
$$

Let $r$ be the output of Dot2, which uses TwoProduct and TwoSum. Assume rounding to nearest
at precision $p$ and no overflow. Put $\varepsilon=2^{-p}$ and assume $n\ge 1$ and
$n\varepsilon<1$. With $\gamma_n=n\varepsilon/(1-n\varepsilon)$, the target is

$$
|r-d|\le \varepsilon |d|+\gamma_n^2 A+\Delta,
$$

where $\Delta=0$ if no operation underflows. The bound allowing underflow uses
$\Delta=5n\eta$, with $\eta$ the underflow unit.

Start with $(p,s)=\mathrm{TwoProduct}(x_1,y_1)$. For each $i=2,\ldots,n$, compute
$(h,e)=\mathrm{TwoProduct}(x_i,y_i)$, then $(p,q)=\mathrm{TwoSum}(p,h)$, and set
$s=\mathrm{fl}(s+\mathrm{fl}(q+e))$. Return $r=\mathrm{fl}(p+s)$, also when $n=1$.
TwoProduct here uses Dekker's algorithm with Veltkamp splitting.

Use round-to-nearest with gradual underflow at each rounded operation. Here $\eta$ is the least positive subnormal number.

## Expansion

The proof must bound any loss in the product residual when underflow is allowed.

For the version that forms the residual of each product with a fused multiply-add, the recurrence, the convention for underflow and the bound have pages, listed under Proof depends on. There $\eta=2^q$ is the smallest positive number of a format with least exponent $q$, the bound with $\Delta=0$ holds whenever no product loses a part by underflow, and the bound with $\Delta=5n\eta$ is proved for $n\varepsilon\le2/3$.

What is left concerns the source. Check the stated TwoProduct convention and the normalization of $\eta$ against the cited source. For a transformation that uses additions and multiplications only, bound the part of a product that the two returned numbers fail to capture when underflow is possible. Check for which $n\varepsilon$ the source states the bound with $\Delta=5n\eta$, and state the page for that version and range.

## Depends on

- [Binary floating-point numbers](../floating-point-rounding/is-float.md)
- [Floating-point numbers of a bounded format](../floating-point-rounding/is-float-in.md)
- [Rounding to nearest](../floating-point-rounding/fl.md)
- [Rounding with gradual underflow](../floating-point-rounding/fl-in.md)
- [Unit roundoff](rounded-summation-error-bound/unit-roundoff.md)
- [The rounding error constant $\gamma_n$](gamma.md)

## Proof depends on

- [Floating-point summation error bound in any order](floating-point-summation-error-bound-in-any-order.md)
- [Error-free transformation of a sum (TwoSum)](../floating-point-rounding/error-free-transformation-of-a-sum.md)
- [Product residual via fused multiply-add under an exponent condition](../floating-point-rounding/error-free-transformation-of-a-product-via-fused-multiply-ad.md)
- [Forward error of recursive summation with gradual underflow](recursive-summation-with-gradual-underflow.md)
- [The Dot2 algorithm with a fused multiply-add](dot2-with-a-fused-multiply-add.md)
- [Error bound for Dot2 with a fused multiply-add](error-bound-for-dot2-with-a-fused-multiply-add.md)

## Related topics

- [Dekker's error-free product without a fused multiply-add](../floating-point-rounding/dekker-two-product.md)

## Sources

- T. Ogita, S. M. Rump and S. Oishi, [*Accurate Sum and Dot Product*](https://ogilab.w.waseda.jp/ogita/math/doc/2005_OgRuOi.pdf),
  SIAM J. Sci. Comput. 26(6):1955–1988, 2005, DOI 10.1137/030601818, Sec. 1.2 and Sec. 2;
  Algorithm 5.3 and Proposition 5.5 (Dot2) (not read; unverified).
  Algorithm 5.3 (Dot2), p. 18, and Proposition 5.5, eq. (5.6), p. 20, with Algorithm 3.3 (TwoProduct) and Theorem 3.4, eqs. (3.3)–(3.4), pp. 7–8.
