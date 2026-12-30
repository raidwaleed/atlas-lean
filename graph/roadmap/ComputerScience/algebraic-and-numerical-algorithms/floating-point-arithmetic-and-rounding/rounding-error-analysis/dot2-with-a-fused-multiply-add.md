# The Dot2 algorithm with a fused multiply-add

Let $x_1,\dots,x_n$ and $y_1,\dots,y_n$, $n\ge1$, be numbers of a binary floating-point format with rounding $\mathrm{fl}$ to nearest, ties to even, either with unbounded exponents or with gradual underflow and without an upper bound of the exponents. *Dot2 with a fused multiply-add* computes

$$
h_i=\mathrm{fl}(x_iy_i),\qquad r_i=\mathrm{fl}(x_iy_i-h_i)\qquad(1\le i\le n),
$$

where $r_i$ is rounded once, then $p_1=h_1$, $s_1=r_1$ and, for $i=2,\dots,n$,

$$
(p_i,q_i)=\mathrm{TwoSum}(p_{i-1},h_i),\qquad s_i=\mathrm{fl}\bigl(s_{i-1}+\mathrm{fl}(q_i+r_i)\bigr),
$$

and returns $r=\mathrm{fl}(p_n+s_n)$. Here TwoSum returns $p_i=\mathrm{fl}(p_{i-1}+h_i)$ and the exact error $q_i=(p_{i-1}+h_i)-p_i$. For $n=1$ there is no TwoSum, and the result is $\mathrm{fl}(h_1+r_1)$.

The algorithm carries the rounded sum of the rounded products in $p_i$, and in $s_i$ a rounded compensation: an approximation of the sum of the errors $q_j$ and residuals $r_j$ returned so far, $j\le i$. A part of a product that the residual misses because of underflow is not in it. In a format with a largest number it gives the same results as long as no operation overflows.

## Depends on

- [Round to nearest, ties to even](../floating-point-rounding/fl.md)
- [Round to nearest, ties to even, with gradual underflow](../floating-point-rounding/fl-in.md)
- [Error-free transformation of a sum (TwoSum, FastTwoSum)](../floating-point-rounding/error-free-transformation-of-a-sum.md)

## Proof depends on

None.

## Expansion

Compare the order of the operations with Algorithm 5.3 of the article cited below, and add the version with a product transformation that uses additions and multiplications only.

## Sources

- T. Ogita, S. M. Rump and S. Oishi, *Accurate Sum and Dot Product*, *SIAM Journal on Scientific Computing* **26** (2005), no. 6, 1955–1988, <https://doi.org/10.1137/030601818>, Section 5, Algorithm 5.3 (not read; unverified): background, for the compensated dot product.
- The version with a fused multiply-add is stated here.
