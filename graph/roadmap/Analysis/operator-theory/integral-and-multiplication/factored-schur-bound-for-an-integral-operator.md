# Factored Schur bound for an integral operator

Let $(X,\mu)$ and $(Y,\nu)$ be $\sigma$-finite measure spaces, and let $1\le p\le\infty$ with $1/p+1/q=1$ (using $1/\infty=0$). Suppose the jointly measurable complex kernel $K$ has a majorant $|K(x,y)|\le A(x,y)B(x,y)$ for every $x,y$, with nonnegative jointly measurable factors $A,B:X\times Y\to[0,\infty)$. Assume there are finite constants $C_A,C_B\ge0$ such that

$$\|A(x,\cdot)\|_{L^q(\nu)}\le C_A\quad\text{for }\mu\text{-almost every }x,\qquad \|B(\cdot,y)\|_{L^p(\mu)}\le C_B\quad\text{for }\nu\text{-almost every }y.$$

For $f\in L^p(Y,\nu)$ the formula $(Tf)(x)=\int_Y K(x,y)f(y)\,d\nu(y)$ converges absolutely for almost every $x$ and defines a bounded complex-linear operator $L^p(Y,\nu)\to L^p(X,\mu)$ with $\|T\|\le C_AC_B$.

## Proof sketch

The proof uses:

- [Hölder's inequality for functions with values in $[0, \infty]$](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): for $1<p<\infty$ apply Hölder in the input variable to $A(x,\cdot)$ and $B(x,\cdot)|f|$. The row bound controls the first factor uniformly in $x$ outside a null set.
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): after taking the $p$th power, interchange the nonnegative integrals of $B(x,y)^p|f(y)|^p$. Now the column bound applies for almost every $y$. Finiteness gives absolute integrability of the defining rows for almost every output point.
- [Norm of an integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): bound the modulus of the complex integral by its absolute integral.
- [Hölder's inequality with an essentially bounded factor](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/e-lp-norm-le-e-lp-norm-mul-e-lp-norm-top.md): at the endpoints one factor is controlled by its essential supremum. The endpoint arguments here are independent of the source's proof for $1<p<\infty$.

## Remarks

[Schur test](../../../MeasureTheory/integration/lintegral-lintegral-mul-sq-le-of-kernel.md): the case $p=q=2$ with $A=B=\sqrt{K}$ for a nonnegative kernel and equal row and column bounds.

The statement uses:

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): at an infinite exponent the section norm is an essential supremum; inputs and outputs are almost-everywhere classes.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=46), 2nd ed., AMS Graduate Studies in Mathematics 157, §0.6, Lemma 0.36, (0.74)–(0.75), p. 34, with the σ-finite setting on p. 30. The proof on p. 34 treats the strictly intermediate exponents; both endpoints belong to the stated criterion, and their proof is posed as an exercise there.
