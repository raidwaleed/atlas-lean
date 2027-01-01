# Lehmer's evaluation of the sum over nontrivial roots of unity

Let $d\ge 2$ and $k\ge 1$ be integers and $\zeta$ a primitive complex $d$th root of unity. Write $B_j^+=B_j(1)$ for the Bernoulli polynomial evaluated at one, so $B_1^+=1/2$. Let $s(k,j)$ be the coefficient of $X^j$ in $X(X-1)\cdots(X-k+1)$, with its sign. Then

$$
-(k-1)!\sum_{a=1}^{d-1}(\zeta^a-1)^{-k}
=\sum_{j=1}^{k}\frac{B_j^+}{j}s(k,j)(d^j-1).
$$

The same holds for $d=1$, where both sides are $0$, and for a primitive $d$th root of unity in any field of characteristic zero; this extension is derived here.

## Proof sketch

The proof uses:

- The formal identity $\exp(\log(1+T))=1+T$ (`PowerSeries.subst_exp_log` in Mathlib).

## Informally uses

- [Cyclotomic polynomial via the primitive complex roots](../../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/cyclotomic-polynomial.md)
- [Bernoulli numbers and polynomials](../../../../../NumberTheory/special-numbers/bernoulli-numbers/README.md), with the value at one (`Polynomial.bernoulli_eval_one` and `bernoulli'_one` in Mathlib)
- [Falling factorial in terms of signed Stirling numbers](../../../../../Combinatorics/stirling-bell-eulerian/stirling-lah-numbers/stirling-numbers-of-the-first-kind/desc-pochhammer-eq-sum-signed-stirling-f.md)
- [Formal logarithm of a series](../../../../../RingTheory/formal-power-series/formal-logarithm-of-a-series.md) (`PowerSeries.logOf`), here $H(T)=\log(P_d(1+T)/d)$ with $P_d(X)=\sum_{a=0}^{d-1}X^a$.
- [Chain rule for formal substitution](../../../../../RingTheory/formal-power-series/formal-differential-equations-and-cole-hopf-series/pderiv-subst.md) at the zero-constant series $P_d(1+T)/d-1$: the derivative needed is $H'(T)=P_d'(1+T)/P_d(1+T)$ (`PowerSeries.derivative_subst` and `PowerSeries.derivative_log_mul_one_add_X`).
- [Taylor coefficients and iterated derivatives](../../../../../RingTheory/formal-power-series/taylor-formula.md): the identification with the ordinary logarithmic derivative is $k!\,[T^k]H=L_k(P_d)(1)$, where $[T^k]$ extracts degree $k$ (`PowerSeries.constantCoeff_iterate_derivative`, `PowerSeries.derivative_coe` and `PowerSeries.derivative_inv'`).

## Sources

- A. Herrera-Poyatos and P. Moree, [*Coefficients and higher order derivatives of cyclotomic polynomials: old and new*](https://doi.org/10.1016/j.exmath.2019.07.003), *Expositiones Mathematicae* **39** (2021), no. 3, 309–343. Locations in [arXiv:1805.05207v2](https://arxiv.org/pdf/1805.05207v2): §2.5, (2.9)–(2.10), p. 7; §3.2, Theorem 3.2 and its proof, p. 12. The authors credit D. H. Lehmer with the result and follow a proof by I. Gessel.
