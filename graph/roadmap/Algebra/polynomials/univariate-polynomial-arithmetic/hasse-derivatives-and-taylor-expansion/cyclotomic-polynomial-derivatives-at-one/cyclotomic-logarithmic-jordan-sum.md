# Jordan totient formula for cyclotomic logarithmic derivatives at one

Let $n\ge 2$ and $k\ge 1$ be integers. Let $\Phi_n$ be the monic polynomial whose roots are exactly the primitive complex $n$th roots of unity, each of multiplicity one. Write $L_k(\Phi_n)$ for the $(k-1)$st ordinary derivative of $\Phi_n'/\Phi_n$, defined at $1$ since $\Phi_n(1)\ne 0$.

For $1\le j\le k$, let $B_j^+=B_j(1)$ be the Bernoulli polynomial evaluated at one, with $B_1^+=1/2$. Write $s(k,j)$ for the coefficient of $X^j$ in $X(X-1)\cdots(X-k+1)$ and $J_j(n)=n^j\prod_{p\mid n}(1-p^{-j})$ for Jordan's totient, the product running over the distinct prime divisors of $n$. Then

$$
L_k(\Phi_n)(1)=\sum_{j=1}^k \frac{B_j^+\,s(k,j)}{j}J_j(n).
$$

The same holds over every field of characteristic zero, with the $n$th cyclotomic polynomial over it; this extension is derived here.

## Proof sketch

The proof uses:

- [Möbius reduction of cyclotomic logarithmic derivatives to geometric sums](cyclotomic-geometric-reduction.md), with $P_d(X)=\sum_{a=0}^{d-1}X^a$. The divisor $d=1$ has $P_1=1$, $L_k(P_1)(1)=0$ for every $k\ge 1$ and $1^j-1=0$ for every $1\le j\le k$.

## Informally uses

- [Cyclotomic polynomial via the primitive complex roots](../../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/cyclotomic-polynomial.md)
- [Bernoulli numbers and polynomials](../../../../../NumberTheory/special-numbers/bernoulli-numbers/README.md), with the value at one (`Polynomial.bernoulli_eval_one` and `bernoulli'_one` in Mathlib)
- [Falling factorial in terms of signed Stirling numbers](../../../../../Combinatorics/stirling-bell-eulerian/stirling-lah-numbers/stirling-numbers-of-the-first-kind/desc-pochhammer-eq-sum-signed-stirling-f.md)
- [Logarithmic derivatives of a geometric sum in terms of its roots](geometric-root-sum.md) for $d\ge 2$.
- [Lehmer's evaluation of the sum over nontrivial roots of unity](lehmer-geometric-evaluation.md) for $d\ge 2$.

## Sources

- A. Herrera-Poyatos and P. Moree, [*Coefficients and higher order derivatives of cyclotomic polynomials: old and new*](https://doi.org/10.1016/j.exmath.2019.07.003), *Expositiones Mathematicae* **39** (2021), no. 3, 309–343. Locations in [arXiv:1805.05207v2](https://arxiv.org/pdf/1805.05207v2): §2.1, p. 4; §2.2, (2.2) and Lemma 2.2, p. 5; §2.8, p. 10; Theorem 3.3 and its proof, p. 13. The authors relate the formula to an identity of D. H. Lehmer in (3.7) on p. 11 and (3.9) on p. 13.
