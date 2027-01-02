# Shifted falling-factorial products have coefficients bounded uniformly in the step

Let $d\ge1$, $\nu\in\mathbb Z_{\ge0}^d$ and a real number $V\ge1$. The polynomial

$$
p_V(x)=\prod_{\ell=1}^{d}\prod_{j=0}^{\nu_\ell-1}\Bigl(x_\ell-\frac jV\Bigr),\qquad x\in\mathbb R^d,
$$

an empty product being $1$, is a finite sum $p_V(x)=\sum_{\beta\le\nu}c_\beta(V)\,x^\beta$ over the multi-indices $\beta\in\mathbb Z_{\ge0}^d$ with $\beta_\ell\le\nu_\ell$ for every $\ell$, and its coefficients satisfy

$$
\sum_{\beta\le\nu}|c_\beta(V)|\le\prod_{\ell=1}^{d}\nu_\ell!\qquad\text{for every }V\ge1 .
$$

The number of monomials and the bound depend only on $\nu$, not on $V$ or $x$.

## Depends on

None.

## Proof depends on

- Coefficients of a product by $t-c$, with the convention $a_{-1}=a_{n+1}=0$ for $q=\sum_{i=0}^na_it^i$: the coefficient of $t^0$ in $q\cdot(t-c)$ is $-c\,a_0$ (Mathlib, `Polynomial.mul_coeff_zero`), and that of $t^i$, $i\ge1$, is $a_{i-1}-c\,a_i$ (Mathlib, `Polynomial.coeff_mul_X_sub_C`). Summing over $i=0,\dots,n+1$ and splitting off the shifted terms (Mathlib, `Finset.sum_range_succ`, `Finset.sum_range_succ'`), the sum of the absolute values of the coefficients is multiplied by at most $1+|c|$ (Mathlib, `abs_add_le`, `abs_neg`, `abs_mul`, `Finset.abs_sum_le_sum_abs`).
- $(n+1)!=(n+1)\,n!$ (Mathlib, `Nat.factorial_succ`), for the induction step $1+n/V\le n+1$.
- A product over $\ell$ of finite sums is the sum over all choices of one term from each (Mathlib, `Finset.prod_univ_sum`).

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
