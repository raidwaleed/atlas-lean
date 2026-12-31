# Additive FFT in the novel polynomial basis

Let $U\subseteq\mathbb{F}_{2^{k}}$ be an $\mathbb{F}_2$-linear subspace of dimension $\ell$ with basis $\beta_0,\dots,\beta_{\ell-1}$, let $W_i(X)=\prod_{u\in\mathrm{span}(\beta_0,\dots,\beta_{i-1})}(X-u)$ be the subspace vanishing polynomials, and define the novel basis $X_j(X)=\prod_{i:\,j_i=1}W_i(X)/W_i(\beta_i)$ for $0\le j<2^{\ell}$ with binary digits $j_i$. Then any polynomial $\sum_{j<2^{\ell}}a_jX_j(X)$ can be evaluated on all of $U$, and on any affine shift $c+U$ with $c\in\mathbb{F}_{2^k}$, with $O(2^{\ell}\ell)$ field operations.

This means that there is a constant $M$, the same for all $k$, $U$, bases and shifts $c$, such that some [straight-line program](../../../../TheoryOfComputation/algebraic-complexity/arithmetic-circuits/straight-line-program.md) with at most $M\cdot2^{\ell}\ell$ additions, subtractions and multiplications in $\mathbb{F}_{2^k}$ takes the coefficients $a_0,\dots,a_{2^\ell-1}$ as inputs and outputs the $2^\ell$ values at the points $c+u$, $u\in U$. Constants of the field are free, so the program may depend on the basis and on $c$, but not on the coefficients.

## Remarks

The subspace vanishing polynomials $W_i$ are $\mathbb{F}_2$-linearized, by induction from $W_0 = X$ and $W_{i+1} = W_i^2 + W_i(\beta_i)\,W_i$. This is not part of the formal statement.

## Proof sketch

Let $\ell\ge1$, $h=2^{\ell-1}$, $V=\mathrm{span}(\beta_0,\dots,\beta_{\ell-2})$ and $\widehat W=W_{\ell-1}/W_{\ell-1}(\beta_{\ell-1})$. The map $\widehat W$ is additive, vanishes on $V$ and takes the value $1$ at $\beta_{\ell-1}$. As $X_{j+h}=\widehat W\,X_j$ for $j<h$, the polynomial agrees on $c+V$ with $\sum_{j<h}(a_j+\widehat W(c)\,a_{j+h})X_j$, and on $c+\beta_{\ell-1}+V$ with $\sum_{j<h}(a_j+\widehat W(c)\,a_{j+h}+a_{j+h})X_j$. The new coefficients take $h$ multiplications and $2h$ additions. Then the same step is applied to each of these two polynomials and to the space $V$. After $\ell$ rounds of at most $3\cdot2^{\ell-1}$ operations each, the values remain.

[Wiedemann towers of binary fields](binary-tower.md) give examples of the fields $\mathbb{F}_{2^k}$.

## Sources

- Sian-Jheng Lin, Wei-Ho Chung, Yunghsiang S. Han, "Novel Polynomial Basis and Its Application to Reed-Solomon Erasure Codes", FOCS (2014).
- Benjamin E. Diamond, Jim Posen, "Succinct Arguments over Towers of Binary Fields", EUROCRYPT (2025), IACR ePrint 2023/1784.
