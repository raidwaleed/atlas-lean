# Monomial basis of the integral cusp forms of level one

For $z$ in the upper half-plane put $q = e^{2\pi i z}$. Let

$$
E_4 = 1 + 240 \sum_{n \ge 1} \sigma_3(n) q^n, \qquad
E_6 = 1 - 504 \sum_{n \ge 1} \sigma_5(n) q^n, \qquad
\Delta = q \prod_{n \ge 1} (1 - q^n)^{24},
$$

where $\sigma_r(n)$ is the sum of the $r$-th powers of the positive divisors of $n$. Let $k \ge 0$ be an even integer. Let $S_k$ be the complex vector space of cusp forms of weight $k$ for $\mathrm{SL}_2(\mathbb{Z})$, and let $S_k(\mathbb{Z})$ be the additive group of those $f \in S_k$ whose Fourier coefficients, that is, the coefficients of the powers of $q$, are all integers. Put $\epsilon = 0$ if $4$ divides $k$ and $\epsilon = 1$ otherwise. For every integer $j \ge 1$ with $12 j + 6 \epsilon \le k$ put

$$
f_j = \Delta^j \, E_4^{(k - 12 j - 6 \epsilon)/4} \, E_6^{\epsilon} .
$$

The exponent of $E_4$ is a nonnegative integer. Each $f_j$ is in $S_k(\mathbb{Z})$, and its Fourier expansion begins with $q^j$, with coefficient $1$. The forms $f_j$ are a basis of the abelian group $S_k(\mathbb{Z})$ and a basis of the complex vector space $S_k$. If there is no such $j$, then both are zero.

## Expansion

The forms $f_j$ have integral coefficients and different orders at infinity, so they are linearly independent. The ring of modular forms of level one is the polynomial ring in $E_4$ and $E_6$; counting the monomials of weight $k$, and leaving out one dimension for the constant term if there is a nonzero form of weight $k$, shows that the dimension of $S_k$ is the number of the $f_j$. So they are a basis of $S_k$. If $f$ in $S_k$ has integral coefficients, its coordinates in this basis are found one after the other from the coefficients of $q, q^2, \dots$, and they are integers because each $f_j$ begins with $q^j$ with coefficient $1$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Lang's book for the integral basis of the cusp forms of level one, compare the statement with it and give the place.

## Depends on

- [Cusp form](modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/cusp-form.md)
- [The modular discriminant in terms of Eisenstein series](epstein-zeta-kronecker-limit-formulas-eta-function/kronecker-limit-formulas-and-the-discriminant/discriminant-eq-eisenstein-cube-sub-sq.md), for $\Delta$, $E_4$ and $E_6$

## Proof depends on

- [Polynomial coordinates for the graded ring](epstein-zeta-kronecker-limit-formulas-eta-function/kronecker-limit-formulas-and-the-discriminant/level-one-modular-forms-and-their-graded-ring/polynomial-coordinates-for-the-graded-ring.md)
- [The `q`-expansion of `E₄` has integer coefficients](modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/q-expansion-e4-eq-map-eisenstein4.md)
- [The `q`-expansion of `E₆` has integer coefficients](modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/q-expansion-e6-eq-map-eisenstein6.md)

## Sources

- S. Lang, *Introduction to Modular Forms*, Grundlehren der mathematischen Wissenschaften 222, Springer, 1976 (not read; unverified).
