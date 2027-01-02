# Algebraic independence of the Eisenstein series of weights two, four and six

For $z$ in the upper half-plane put $q = e^{2\pi i z}$ and

$$
E_2(z) = 1 - 24 \sum_{n \ge 1} \sigma_1(n) q^n, \quad
E_4(z) = 1 + 240 \sum_{n \ge 1} \sigma_3(n) q^n, \quad
E_6(z) = 1 - 504 \sum_{n \ge 1} \sigma_5(n) q^n,
$$

where $\sigma_r(n)$ is the sum of the $r$-th powers of the positive divisors of $n$. The functions $E_2$, $E_4$ and $E_6$ are algebraically independent over $\mathbb{C}$: if $P \in \mathbb{C}[X, Y, Z]$ is a polynomial with $P(E_2(z), E_4(z), E_6(z)) = 0$ for every $z$ in the upper half-plane, then $P = 0$.

## Expansion

Give $X$, $Y$, $Z$ the weights $2$, $4$, $6$. Under a matrix in $\mathrm{SL}_2(\mathbb{Z})$ with bottom row $(c, d)$, the forms $E_4$ and $E_6$ are multiplied by $(cz + d)^4$ and $(cz + d)^6$, and $E_2$ becomes $(cz + d)^2 E_2 + \frac{6c}{\pi i}(cz + d)$. For a fixed $z$, a relation $P(E_2, E_4, E_6) = 0$ therefore gives a polynomial in $c$ and $d$ that vanishes at all pairs of coprime integers, so all its coefficients are $0$. This separates the weights and shows that, for each part $P_w$ of $P$ of weight $w$, all derivatives of $P_w$ with respect to $X$ vanish at $(E_2, E_4, E_6)$ too. If some $P_w$ is not zero, let $n$ be its degree in $X$; its derivative of order $n$ is a nonzero polynomial in $Y$ and $Z$ that vanishes at $(E_4, E_6)$, which contradicts the algebraic independence of $E_4$ and $E_6$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Zagier's text for the algebraic independence of the Eisenstein series of weights two, four and six and for the ring of quasimodular forms, compare the statement with it and give the place.

## Depends on

- [Algebraically independent family](../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/algebraically-independent-family.md)
- [The modular discriminant in terms of Eisenstein series](epstein-zeta-kronecker-limit-formulas-eta-function/kronecker-limit-formulas-and-the-discriminant/discriminant-eq-eisenstein-cube-sub-sq.md), for $E_4$ and $E_6$
- [Differentiating the normalised Eisenstein series of weight two](ramanujan-s-derivative-identity-for-the-weight-t/differentiating-the-normalised-eisenstein-series.md), for $E_2$

## Proof depends on

- [Polynomial coordinates for the graded ring](epstein-zeta-kronecker-limit-formulas-eta-function/kronecker-limit-formulas-and-the-discriminant/level-one-modular-forms-and-their-graded-ring/polynomial-coordinates-for-the-graded-ring.md), for the algebraic independence of $E_4$ and $E_6$

## Sources

- D. Zagier, "Elliptic modular forms and their applications", in *The 1-2-3 of Modular Forms*, Universitext, Springer, 2008, 1–103 (not read; unverified).
