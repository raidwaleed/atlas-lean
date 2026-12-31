# Holomorphic Poincaré series and the space of cusp forms

Let $\Gamma$ be a subgroup of finite index in $\mathrm{SL}_2(\mathbb{Z})$, for example a congruence subgroup, and let $k \ge 3$ be an integer. Let $h$ be the smallest positive integer such that $\begin{pmatrix} 1 & h \\ 0 & 1 \end{pmatrix} \in \Gamma$, and let $\Gamma_\infty$ be the infinite cyclic subgroup that this matrix generates. For $z$ in the upper half-plane, $\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Gamma$ and an integer $m \ge 1$ put $\gamma z = (az + b)/(cz + d)$ and

$$
P_m(z) = \sum_{\gamma \in \Gamma_\infty \backslash \Gamma} (c z + d)^{-k} \, e^{2\pi i m \gamma z / h} .
$$

The terms do not depend on the choice of $\gamma$ in its coset. The series converges absolutely, and uniformly on compact subsets of the upper half-plane. Each $P_m$ is a cusp form of weight $k$ for $\Gamma$, which may be zero, and the functions $P_m$, for $m \ge 1$, span the complex vector space $S_k(\Gamma)$ of cusp forms of weight $k$ for $\Gamma$.

## Expansion

A coset in $\Gamma_\infty \backslash \Gamma$ is determined by the bottom row $(c, d)$ of its elements, so the series is dominated by the sum of $|cz + d|^{-k}$ over pairs of coprime integers, which converges for $k > 2$. For the behaviour at a cusp, apply to $P_m$ the action of weight $k$ of a matrix of $\mathrm{SL}_2(\mathbb{Z})$ that maps $\infty$ to the cusp; this gives a series of the same form over other bottom rows $(c, d)$. For $z = x + iy$ with $y \ge 1$, the terms with $c = 0$, at most two of them, have the absolute value $e^{-2\pi m y/h}$. For $c \ne 0$ the sum over $d$ is at most a constant, which depends on $k$, times $(|c| y)^{1-k}$, and the sum of these bounds over $c$ tends to $0$ as $y$ grows. So $P_m$ vanishes at every cusp. For a cusp form $f$ with Fourier expansion $f(z) = \sum_{n \ge 1} a_n e^{2\pi i n z/h}$, unfolding the Petersson integral of $f(z) \overline{P_m(z)} y^k$ for the hyperbolic area gives $a_m$ times a positive constant that depends on $m$, $k$, $h$ and $\Gamma$, but not on $f$, except when $k$ is odd and $\Gamma$ contains the matrix $-1$, where all these functions are $0$. So a cusp form that is orthogonal to every $P_m$ has all its Fourier coefficients equal to $0$ and is zero. As $S_k(\Gamma)$ has finite dimension and the Petersson inner product is positive definite on it, the $P_m$ span $S_k(\Gamma)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Iwaniec's book for the Poincaré series and the theorem that they span the space of cusp forms, compare the statement with it, the group and the weight included, and give the place.

## Depends on

- [Cusp form](modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/cusp-form.md)

## Proof depends on

- [The inverse-power lattice sum in two dimensions](hecke-theory-eisenstein-series-newforms-congruences/eisenstein-series-and-eisenstein-congruences/summability-of-inverse-powers-on-the-integer-lat/the-inverse-power-lattice-sum-in-two-dimensions.md)
- [Cusp forms on an arithmetic subgroup form a finite-dimensional space](modular-group-slash-action-and-q-expansions/spaces-of-modular-forms-on-arithmetic-subgroups/finite-dimensional-of-is-arithmetic-2.md), for groups with strict period one
- [Positivity of the Petersson pairing](petersson-inner-product-and-l-functions/petersson-inner-product/petersson-self-pos.md), for $\Gamma_0(N)$

## Sources

- H. Iwaniec, *Topics in Classical Automorphic Forms*, Graduate Studies in Mathematics 17, American Mathematical Society, 1997 (not read; unverified).
