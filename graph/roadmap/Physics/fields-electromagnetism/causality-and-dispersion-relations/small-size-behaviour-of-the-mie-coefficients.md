# Small-size behaviour of the Mie coefficients

Fix an integer $n\ge1$ and a complex relative index $m\ne0$. For $x=ka>0$ let $a_n$ and $b_n$ be the [Mie coefficients](mie-coefficients-from-nonsingular-matching.md) of the homogeneous nonmagnetic sphere, given by

$$
a_n=\frac{m\,\psi_n(mx)\,\psi_n'(x)-\psi_n(x)\,\psi_n'(mx)}{m\,\psi_n(mx)\,\xi_n'(x)-\xi_n(x)\,\psi_n'(mx)},\qquad
b_n=\frac{\psi_n(mx)\,\psi_n'(x)-m\,\psi_n(x)\,\psi_n'(mx)}{\psi_n(mx)\,\xi_n'(x)-m\,\xi_n(x)\,\psi_n'(mx)}
$$

wherever the denominators are nonzero, with the Riccati–Bessel factors $\psi_n(u)=u\,j_n(u)$ and $\xi_n(u)=u\,h_n^{(1)}(u)$ of the [order-one vector spherical waves](order-one-vector-spherical-waves.md). Each prime differentiates the function in its own argument, so $\psi_n'(mx)$ is $\psi_n'$ evaluated at $mx$. Write $(2n+1)!!=1\cdot3\cdots(2n+1)$ and $(2n-1)!!=1\cdot3\cdots(2n-1)$. As $x\to0^+$ with $n$ and $m$ fixed:

1. The denominator of $b_n$ is nonzero for all small $x>0$, and $b_n=O(x^{2n+3})$.
2. If $nm^2+n+1\ne0$, the denominator of $a_n$ is nonzero for all small $x>0$, and

    $$
    a_n=-\frac{i\,(n+1)\,(m^2-1)}{(2n+1)!!\,(2n-1)!!\,(nm^2+n+1)}\,x^{2n+1}+O(x^{2n+3}).
    $$

    In particular, $a_n=O(x^{2n+1})$; for $n=1$, where the hypothesis reads $m^2\ne-2$, $a_1=-\dfrac{2i}{3}\dfrac{m^2-1}{m^2+2}\,x^3+O(x^5)$.
3. (Zero contrast.) If $m^2=1$, then $a_n=b_n=0$ for every $x>0$ at which the denominators are nonzero.

The constants in the $O$-terms depend on $n$ and $m$. Here $i^2=-1$.

## Depends on

- [Mie coefficients from nonsingular matching](mie-coefficients-from-nonsingular-matching.md)
- [Order-one vector spherical waves](order-one-vector-spherical-waves.md)

## Proof depends on

- [An entire solution pair for the free radial equation](../../../Analysis/special-functions/bessel-functions/energy-normalized-free-radial-solutions/an-entire-solution-pair-for-the-free-radial-equation.md): the formulas for $j_n$ and $y_n$ through $w^{-1}\frac{d}{dw}$.
- [Origin normalization of the entire free radial solution](../../../Analysis/special-functions/bessel-functions/energy-normalized-free-radial-solutions/origin-normalization-of-the-entire-free-radial-solution.md): the leading coefficient $1/(2n+1)!!$ of $j_n$ at zero.
- [Termwise differentiation of locally normally convergent holomorphic series](../../../Analysis/sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md)

## Expansion

The lemma is derived here. A good expansion compares it with the dipole terms of the cited source.

## Sources

- D. C. Tzarouchis, P. Ylä-Oijala and A. Sihvola, [*Unveiling the scattering behavior of small spheres*](https://arxiv.org/pdf/1606.05523v4), Physical Review B 94 (2016), 140301, arXiv:1606.05523v4, p. 1, (3)–(4) (not read; unverified), for the dipole terms.

The lemma in this form, with the leading coefficient for every degree and the zero-contrast case, is derived here.
