# Spacelike spectator vacuum and the intercept shift

For the free open bosonic string fix an integer $2\le D\le25$, a real intercept $a\le1$, a parameter $\alpha'>0$ and a nonzero momentum $p\in\mathbb R^D$. Use the metric $\operatorname{diag}(-1,1,\ldots,1)$ and write $p^2=p\cdot p$. Adjoin $26-D$ spacelike directions. There exists a real momentum $q\in\mathbb R^{26-D}$ with Euclidean squared norm

$$
|q|^2=\frac{1-a}{\alpha'}.
$$

For every such $q$, the enlarged momentum $P=(p,q)$ is nonzero and $P^2=p^2+|q|^2$. At $a=1$ the added momentum is zero.

Write $\mathcal F_d(k)$ for the covariant Fock space in dimension $d$ at momentum $k$, with Hermitian pairing $\langle\cdot,\cdot\rangle_d$ and normally ordered Virasoro operators $L_m^{(d)}$ at the same $\alpha'$. The added oscillators have the same rules with the Euclidean metric and momentum $q$. Write $|0;q\rangle$ for their vacuum of squared norm one. Identifying the enlarged space with the algebraic tensor product over $\mathbb C$ of the original and added oscillator spaces, the map

$$
J_q\colon\mathcal F_D(p)\longrightarrow\mathcal F_{26}(P),
\qquad J_q\psi=\psi\otimes |0;q\rangle
$$

is a linear injection. It sends each creation monomial on the original vacuum to the same monomial on the enlarged vacuum. For all $\psi,\phi\in\mathcal F_D(p)$,

$$
\langle J_q\psi,J_q\phi\rangle_{26}=\langle\psi,\phi\rangle_D.
$$

The positive modes and the zero mode satisfy

$$
L_m^{(26)}J_q=J_q L_m^{(D)}\quad(m\in\mathbb Z,\ m>0),
\qquad L_0^{(26)}J_q=J_q L_0^{(D)}+(1-a)J_q.
$$

## Depends on

- [Covariant Fock space of the open bosonic string](covariant-open-string-fock-space.md)
- [Virasoro representation on the open-string Fock space](open-string-virasoro-representation.md)
- [Algebraic tensor product of modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-of-modules/formal-sums-of-bilinear-generators.md)

## Proof depends on

None.

## Sources

The vacuum embedding and the mode identities are derived here. The following references are inherited for the string model only.

- M. B. Green, J. H. Schwarz and E. Witten, *Superstring Theory, Vol. 1: Introduction*, Cambridge University Press, 1987, Chapter 2 (not read; unverified).
- J. Polchinski, *String Theory, Vol. I: An Introduction to the Bosonic String*, Cambridge University Press, 1998, Chapter 4 (not read; unverified).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, Chapter 31, §§31.5–31.7 (not read; unverified).
