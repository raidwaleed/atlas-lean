# Del Giudice–Di Vecchia–Fubini operators on the covariant Fock spaces

Fix $D\ge2$ and $\alpha'>0$, and use the [covariant Fock spaces](covariant-open-string-fock-space.md) $\mathcal F(q)$, $q\in\mathbb R^D$, of the free open bosonic string, with oscillators $\alpha_m^\mu$, zero modes $\alpha_0^\mu=\sqrt{2\alpha'}\,q^\mu$ on $\mathcal F(q)$ and the dot product $u\cdot v=\eta_{\mu\nu}u^\mu v^\nu$ of signature $(-,+,\ldots,+)$. For $q,q'\in\mathbb R^D$ let $\iota_{q,q'}:\mathcal F(q)\to\mathcal F(q')$ be the linear isomorphism that sends $\alpha_{-m_1}^{\mu_1}\cdots\alpha_{-m_j}^{\mu_j}|0;q\rangle$ to $\alpha_{-m_1}^{\mu_1}\cdots\alpha_{-m_j}^{\mu_j}|0;q'\rangle$.

Fix a nonzero vector $k\in\mathbb R^D$ with $k\cdot k=0$, a vector $e\in\mathbb R^D$ with $e\cdot k=0$, and a momentum $p\in\mathbb R^D$ with

$$
2\alpha'\,k\cdot p=1 .
$$

For an integer $n$, define operators $S_{n,r}$ and $T_{n,s}$ ($r,s\ge0$) on each $\mathcal F(q)$ as the coefficients of the formal power series in an indeterminate $w$

$$
\sum_{r\ge0}S_{n,r}\,w^r=\exp\Bigl(n\sqrt{2\alpha'}\sum_{l>0}\frac{k\cdot\alpha_{-l}}{l}\,w^l\Bigr),\qquad
\sum_{s\ge0}T_{n,s}\,w^s=\exp\Bigl(-n\sqrt{2\alpha'}\sum_{l>0}\frac{k\cdot\alpha_{l}}{l}\,w^l\Bigr),
$$

so that $S_{n,r}$ is a polynomial in the $k\cdot\alpha_{-l}$ and $T_{n,s}$ a polynomial in the $k\cdot\alpha_l$, $1\le l\le r$ or $s$, with $S_{n,0}=T_{n,0}=1$. The **DDF operator** $A_n(e):\mathcal F(p)\to\mathcal F(p+nk)$ is

$$
A_n(e)\,\psi=\iota_{p,p+nk}\Bigl(\sum_{r,s\ge0}e\cdot\alpha_{n+r-s}\,S_{n,r}\,T_{n,s}\,\psi\Bigr)\qquad(\psi\in\mathcal F(p)),
$$

where $e\cdot\alpha_0$ acts as the scalar $\sqrt{2\alpha'}\,e\cdot p$. For each $\psi$ only finitely many terms are nonzero, and the operators $e\cdot\alpha_l$ and $k\cdot\alpha_m$ commute with one another because $e\cdot k=k\cdot k=0$, so the order of the factors does not matter. In particular $A_0(e)$ is multiplication by $\sqrt{2\alpha'}\,e\cdot p$.

**Momentum and level conventions.** Since $k\cdot k=0$, the target momentum $p+nk$ again satisfies $2\alpha'\,k\cdot(p+nk)=1$ and $e\cdot(p+nk)=e\cdot p$, so DDF operators with the same $k$ can be composed. With the level operator $N$ and $L_0=\alpha'q^2+N$ of the [Virasoro representation](open-string-virasoro-representation.md), the level $1-\alpha'q^2$ that a physical state of momentum $q$ has at intercept $1$ is lowered by $n$ in passing from $q=p$ to $q=p+nk$, because $(p+nk)^2=p^2+n/\alpha'$. The **transverse** DDF operators are the $A_n(e)$ with $e$ in the $(D-2)$-dimensional subspace $\{k,p\}^\perp=\{k,p+nk\}^\perp$, on which the dot product is positive definite.

Formally, $A_n(e)$ is the constant Fourier coefficient in $\tau$ of $(2\alpha')^{-1/2}\,e\cdot\dot X(\tau)\,{:}\exp\bigl(in\,k\cdot X(\tau)\bigr){:}$ for the boundary coordinate $X^\mu(\tau)=x^\mu+2\alpha'p^\mu\tau+i\sqrt{2\alpha'}\sum_{m\ne0}\alpha_m^\mu e^{-im\tau}/m$, where $e^{in\,k\cdot x}$ shifts the momentum by $nk$. The definition involves no quotient: the identification of physical states modulo null states with a transverse Fock space is the separate [DDF isometry](ddf-isometry.md).

## Depends on

- [Covariant Fock space of the open bosonic string](covariant-open-string-fock-space.md)
- [Virasoro representation on the open-string Fock space](open-string-virasoro-representation.md), for the level operator $N$ and $L_0$

## Proof depends on

None.

## Expansion

A good expansion compares the normalization above (the factor $(2\alpha')^{-1/2}$, the condition $2\alpha'\,k\cdot p=1$ and the sign of the exponent) with exact places in the cited books, and adds pages for the commutation relations of the DDF operators among themselves and with the Virasoro operators.

## Sources

The normalization above is derived here from the conventions of the covariant Fock space page.

- M. B. Green, J. H. Schwarz and E. Witten, *Superstring Theory, Vol. 1: Introduction*, Cambridge University Press, 1987, Chapter 2 (not read; unverified).
- J. Polchinski, *String Theory, Vol. I: An Introduction to the Bosonic String*, Cambridge University Press, 1998, Chapter 4 (not read; unverified).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, Chapter 31, §§31.5–31.7 (not read; unverified).
