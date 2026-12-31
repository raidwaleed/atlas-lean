# The p-adic completion of a spectrum by a Moore spectrum

Let $S_G$ be the [Moore spectrum](moore-spectrum.md) of an abelian group $G$. For a spectrum $X$ the *spectrum with coefficients in $G$* is $X_G=X\wedge S_G$.

Let $p$ be a prime. The *$p$-adic completion* of $X$ in the sense of this page is

$$
X_b=X_{\mathbb Z_p}=X\wedge S_{\mathbb Z_p},
$$

and $X_m=X_{\mathbb Z/(p^m)}=X\wedge S_{\mathbb Z/(p^m)}$ for $m\ge1$.

**Maps.** Fix a map $j:\mathbb S\to S_{\mathbb Z_p}$ that represents $1\in\mathbb Z_p=\pi_0(S_{\mathbb Z_p})$. It gives the map $X=X\wedge\mathbb S\to X_b$. Fix maps $t_m:S_{\mathbb Z/(p^{m+1})}\to S_{\mathbb Z/(p^m)}$ that induce the projections $\mathbb Z/(p^{m+1})\to\mathbb Z/(p^m)$ on $\pi_0$; such maps exist. They make $(X_m)_{m\ge1}$ a tower, whose homotopy inverse limit $\operatorname{holim}_mX_m$ is that of the page on the [Milnor exact sequence](../milnor-exact-sequence-of-a-tower.md).

If the homotopy groups of $X$ are not finitely generated, $X_b$ can be different from $\operatorname{holim}_mX_m$. For $X=H\mathbb Q$ the first is $H\mathbb Q_p$ and the second is $0$.

## Depends on

- [Moore spectrum of an abelian group](moore-spectrum.md)
- [The smash product of spectra](../smash-product-of-spectra.md)
- [Milnor exact sequence for a tower of spectra](../milnor-exact-sequence-of-a-tower.md)
- [The ring of p-adic integers](../../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md)
- [Reduction of a p-adic integer modulo a prime power](../../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/the-p-adic-integers-and-their-residue-rings/reduction-of-a-p-adic-integer-modulo-a-prime-pow.md), for the projections $\mathbb Z/(p^{m+1})\to\mathbb Z/(p^m)$ and $\mathbb Z_p\to\mathbb Z/(p^m)$

## Proof depends on

- [Homotopy groups of the smash product with a Moore spectrum](homotopy-of-a-smash-product-with-a-moore-spectrum.md), for the homotopy groups in the example

## Expansion

Compare the definitions with the cited ones.

## Sources

- D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, 2nd ed., AMS Chelsea Publishing, 2004, Section 2.1, Definition 2.1.10, for homotopy inverse limits, and Definition 2.1.14, pp. 46–47, for $X_G$, $X_b$ and $X_m$ (not read; unverified).
