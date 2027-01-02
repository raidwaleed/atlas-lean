# Homotopy groups of the smash product with a Moore spectrum

Let $X$ be a spectrum, let $G$ be an abelian group with the [Moore spectrum](moore-spectrum.md) $S_G$ constructed from a free resolution of $G$, and let $k\in\mathbb Z$. There is an exact sequence

$$
0\to\pi_k(X)\otimes G\to\pi_k(X\wedge S_G)\to\operatorname{Tor}_1^{\mathbb Z}\bigl(\pi_{k-1}(X),G\bigr)\to0 .
$$

Its first map is the product $x\otimes g\mapsto x\wedge g$ for $x\in\pi_k(X)$ and $g\in\pi_0(S_G)=G$. The sequence is natural in $X$. If $f:S_G\to S_{G'}$ is any map and $\varphi=\pi_0(f):G\to G'$, then $X\wedge f$ induces a map between the sequences of $G$ and $G'$ that is $\pi_k(X)\otimes\varphi$ on the first term and $\operatorname{Tor}_1^{\mathbb Z}(\pi_{k-1}(X),\varphi)$ on the last one.

In particular $\pi_k(X\wedge S_G)\cong\pi_k(X)\otimes G$ if $G$ is torsion-free.

## Depends on

- [Moore spectrum of an abelian group](moore-spectrum.md)
- [The smash product of spectra](../smash-product-of-spectra.md)
- [Homotopy groups of a spectrum](../stable-homotopy-groups.md)
- [Tor by deriving the second tensor factor](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/tor-by-deriving-the-second-tensor-factor/statement.md), for $\operatorname{Tor}_1^{\mathbb Z}$, computed from a free resolution of $G$

## Proof depends on

- [Triangulated structure on the stable homotopy category](../spectra-and-framed-bordism/triangulated-structure-stable-homotopy-category.md)
- [Moore spectrum of an abelian group](moore-spectrum.md), for the defining triangle and $\pi_0(\mathbb S)=\mathbb Z$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- J. F. Adams, *Stable Homotopy and Generalised Homology*, Chicago Lectures in Mathematics, University of Chicago Press, 1974, Part III, Proposition 6.7 (not read; unverified): background, for the homotopy of spectra with coefficients.
- The statement in this form and its proof are derived here.
