# The p-adic completion of a spectrum with finitely generated homotopy groups is a homotopy limit

Let $p$ be a prime and let $X$ be a spectrum such that $\pi_i(X)$ is a finitely generated abelian group for every $i\in\mathbb Z$. With the notation of the page on the [$p$-adic completion](p-adic-completion-of-a-spectrum.md) there are maps $h_m:S_{\mathbb Z_p}\to S_{\mathbb Z/(p^m)}$, $m\ge1$, that induce the projections $\mathbb Z_p\to\mathbb Z/(p^m)$ on $\pi_0$, and an equivalence

$$
X_b=X\wedge S_{\mathbb Z_p}\ \xrightarrow{\ \simeq\ }\ \operatorname{holim}_mX_m
$$

whose component in $X_m=X\wedge S_{\mathbb Z/(p^m)}$ is $X\wedge h_m$. The maps $h_m$ do not depend on $X$.

## Depends on

- [The p-adic completion of a spectrum by a Moore spectrum](p-adic-completion-of-a-spectrum.md)
- [Milnor exact sequence for a tower of spectra](../milnor-exact-sequence-of-a-tower.md)

## Proof depends on

- [Homotopy groups of the smash product with a Moore spectrum](homotopy-of-a-smash-product-with-a-moore-spectrum.md)
- [Milnor exact sequence for a tower of spectra](../milnor-exact-sequence-of-a-tower.md)
- [Moore spectrum of an abelian group](moore-spectrum.md), for the defining triangle of $S_{\mathbb Z_p}$ and $\pi_0(\mathbb S)=\mathbb Z$
- [Mittag-Leffler towers have vanishing first derived limit](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/mittag-leffler-towers-have-vanishing-lim-one.md), for the tower with surjective maps and for the towers of finite groups
- [Reduction of a p-adic integer modulo a prime power](../../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/the-p-adic-integers-and-their-residue-rings/reduction-of-a-p-adic-integer-modulo-a-prime-pow.md), for $\mathbb Z_p$ as the limit of the $\mathbb Z/(p^m)$

## Expansion

The proof uses the homotopy groups only. It is derived here from the pages listed above, of which the one on the Milnor exact sequence is still to expand.

## Sources

- D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, 2nd ed., AMS Chelsea Publishing, 2004, Section 2.1, Lemma 2.1.15, pp. 46–47 (not read; unverified), for the statement.
- J. F. Adams, *Stable Homotopy and Generalised Homology*, Chicago Lectures in Mathematics, University of Chicago Press, 1974, Part III, Theorem 15.2 (not read; unverified): background, for smash products with products of spectra.
- The proof is derived here.
