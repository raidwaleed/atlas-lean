# Mod-p Adams spectral sequence under p-adic completion

Let $p$ be a prime. For a spectrum $X$, let $X_b$ be its $p$-adic completion and $X_m = X_{\mathbb{Z}/(p^m)}$ for integers $m \ge 1$.

Let $X$ be a spectrum. Then for the [mod-$p$ Adams spectral sequence](classical-adams-spectral-sequence.md):

1. The map $X \to X_b$ induces an isomorphism of mod-$p$ Adams spectral sequences.
2. For every $k \in \mathbb{Z}$, $\pi_k(X_b) \cong \pi_k(X) \otimes_{\mathbb{Z}} \mathbb{Z}_p$.
3. If $\pi_i(X)$ is finitely generated for every $i$, then $X_b \cong \operatorname{holim}_m X_m$, where $\operatorname{holim}$ is the homotopy inverse limit over $m \ge 1$.

In item 1, for an arbitrary spectrum $X$, the mod-$p$ Adams spectral sequence is the one of the canonical [Adams resolution](adams-resolution.md), built from the smash powers of the fiber of $\mathbb S\to H\mathbb F_p$, and the isomorphism holds on every page. The description of the second page by Ext groups and its independence of the resolution, on the page on the classical spectral sequence, concern bounded-below spectra with finite mod-$p$ cohomology in each degree. If $X$ is such a spectrum, so is $X_b$, with the same mod-$p$ cohomology. Item 1 says nothing about convergence.

## Depends on

- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)
- [The p-adic completion of a spectrum by a Moore spectrum](../moore-spectra-and-p-adic-completion/p-adic-completion-of-a-spectrum.md)

## Proof depends on

- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)
- [Exact couple of the mod-p Adams tower](adams-tower-exact-couple.md)
- [Mod-p Adams resolution of a spectrum](adams-resolution.md), for the canonical resolution
- [A spectrum and its p-adic completion have the same mod-p homology](../moore-spectra-and-p-adic-completion/p-adic-completion-and-mod-p-homology.md), for 1
- [Homotopy groups of the smash product with a Moore spectrum](../moore-spectra-and-p-adic-completion/homotopy-of-a-smash-product-with-a-moore-spectrum.md), for 2
- [The p-adic completion of a spectrum with finitely generated homotopy groups is a homotopy limit](../moore-spectra-and-p-adic-completion/p-adic-completion-as-a-homotopy-limit.md), for 3

## Related results

- [Adams E-infinity identification for towers with trivial homotopy limit](adams-e-infinity-filtration-quotient.md)

## Expansion

The definitions of $X_b$ and $X_m$ and the three steps of the proof have pages, listed above. What is left: expand the pages on the Adams spectral sequence and on the Milnor exact sequence that are still planned, and compare the proof of 3 with the route through an equivalence $X\wedge\prod_mS_{\mathbb Z/(p^m)}\simeq\prod_mX_m$ for $X$ of finite type (Adams, Part III, Theorem 15.2).

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 2, Section 2.1, Definition 2.1.14 and Lemma 2.1.15, pp. 46–47.
- J. F. Adams, *Stable Homotopy and Generalised Homology*, Chicago Lectures in Mathematics, University of Chicago Press, 1974, Proposition 6.7, Theorem 15.2 and p. 200.
