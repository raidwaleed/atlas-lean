# Adams E-infinity identification for towers with trivial homotopy limit

**Homotopy inverse limit.** Let $\cdots \to X_2 \to X_1 \to X_0$ be a tower of spectra. Its homotopy inverse limit $\operatorname{holim}_i X_i$ is the fiber of the map $\prod_i X_i \to \prod_i X_i$ whose component at $i$ is the projection to $X_i$ minus the projection to $X_{i+1}$ followed by $X_{i+1} \to X_i$ (D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, Section 2.1, Definition 2.1.10).

Let $p$ be a prime. Let $X$ be a spectrum with a [mod-$p$ Adams resolution](adams-resolution.md) $(X_s, g_s)$ such that the homotopy inverse limit $\operatorname{holim}_s X_s$ is contractible. Write $u = t - s$ for integers $s \ge 0$ and $t \in \mathbb{Z}$. Then $\bigcap_{s \ge 0} \operatorname{im}(\pi_u(X_s) \to \pi_u(X)) = 0$ in $\pi_u(X)$, and for every $s \ge 0$ and $t \in \mathbb{Z}$,

$$
E_\infty^{s,t} \cong \operatorname{im}(\pi_u(X_s) \to \pi_u(X)) \big/ \operatorname{im}(\pi_u(X_{s+1}) \to \pi_u(X)).
$$

## Depends on

- [Mod-p Adams resolution of a spectrum](adams-resolution.md)
- [The category of spectra](../spectra.md)
- [Triangulated structure on the stable homotopy category](../spectra-and-framed-bordism/triangulated-structure-stable-homotopy-category.md)
- [Homotopy groups of a spectrum](../stable-homotopy-groups.md)
## Proof depends on

- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)
- [Milnor exact sequence for a tower of spectra](../milnor-exact-sequence-of-a-tower.md)
- [Exact couple of the mod-p Adams tower](adams-tower-exact-couple.md)
- [Exact couples](../../../../CategoryTheory/homological-algebra/spectral-sequences/exact-couples.md)
- [Eilenberg–MacLane spectra](../spectra-and-framed-bordism/eilenberg-maclane-spectrum.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 2, Section 2.1, Definition 2.1.10, pp. 44–45, and Lemma 2.1.12, p. 46.
