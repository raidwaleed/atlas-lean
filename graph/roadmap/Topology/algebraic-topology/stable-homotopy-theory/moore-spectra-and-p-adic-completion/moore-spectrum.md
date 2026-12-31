# Moore spectrum of an abelian group

For a spectrum $E$ write $H_k(E;\mathbb Z)=\pi_k(H\mathbb Z\wedge E)$. A *Moore spectrum* of an [abelian group](../../../../GroupTheory/group-basics/abelian-group.md) $G$ is a spectrum $S_G$ with $\pi_k(S_G)=0$ for $k<0$, $H_0(S_G;\mathbb Z)\cong G$ and $H_k(S_G;\mathbb Z)=0$ for $k\ne0$.

**Construction.** Take a free resolution $0\to\mathbb Z^{(J)}\xrightarrow{d}\mathbb Z^{(I)}\xrightarrow{\varepsilon}G\to0$. As $\pi_0(\mathbb S)=\mathbb Z$, the homotopy classes of maps $\bigvee_J\mathbb S\to\bigvee_I\mathbb S$ correspond to the homomorphisms $\mathbb Z^{(J)}\to\mathbb Z^{(I)}$. The cofiber of the map that belongs to $d$ is a Moore spectrum of $G$. So there is a distinguished triangle

$$
\bigvee_J\mathbb S\xrightarrow{\ d\ }\bigvee_I\mathbb S\xrightarrow{\ q\ }S_G\longrightarrow\Sigma\bigvee_J\mathbb S ,
$$

and $\pi_0(q)=\varepsilon$ gives an isomorphism $\pi_0(S_G)\cong G$.

**Uniqueness.** Any two Moore spectra of $G$ are equivalent, by an equivalence that induces the identity of $G$ on $\pi_0$. Whether such an equivalence is unique is left open here.

For example $S_{\mathbb Z}=\mathbb S$, and $S_{\mathbb Z/n}$ is the cofiber of $n:\mathbb S\to\mathbb S$ for $n\ge1$.

## Depends on

- [The category of spectra](../spectra.md)
- [The smash product of spectra](../smash-product-of-spectra.md)
- [Homotopy groups of a spectrum](../stable-homotopy-groups.md)
- [Eilenberg–MacLane spectra](../spectra-and-framed-bordism/eilenberg-maclane-spectrum.md)
- [Triangulated structure on the stable homotopy category](../spectra-and-framed-bordism/triangulated-structure-stable-homotopy-category.md)

## Proof depends on

- [Comparison of suspension-colimit and spectrum homotopy groups](../spectra-and-framed-bordism/stabilization-colimit-spectrum-homotopy.md), for $\pi_k(\mathbb S)=0$ if $k<0$ and $\pi_0(\mathbb S)\cong\pi_n(S^n)$ if $n\ge2$
- [Hurewicz theorem for (n−1)-connected spaces, n ≥ 2](../../homology-cohomology/hurewicz-theorem/hurewicz-theorem.md), for $\pi_n(S^n)\cong\mathbb Z$
- [Triangulated structure on the stable homotopy category](../spectra-and-framed-bordism/triangulated-structure-stable-homotopy-category.md)

## Expansion

The uniqueness uses two facts on spectra without negative homotopy groups that still need pages: the lowest homotopy group agrees with the lowest integral homology group (Hurewicz), and a map that induces isomorphisms on integral homology is an equivalence (Whitehead). The construction does not need them.

## Sources

- J. F. Adams, *Stable Homotopy and Generalised Homology*, Chicago Lectures in Mathematics, University of Chicago Press, 1974, p. 200 (not read; unverified), for Moore spectra.
- D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, 2nd ed., AMS Chelsea Publishing, 2004, Section 2.1, Definition 2.1.14, pp. 46–47 (not read; unverified), for spectra with coefficients.
