# Localization of the Hurwitz integral to one fixed locus

Work over $\mathbb{C}$ in the setting of [simple Hurwitz numbers as integrals over the Hurwitz component of the branch locus](hurwitz-numbers-as-branch-morphism-integrals.md), with $g \ge 0$, $n \ge 1$ and $2g - 2 + n > 0$: $\mu = (\mu_1, \dots, \mu_n)$ is a partition of $d$, $b = 2d + 2g - 2$, $k = d - n$ and $r = b - k$; $\mathrm{Br} \colon \overline{\mathcal{M}}_g(\mathbb{P}^1, d) \to \mathbb{P}^b$ is the Fantechi–Pandharipande branch morphism, $M = \mathrm{Br}^{-1}(L_\infty)$ with its virtual class $[M]^{\mathrm{vir}}$ (the refined pullback of $[\overline{\mathcal{M}}_g(\mathbb{P}^1, d)]^{\mathrm{vir}}$ along the inclusion $L_\infty \subset \mathbb{P}^b$), $\mathrm{br} \colon M \to L_\infty$ its restriction, $p = k \cdot \infty + r \cdot 0 \in L_\infty$, and $M^\mu \subset M$ the Hurwitz component, which occurs in $[M]^{\mathrm{vir}}$ with [multiplicity $m_\mu$](multiplicity-of-the-hurwitz-component.md).

Let $\mathbb{C}^*$ act on $\mathbb{P}^1$ with weight $1$ on the tangent space at $\infty$. It induces actions on $\overline{\mathcal{M}}_g(\mathbb{P}^1, d)$ and on $\mathbb{P}^b = \operatorname{Sym}^b \mathbb{P}^1$ for which $\mathrm{Br}$ is equivariant, so $\mathrm{br}^*[p]$ is an equivariant class of degree $r$ on $M$. Let $(F_l)_l$ be the connected components of the fixed locus of $M$, and let $\nu_l$ be the classes in the equivariant Chow groups of the $F_l$, localized at the equivariant parameter $t$, determined by

$$
\sum_l i_* \nu_l = [M]^{\mathrm{vir}}
$$

in the localized equivariant Chow group of $M$, with $i$ the inclusions. Let $F_0$ be the component whose general point is a map with one contracted component of genus $g$ over $0$ and $n$ rational tails, the $i$-th mapping with degree $\mu_i$ to $\mathbb{P}^1$ and totally ramified over $0$ and $\infty$.

**Proposition.**

$$
m_\mu \int_{M^\mu} \mathrm{br}^*[p] = \int_{F_0} \mathrm{br}^*[p] \cap \nu_0 .
$$

## Depends on

- [Simple and double Hurwitz numbers](../simple-and-double-hurwitz-numbers.md)
- [Simple Hurwitz numbers as integrals over the Hurwitz component of the branch locus](hurwitz-numbers-as-branch-morphism-integrals.md)
- [Multiplicity of the Hurwitz component in the branch locus](multiplicity-of-the-hurwitz-component.md)
- [Virtual localization](../../../../../enumerative-geometry/virtual-classes/virtual-localization-sources/virtual-localization.md)

## Proof depends on

- [Multiplicity of the Hurwitz component in the branch locus](multiplicity-of-the-hurwitz-component.md)
- [Virtual localization](../../../../../enumerative-geometry/virtual-classes/virtual-localization-sources/virtual-localization.md)
- The localization theorem for equivariant Chow groups of Deligne–Mumford stacks (Edidin–Graham, Kresch).
- [The point class on fixed branch divisors](point-class-filter-on-fixed-branch-divisors.md)
- [Contracted loci and the residual branch discriminant](contracted-loci-and-the-residual-branch-discriminant.md)
- [Support of localized component shares](support-of-localized-component-shares.md)
- Geometric incidence inputs to check against Graber and Vakil: each irreducible component of $M^\mu$ meets $F_0$; no irreducible component of $M$ meets two distinct fixed components with branch multiplicity exactly $k$ at infinity; each irreducible component of $M$ meeting $F_0$ but not contained in $M^\mu$ has a general map with a contracted component away from infinity.

## Expansion

Localize each component's share $\Gamma_j$ of $[M]^{\mathrm{vir}}$ to classes $\eta_{l,j}$ on the $F_l$, and show that both sides of the proposition equal $\int_{F_0} \mathrm{br}^*[p] \cap \eta_{0,\mu}$: $\mathrm{br}^*[p]$ vanishes on fixed components with total ramification number above $k$ over $\infty$, because $\mathrm{br}$ maps them to a point other than $p$, where $[p]$ restricts to zero; $\int_{\Gamma_j} \mathrm{br}^*[p] = 0$ for components whose general map contracts a component away from $\infty$; $\eta_{l,j} = 0$ when $F_l$ misses $M_j$; no component of $M$ meets two fixed components with total ramification number exactly $k$ over $\infty$; and every component of $M$ other than $M^\mu$ that meets $F_0$ has general map contracting a component away from $\infty$.

The integral over such a $\Gamma_j$ is zero for this reason. If the general map contracts a component to $q \neq \infty$, the special locus there has ramification number at least $2$, so $q$ is a multiple point of $D$ in the branch divisor $k \cdot \infty + D$. The image of $M_j$ in $L_\infty$ therefore misses a general point $k \cdot \infty + p_1 + \dots + p_r$, with $p_1, \dots, p_r$ distinct. The integral is a number, so it can be computed without the torus action. There $[p]$ is also the class of that general point, and testing against that point gives $0$.

Together, these steps identify the contribution of $m_\mu [M^\mu]$ with the integral of $\mathrm{br}^*[p]$ against the full class $\nu_0$. They do not show that the other summands of $[M]^{\mathrm{vir}}$ vanish as classes.

Check the incidence statements and the equivariant component decomposition against the source. In the sum on $M$ take only fixed components lying in $M$, using reduced fixed supports for Chow groups. Decompose the virtual class into unlocalized dimension-$r$ shares $\Gamma_j$ on the irreducible components $M_j$. For those meeting $F_0$, the support and point-class restrictions identify each share's integral with its contribution at $F_0$. The residual discriminant kills the integral for every such component outside $M^\mu$. Sum the remaining shares using the multiplicity lemma. Components missing $F_0$ contribute nothing there, even if their integrals elsewhere do not vanish.

## Sources

- T. Graber and R. Vakil, [*Hodge integrals and Hurwitz numbers via virtual localization*](https://doi.org/10.1023/A:1021791611677), *Compositio Mathematica* 135 (2003). Locators refer to [arXiv:math/0003028v1](https://arxiv.org/abs/math/0003028v1), the version read: §4.1 (pp. 8–9), Lemmas 4.2–4.6 (pp. 9–10) and Proposition 4.7 with its proof (pp. 10–11). In the journal version: §§3.7–3.8, pp. 29–30; §§4.1–4.6 and Proposition 4.7 with proof, pp. 31–34.
