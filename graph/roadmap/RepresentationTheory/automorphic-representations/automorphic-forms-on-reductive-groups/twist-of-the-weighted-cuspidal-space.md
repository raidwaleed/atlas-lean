# Twisting the weighted cuspidal space to a unitary central character

Let $k$ be a number field, $M$ a connected reductive group over $k$, $Z_M$ its centre, and $H_M$, $M(\mathbb{A})^1 = \ker H_M$ and $A_{M,\infty}^+$ as on the page on [adelic points of reductive groups](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/adelic-points-of-reductive-groups.md), so that $A_{M,\infty}^+$ is central in $M(\mathbb{A})$, contained in $Z_M(\mathbb{A})$, and $M(\mathbb{A}) = A_{M,\infty}^+ \times M(\mathbb{A})^1$. Let $\chi$ be a continuous character of $Z_M(k) \backslash Z_M(\mathbb{A})$.

1. There is a unique positive character $\nu$ of $M(\mathbb{A})$, that is, a continuous homomorphism $M(\mathbb{A}) \to \mathbb{R}_{>0}$, that is trivial on $M(\mathbb{A})^1$ and agrees with $\lvert \chi \rvert$ on $Z_M(\mathbb{A})$. The character $\chi_u = \chi \cdot \nu^{-1}$ of $Z_M(\mathbb{A})$ is unitary and trivial on $Z_M(k)$.
2. For a continuous character $\chi'$ of $Z_M(k) \backslash Z_M(\mathbb{A})$, with positive character $\nu'$ as in item 1, let $L^2_0(M(k) \backslash M(\mathbb{A}), \chi')$ be the space of classes of measurable functions $\psi$ on $M(k) \backslash M(\mathbb{A})$ with $\psi(zm) = \chi'(z) \psi(m)$ for $z \in Z_M(\mathbb{A})$, whose constant terms along all proper parabolic subgroups of $M$ over $k$ vanish almost everywhere, and with $\lVert \psi \rVert^2 = \int_{Z_M(\mathbb{A}) M(k) \backslash M(\mathbb{A})} \nu'^{-2} \lvert \psi \rvert^2 < \infty$. Then $\psi \mapsto \nu^{-1} \psi$ is a bijective isometry of $L^2_0(M(k) \backslash M(\mathbb{A}), \chi)$ onto $L^2_0(M(k) \backslash M(\mathbb{A}), \chi_u)$, whose norm has no weight since the positive character of $\chi_u$ is $1$. For the right translations $R(h)\psi(m) = \psi(mh)$, $h \in M(\mathbb{A})$,

    $$\nu^{-1} \, R(h)\psi = \nu(h) \, R(h)\bigl(\nu^{-1} \psi\bigr).$$

## Depends on

- [Adelic points of reductive groups: the norm-one subgroup and maximal compact subgroups](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/adelic-points-of-reductive-groups.md)
- [Automorphic forms, cusp forms and automorphic representations](automorphic-forms-and-automorphic-representations.md), for constant terms along parabolic subgroups

## Proof depends on

- [Siegel sets and reduction theory for adelic groups](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/reduction-theory-for-adelic-groups.md), for the compactness of $Z_M(k) \backslash (Z_M(\mathbb{A}) \cap M(\mathbb{A})^1)$: the compactness criterion applies to the identity component of $Z_M$, a torus with no proper parabolic subgroup, and its finite component group contributes a compact factor

## Expansion

A good expansion checks the statement against the place in Langlands's paper given under Sources, and gives its own page to the existence and uniqueness of $\nu$ in item 1.

## Sources

- R. P. Langlands, "On the notion of an automorphic representation", in *Automorphic forms, representations and L-functions*, Proc. Sympos. Pure Math. 33, Part 1, American Mathematical Society, 1979, 203–207; author's version, p. 4 (not read; unverified), for the weighted space. The statement in this form and its proof are derived here.
