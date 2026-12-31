# Decomposition of the cuspidal space with a unitary central character

Let $k$ be a number field, $M$ a connected reductive group over $k$, $Z_M$ its centre, and $H_M$, $M(\mathbb{A})^1 = \ker H_M$ and $A_{M,\infty}^+$ as on the page on [adelic points of reductive groups](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/adelic-points-of-reductive-groups.md), so that $A_{M,\infty}^+$ is central in $M(\mathbb{A})$, contained in $Z_M(\mathbb{A})$, and $M(\mathbb{A}) = A_{M,\infty}^+ \times M(\mathbb{A})^1$. Write $Z_M(\mathbb{A})^1 = Z_M(\mathbb{A}) \cap M(\mathbb{A})^1$ and $C = Z_M(k) \backslash Z_M(\mathbb{A})^1$, a compact abelian group. Let $\chi$ be a unitary continuous character of $Z_M(k) \backslash Z_M(\mathbb{A})$.

Let $L^2_0(M(k) \backslash M(\mathbb{A}), \chi)$ be the space of classes of measurable functions $\psi$ on $M(k) \backslash M(\mathbb{A})$ with $\psi(zm) = \chi(z) \psi(m)$ for $z \in Z_M(\mathbb{A})$, whose constant terms along all proper parabolic subgroups of $M$ over $k$ vanish almost everywhere, and with $\lVert \psi \rVert^2 = \int_{Z_M(\mathbb{A}) M(k) \backslash M(\mathbb{A})} \lvert \psi \rvert^2 < \infty$. Let $R(h)\psi(m) = \psi(mh)$ for $h \in M(\mathbb{A})$. Let $L^2_{\mathrm{cusp}}(M(k) \backslash M(\mathbb{A})^1)$ be the cuspidal subspace of $L^2(M(k) \backslash M(\mathbb{A})^1)$, as on the page on the [discreteness of the cuspidal spectrum](discreteness-of-the-cuspidal-spectrum.md), with right translation by $M(\mathbb{A})^1$.

1. Restriction of functions from $M(\mathbb{A})$ to $M(\mathbb{A})^1$ is a bijection of $L^2_0(M(k) \backslash M(\mathbb{A}), \chi)$ onto the closed subspace of $L^2_{\mathrm{cusp}}(M(k) \backslash M(\mathbb{A})^1)$ on which right translation by each $c \in Z_M(\mathbb{A})^1$ acts as multiplication by $\chi(c)$. It multiplies norms by a positive constant that depends only on the normalizations of the Haar measures, and it carries $R(h)$ to right translation by $h$ for $h \in M(\mathbb{A})^1$. For $a \in A_{M,\infty}^+$, $R(a)$ is multiplication by $\chi(a)$.
2. Hence $L^2_0(M(k) \backslash M(\mathbb{A}), \chi)$ is a Hilbert space on which $R$ is a unitary representation of $M(\mathbb{A})$. It is a Hilbert direct sum of closed irreducible subspaces invariant under all $R(h)$, and each irreducible unitary representation of $M(\mathbb{A})$ is unitarily equivalent to only finitely many of the summands.
3. Two of the summands are equivalent under a bounded invertible intertwining operator if and only if they are unitarily equivalent.

## Depends on

- [Adelic points of reductive groups: the norm-one subgroup and maximal compact subgroups](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/adelic-points-of-reductive-groups.md)
- [Automorphic forms, cusp forms and automorphic representations](automorphic-forms-and-automorphic-representations.md), for constant terms along parabolic subgroups
- [Discreteness of the cuspidal spectrum](discreteness-of-the-cuspidal-spectrum.md), for the cuspidal subspace $L^2_{\mathrm{cusp}}(M(k) \backslash M(\mathbb{A})^1)$
- [Unitary representations of locally compact groups and representations of compact groups](../../lie-and-topological-representations/unitary-representations-and-representations-of-compact-groups.md), for unitary and irreducible representations

## Proof depends on

- [Discreteness of the cuspidal spectrum](discreteness-of-the-cuspidal-spectrum.md), for the decomposition of $L^2_{\mathrm{cusp}}(M(k) \backslash M(\mathbb{A})^1)$ under $M(\mathbb{A})^1$
- [Siegel sets and reduction theory for adelic groups](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/reduction-theory-for-adelic-groups.md), for the compactness of $C$: the compactness criterion applies to the identity component of $Z_M$, a torus with no proper parabolic subgroup, and its finite component group contributes a compact factor
- [Integration over quotients of locally compact groups](../../../MeasureTheory/haar-measure/integration-over-quotients-of-locally-compact-groups.md), for the comparison of the integrals over $Z_M(\mathbb{A}) M(k) \backslash M(\mathbb{A})$ and $M(k) \backslash M(\mathbb{A})^1$
- [Bounded commutants and intertwiners of irreducible unitary representations](../../lie-and-topological-representations/bounded-commutants-and-intertwiners-of-irreducible-unitary-representations.md), for Schur's lemma for unitary representations

## Expansion

A good expansion checks the statement against the place in Langlands's paper given under Sources, and gives item 1 a page of its own.

## Sources

- R. P. Langlands, "On the notion of an automorphic representation", in *Automorphic forms, representations and L-functions*, Proc. Sympos. Pure Math. 33, Part 1, American Mathematical Society, 1979, 203–207; author's version, p. 4 (not read; unverified), for the decomposition into irreducible invariant subspaces. The statement in this form and its proof are derived here.
