# Universal coefficient theorem for singular cohomology

Let $X$ be a topological space, $G$ an abelian group and $n \ge 0$ an integer. Write $H_n(X)$ for the integral singular homology of $X$, with $H_{-1}(X) = 0$, and $H^n(X; G)$ for the singular cohomology of $X$ with coefficients in $G$. For an abelian group $H$ let $\operatorname{Ext}(H, G) = \operatorname{Ext}^1_{\mathbb{Z}}(H, G)$; for every short exact sequence $0 \to F_1 \to F_0 \to H \to 0$ with free abelian groups $F_0$ and $F_1$, it is the cokernel of the restriction map $\operatorname{Hom}(F_0, G) \to \operatorname{Hom}(F_1, G)$.

There is a short exact sequence

$$0 \to \operatorname{Ext}(H_{n-1}(X), G) \to H^n(X; G) \xrightarrow{\ h\ } \operatorname{Hom}(H_n(X), G) \to 0,$$

in which $h$ is the evaluation $h([\varphi])([z]) = \varphi(z)$ of an $n$-cocycle $\varphi$ on an $n$-cycle $z$. The sequence is natural in $X$ for continuous maps. It splits: there is a homomorphism $s : \operatorname{Hom}(H_n(X), G) \to H^n(X; G)$ with $h \circ s = \mathrm{id}$. In particular,

$$H^n(X; G) \cong \operatorname{Hom}(H_n(X), G) \oplus \operatorname{Ext}(H_{n-1}(X), G).$$

## Expansion

Let $C_\bullet$ be the integral singular chain complex, with $C_{-1} = 0$, and let $Z_k$ and $B_k$ be its cycles and boundaries in degree $k$. These are subgroups of free abelian groups, so they are free, and $Z_k$ is a direct summand of $C_k$, because $C_k / Z_k \cong B_{k-1}$ is free. A homomorphism on $H_n(X)$ gives one on $Z_n$, and a projection of $C_n$ onto $Z_n$ extends it to a cocycle; this is the splitting of $h$. A cocycle in the kernel of $h$ vanishes on $Z_n$, so it is $\psi \circ \partial$ for one homomorphism $\psi : B_{n-1} \to G$. It is a coboundary if and only if $\psi$ extends to $C_{n-1}$, which is the same as an extension to $Z_{n-1}$. So the kernel of $h$ is the cokernel of $\operatorname{Hom}(Z_{n-1}, G) \to \operatorname{Hom}(B_{n-1}, G)$, and this is $\operatorname{Ext}(H_{n-1}(X), G)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Spanier for the universal coefficient theorem for cohomology, compare the statement, the naturality and the splitting with it and give the place.

## Depends on

- [Singular cohomology with coefficients in an abelian group](../../singular-cohomology-coefficients.md)
- [Integral singular homology](../../hurewicz-theorem/integral-homology.md)
- [Hom Presentation Cokernel Iso](../../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/ext-from-a-projective-presentation/hom-presentation-cokernel-iso.md), for $\operatorname{Ext}$ as a cokernel
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Abelian group](../../../../../GroupTheory/group-basics/abelian-group.md)
- [Exact pair of maps and exact sequences of groups](../../../../../Algebra/modules/exact-sequence-groups.md)

## Proof depends on

- [Singular chain complex functor](../../singular-chain-complex-functor.md)
- [Submodule of is Principal Ideal Ring](../../../../../RingTheory/modules/submodules-of-projective-modules-over-a-principa/submodule-of-is-principal-ideal-ring.md), for subgroups of free abelian groups
- [Lifting a map from a projective semimodule through a surjection](../../../../../Algebra/modules/finite-presentations-of-modules/projective-lifting.md), for the direct summands
- [Hom Presentation Cokernel Iso naturality](../../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/ext-from-a-projective-presentation/hom-presentation-cokernel-iso-naturality.md)

## Sources

- E. H. Spanier, *Algebraic Topology*, McGraw-Hill, 1966 (not read; unverified).
- P. J. Hilton and U. Stammbach, *A Course in Homological Algebra*, 2nd edition, Graduate Texts in Mathematics 4, Springer-Verlag, 1997 (not read; unverified).
