# Dimension of the spaces of Siegel modular forms for the full Siegel modular group

Let $g \ge 1$ and let $k$ be an integer. Let $\mathfrak{H}_g$ be the Siegel upper half-space, the set of symmetric complex $g \times g$ matrices $Z$ with positive definite imaginary part. Let $M_k(\operatorname{Sp}_{2g}(\mathbb{Z}))$ be the complex vector space of the holomorphic functions $f \colon \mathfrak{H}_g \to \mathbb{C}$ such that

- $f\bigl( (AZ + B)(CZ + D)^{-1} \bigr) = \det(CZ + D)^k f(Z)$ for all $\begin{pmatrix} A & B \\ C & D \end{pmatrix} \in \operatorname{Sp}_{2g}(\mathbb{Z})$ with $g \times g$ blocks, and
- $f$ is bounded on $\{Z : \operatorname{Im} Z - \varepsilon 1_g \text{ positive semidefinite}\}$ for every $\varepsilon > 0$.

Then $M_k(\operatorname{Sp}_{2g}(\mathbb{Z}))$ has finite dimension.

## Expansion

By induction on $g$ and Siegel's operator, whose kernel is the space of cusp forms, it is enough to consider cusp forms. For a cusp form $f \ne 0$ the function $(\det \operatorname{Im} Z)^{k/2} |f(Z)|$ is invariant under the group and takes its largest value at a point $Z_0$ of Siegel's fundamental domain, where the imaginary part is bounded below by a multiple of $1_g$ that depends only on $g$. The function $w \mapsto f(Z_0 + w 1_g)$ is a power series in $q = e^{2 \pi i w}$, and its coefficients are sums of the Fourier terms of $f$ over the matrices $T$ of given trace. If all Fourier coefficients of $f$ with trace less than $N$ are $0$, the maximum principle, applied to this series divided by $q^N$, contradicts the choice of $Z_0$ when $N$ is large in terms of $g$ and $k$. So a cusp form is determined by finitely many Fourier coefficients. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Klingen's book for the theorem that the spaces of Siegel modular forms have finite dimension, compare the statement and the definition of a modular form with it and give the place.

## Depends on

- [The Siegel upper half space](../../modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/upper-half-space.md)
- [The integral symplectic group](../../modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/sp.md)

## Proof depends on

- [Siegel's operator and cusp forms for the full Siegel modular group](siegel-phi-operator.md)
- [Siegel's reduction theorem](../../../../AlgebraicGeometry/abelian-varieties/theta-height/siegel-reduction-theorem.md)
- [The determinant of `Im(γ · τ)`](../../modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/det-map-im-smul.md)
- [First minimum of the imaginary part on Siegel's fundamental domain](../../../../AlgebraicGeometry/abelian-varieties/gaudron-r-mond-isogeny-estimate/autissier-matrix-lemma-proof/first-minimum-on-siegel-s-fundamental-domain.md)
- [Comparison of a reduced form with its diagonal](../../../../LinearAlgebra/positive-definite-matrices/inv-mul-sum-diag-mul-sq-le.md)
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../../../Analysis/complex-analysis/cauchy-theory/maximum-modulus-principle.md)

## Related topics

- [Modular forms on an arithmetic subgroup form a finite-dimensional space](../../modular-forms/modular-group-slash-action-and-q-expansions/spaces-of-modular-forms-on-arithmetic-subgroups/finite-dimensional-of-is-arithmetic.md)

## Sources

- H. Klingen, *Introductory Lectures on Siegel Modular Forms*, Cambridge Studies in Advanced Mathematics 20, Cambridge University Press, 1990 (not read; unverified).
- E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften 254, Springer, 1983 (not read; unverified).
