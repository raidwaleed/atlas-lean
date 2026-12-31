# Theta functions of a given order and their residue basis

Fix $g\ge1$, a Siegel period matrix $\tau$ of size $g$ and an integer $m\ge1$. Put $e(t)=\exp(2\pi i t)$ and use bilinear dot products. Let $T_m$ be the space of entire functions on $\mathbb C^g$ satisfying, for integral vectors $u,v$,

$$f(z+u+\tau v)=e(-m v^t\tau v/2-m v^tz)f(z).$$

This is the section space of $L^m$ for the theta line bundle $L$ giving the standard principal polarization on $A_\tau=\mathbb C^g/(\mathbb Z^g+\tau\mathbb Z^g)$. A basis consists of

$$\theta_{(k/m,0)}(m\tau,mz),\qquad k\in\{0,\ldots,m-1\}^g.$$

Thus $\dim T_m=m^g$. For $m\ge2$ some member of $T_m$ is nonzero at zero.

## Depends on

- [The Siegel upper half space](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/upper-half-space.md)
- [The theta function with characteristic](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/riemann-theta-char.md)
- [Period matrices](../period-matrices.md), for the lattice and its principal polarization.
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)

## Proof depends on

- [Quasi-periodicity of the Riemann theta function](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/riemann-theta-add-int-cast-and-add-mul-v.md)
- [The Riemann theta function is holomorphic in $z$](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/differentiable-riemann-theta.md)
- [Theta function with characteristic as a translate](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/riemann-theta-char-eq-exp-mul-riemann-th.md)
- [Lower bound for half-integral theta constants](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/one-le-half-char-max.md)
- [Absolute convergence with characteristics](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/has-sum-riemann-theta-char.md)
- [The Gaussian factor relating the two theta functions](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/appell-humbert-theta-eq.md)
- [Functional equation in Appell–Humbert coordinates](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/appell-humbert-theta-add-lattice.md)
- [The Riemann form of an invertible sheaf on a complex abelian variety](../../gaudron-r-mond-isogeny-estimate/autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md)
- [The Riemann form is positive definite exactly for ample sheaves](../../gaudron-r-mond-isogeny-estimate/autissier-matrix-lemma-proof/riemann-form-positive-definite-iff-ample.md)
- [$H_\tau$ is positive definite](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/riemann-forms-of-complex-tori/riemann-form-pos.md)
- [The Appell–Humbert form is the Riemann form with its arguments swapped](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/appell-humbert-form-eq-riemann-form.md)
- [GAGA](../../../hodge-theory/complex-analytic-spaces-and-gaga/general-analytic-geometry/gaga.md)
- [Line bundles on abelian varieties](../../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md), item 3, for the section dimension of an ample bundle in terms of the degree of its polarization.
- [Degree of multiplication](../../rigidity-line-bundles-and-duality/isogenies-over-a-field/degree-of-multiplication-by-n.md), applied on the dual variety.
- [Joint eigenvectors with distinct eigenvalue systems](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/commuting-families-and-joint-eigenvectors/exists-eq-of-sum.md), to separate the joint eigenspaces.
- [An independent family of size the dimension spans](../../../../LinearAlgebra/bases-and-dimension/span-eq-top-of-card-eq-finrank.md)
- [Identity principle for analytic functions](../../../../Analysis/complex-analysis/analytic-function-spaces/analytic-continuation-and-monodromy/identity-principle-for-analytic-functions.md), to avoid two proper zero loci at once.

## Expansion

Check multiplier signs and the convention for the Hermitian form. Raise the nowhere vanishing change of trivialization to the $m$th power. The polarization of $L^m$ is $m$ times the principal one. The displayed series use separate frequency residues modulo $m$; distinguish them by translation by $u/m$. For nonvanishing, multiply $m$ translates of theta with shifts summing to zero.

## Sources

- J.-I. Igusa, *Theta Functions*, Grundlehren 194, Springer, 1972, Chapters IV and V, for context on theta constants and equations. The argument here uses translation operators.
