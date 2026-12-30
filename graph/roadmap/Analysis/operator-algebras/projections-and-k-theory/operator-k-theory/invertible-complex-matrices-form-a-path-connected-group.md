# The invertible complex matrices of a fixed size form a path-connected set

Let $N\ge1$ and let $\mathrm{GL}_N(\mathbb C)$ be the set of invertible complex $N\times N$ matrices, with the topology of any norm on $M_N(\mathbb C)$.

**Lemma.** For every $g\in\mathrm{GL}_N(\mathbb C)$ there is a continuous path $\gamma:[0,1]\to\mathrm{GL}_N(\mathbb C)$ with $\gamma(0)=1$ and $\gamma(1)=g$. In particular $\mathrm{GL}_N(\mathbb C)$ is path-connected.

## Proof depends on

- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for $p(z)=\det\bigl((1-z)\,1+z\,g\bigr)$ as a polynomial in $z$ with $p(0)=1$ and $p(1)=\det g$.
- A nonzero complex polynomial has finitely many roots (plain text; Mathlib, `Polynomial.finite_setOfPred_isRoot`), the complement of a countable set in $\mathbb C$ is path-connected since $\mathbb C$ has real dimension two (plain text; Mathlib, `Set.Countable.isPathConnected_compl_of_one_lt_rank`, `Complex.finrank_real_complex`), $\det 1=1$ (plain text; Mathlib, `Matrix.det_one`), a square matrix over a field is invertible exactly when its determinant is nonzero (plain text; Mathlib, `Matrix.isUnit_iff_isUnit_det`), and the affine map $z\mapsto(1-z)\,1+z\,g$ is continuous into $M_N(\mathbb C)$ as an affine map between finite-dimensional spaces (plain text; Mathlib, `AffineMap.continuous_of_finiteDimensional`), so that its composite with the path $z(t)$ is a continuous path into the invertible matrices (plain text; Mathlib, `Continuous.subtype_mk`).

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
