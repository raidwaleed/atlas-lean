# Generic competitive exclusion at fixed densities

Let $n > k \ge 0$ be integers. Suppose $n$ consumers interact through $k$ limiting
factors $R \in \mathbb{R}^k$ and have affine per capita growth rates given by
$BR-m$, where $B \in \mathbb{R}^{n \times k}$ and $m \in \mathbb{R}^n$.
At any equilibrium with every consumer density strictly positive, the factor
levels must satisfy

$$
BR=m.
$$

There is a closed set of Lebesgue measure zero in the joint parameter space
$\mathbb{R}^{n \times k} \times \mathbb{R}^n$ outside which this system has no
solution in $\mathbb{R}^k$. Thus for generic $(B,m)$ there is no such equilibrium.
The condition on $R$ is necessary, not a prescription for the dynamics of the factors.

## Depends on

- [Consumer growth through shared limiting factors](limiting-factors-and-consumer-growth.md)

## Proof depends on

- [Nonzero polynomials over nondiscrete fields have Haar-null zero sets](../../../../MeasureTheory/lebesgue-measure/null-sets/zero-sets-of-polynomials/measure-set-of-eval-eq-zero-of-ne-zero.md), with $F=\mathbb R$ on the finite coordinate space $\mathbb R^\iota$, where $\iota=(\{1,\dots,n\}\times\{1,\dots,k\})\sqcup\{1,\dots,n\}$ indexes the entries of $(B,m)$, for the null zero set of the minor $\Delta$. Lebesgue measure on $\mathbb R^\iota$ is an additive Haar measure, and regrouping the coordinates as $\mathbb R^{n\times k}\times\mathbb R^n$ preserves the product Lebesgue measure, so null sets correspond (plain text; Mathlib, `MeasureTheory.isAddHaarMeasure_volume_pi`, `MeasureTheory.volume_measurePreserving_sumPiEquivProdPi`, `MeasureTheory.MeasurePreserving.measure_preimage_equiv`).
- [Zero determinant and nonzero solutions of a homogeneous system](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/zero-determinant-and-nonzero-solutions.md), for $\Delta=0$ when the square matrix has a nonzero kernel vector.
- [The set where two continuous maps into a Hausdorff space agree is closed](../../../../Topology/general-topology/hausdorff-separation/hausdorff-agreement-set-closed.md), for the zero set of $\Delta$, with the evaluation of a polynomial in several variables continuous (plain text; Mathlib, `MvPolynomial.continuous_eval`).
- The minor is the evaluation at the entries of $(B,m)$ of one polynomial in all these variables: by the Leibniz formula the determinant of a square matrix is a polynomial in its entries, and evaluating the matrix of variables at the entries gives the minor, with the variables of the unused rows absent (plain text; Mathlib, `Matrix.det_apply`, `MvPolynomial.eval_X`, `RingHom.map_det`). It is a nonzero polynomial, as the determinant of a square matrix of distinct variables, and it takes the value $\det I=1$ at one point (plain text; Mathlib, `Matrix.det_mvPolynomialX_ne_zero`, `Matrix.det_one`).
- The rows of $[B\mid m]\,v$ for $v=(R,-1)$ are $(BR)_i-m_i$ (plain text; Mathlib, `Matrix.mulVec_eq_sum`), and a product $x_i\,y=0$ with $x_i>0$ forces $y=0$ (plain text; Mathlib, `mul_left_cancel₀`).

## Expansion

- Formalize the statement.

## Sources

Armstrong and McGehee trace the principle to Volterra (1928) on p. 151 and
discuss the assumptions of the early models in Section 1, p. 154. They credit
the hyperplane count to MacArthur and Levins in Section 5, p. 162. The closed
null set formulation is derived here. It concerns existence of an equilibrium,
not the separate question of attraction in Section 5.

- R. A. Armstrong and R. McGehee, Competitive exclusion, Am. Nat. 115 (1980), 151–170, Introduction and Sections 1 and 2. <https://doi.org/10.1086/283553>
- R. MacArthur and R. Levins, Competition, habitat selection, and character displacement in a patchy environment, Proc. Natl. Acad. Sci. USA 51 (1964), 1207–1210. <https://doi.org/10.1073/pnas.51.6.1207>
