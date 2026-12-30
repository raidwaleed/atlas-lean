/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.PoissonKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Poisson sampling model of single-cell counts

An experiment sequences $n_{\mathrm{cells}}$ cells at depth $n_{\mathrm{reads}}$ and measures $G$
genes. Cell $c$ has a relative expression vector $X_c$ in the probability simplex of
$\mathbb{R}^G$, written here as the subtype `{x : Fin G → ℝ // (∀ g, 0 ≤ x g) ∧ ∑ g, x g = 1}`,
and a size factor $\gamma_c$; the counts are indexed by pairs $(c, g)$.

* `Domains.Biology.Omics.SingleCellPoissonSampling.budget`: the sequencing budget
  $B = n_{\mathrm{cells}}\, n_{\mathrm{reads}}$.
* `Domains.Biology.Omics.SingleCellPoissonSampling.samplingLaw`: the joint law of the expression
  vectors and the count matrix in the Poisson sampling model.
* `Domains.Biology.Omics.SingleCellPoissonSampling.marginalLaw`: the marginal law $P_{X_g}$ of
  one gene's relative expression.
* `Domains.Biology.Omics.SingleCellPoissonSampling.moment`: the moments $M_{k,g}$.
* `Domains.Biology.Omics.SingleCellPoissonSampling.pairMoment`: the first pairwise moment
  $M_{11,g_1 g_2}$.

The independent Poisson counts use `ProbabilityTheory.piPoissonKernel`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Domains.Biology.Omics.SingleCellPoissonSampling

/-- **Sequencing budget.** An experiment that sequences $n_{\mathrm{cells}}$ cells at depth
$n_{\mathrm{reads}}$, the expected number of reads per cell, has the sequencing budget

$$B = n_{\mathrm{cells}}\, n_{\mathrm{reads}}.$$

The page takes $n_{\mathrm{cells}} \ge 1$ and $n_{\mathrm{reads}} > 0$; the definition also allows
$n_{\mathrm{cells}} = 0$ and $n_{\mathrm{reads}} = 0$.

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`statistical-models-of-genomic-data/zinb-wave-factor-model-for-single-cell-counts/`
`sequencing-budget-allocation-in-single-cell-rna-seq/`
`poisson-sampling-model-of-single-cell-counts.md`, which credits [M. J. Zhang, V. Ntranos and
D. Tse, *Determining sequencing depth in a single-cell RNA-seq experiment* (Results, Eq. (2), and
Supplementary Information, Supplementary Note 1, Sections 1.1 and 1.2, Eqs. (4) to (6), pp. 24
to 25, Supplementary Note 2, Eq. (8), p. 26, and Supplementary Note 5, Section 5.1, Eq. (45),
p. 34)][zhang2020sequencing] (not read; unverified). -/
def budget (nCells : ℕ) (nReads : ℝ≥0) : ℝ≥0 :=
  nCells * nReads

/-- **Poisson sampling model of single-cell counts.** An experiment sequences $n_{\mathrm{cells}}$
cells at depth $n_{\mathrm{reads}}$ and measures $G$ genes. Cell $c$ has a relative expression
vector $X_c$ in the probability simplex $\{x \in \mathbb{R}^G : x_g \ge 0,\ \sum_g x_g = 1\}$ and
a size factor $\gamma_c$. Given a law $P_X$ on the simplex, the Poisson sampling model is the
joint law of $(X_1, \dots, X_{n_{\mathrm{cells}}})$ and of the count matrix $Y = (Y_{cg})$, indexed
by pairs $(c, g)$, in which $X_1, \dots, X_{n_{\mathrm{cells}}}$ are independent with law $P_X$
and, given them, the counts $Y_{cg}$ are independent, with $Y_{cg}$ Poisson of mean
$\gamma_c\, n_{\mathrm{reads}}\, X_{cg}$. It is the product law $P_X^{\otimes n_{\mathrm{cells}}}$
composed with the kernel of these independent Poisson counts. The size factors and the depth are
fixed, as on the page.

The page takes $n_{\mathrm{cells}} \ge 1$, $\gamma_c > 0$ and $n_{\mathrm{reads}} > 0$; the
definition also allows no cells, zero size factors and zero depth. The page's $G \ge 1$ is
automatic: the simplex is empty when $G = 0$ and then carries no probability measure.

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`statistical-models-of-genomic-data/zinb-wave-factor-model-for-single-cell-counts/`
`sequencing-budget-allocation-in-single-cell-rna-seq/`
`poisson-sampling-model-of-single-cell-counts.md`, which credits [M. J. Zhang, V. Ntranos and
D. Tse, *Determining sequencing depth in a single-cell RNA-seq experiment* (Results, Eq. (2), and
Supplementary Information, Supplementary Note 1, Sections 1.1 and 1.2, Eqs. (4) to (6), pp. 24
to 25, Supplementary Note 2, Eq. (8), p. 26, and Supplementary Note 5, Section 5.1, Eq. (45),
p. 34)][zhang2020sequencing] (not read; unverified). -/
noncomputable def samplingLaw {nCells G : ℕ}
    (P : ProbabilityMeasure {x : Fin G → ℝ // (∀ g, 0 ≤ x g) ∧ ∑ g, x g = 1})
    (γ : Fin nCells → ℝ≥0) (nReads : ℝ≥0) :
    Measure ((Fin nCells → {x : Fin G → ℝ // (∀ g, 0 ≤ x g) ∧ ∑ g, x g = 1}) ×
      (Fin nCells × Fin G → ℕ)) :=
  (Measure.pi fun _ => (P : Measure _)) ⊗ₘ (piPoissonKernel (Fin nCells × Fin G)).comap
    (fun X cg => γ cg.1 * nReads * ⟨(X cg.1).1 cg.2, (X cg.1).2.1 cg.2⟩)
    (by
      refine Measurable.of_eval fun cg => (measurable_const.mul measurable_const).mul ?_
      refine Measurable.subtype_mk ?_
      exact (measurable_pi_apply cg.2).comp
        (measurable_subtype_coe.comp (measurable_pi_apply cg.1)))

/-- **Marginal law of a gene's relative expression.** For a law $P_X$ on the probability simplex
$\{x \in \mathbb{R}^G : x_g \ge 0,\ \sum_g x_g = 1\}$ and a gene $g$, the marginal law $P_{X_g}$
is the law of the coordinate $X_{cg}$ of a relative expression vector $X_c$ with law $P_X$: the
image of $P_X$ under $x \mapsto x_g$, a measure on $\mathbb{R}$.

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`statistical-models-of-genomic-data/zinb-wave-factor-model-for-single-cell-counts/`
`sequencing-budget-allocation-in-single-cell-rna-seq/`
`poisson-sampling-model-of-single-cell-counts.md`, which credits [M. J. Zhang, V. Ntranos and
D. Tse, *Determining sequencing depth in a single-cell RNA-seq experiment* (Results, Eq. (2), and
Supplementary Information, Supplementary Note 1, Sections 1.1 and 1.2, Eqs. (4) to (6), pp. 24
to 25, Supplementary Note 2, Eq. (8), p. 26, and Supplementary Note 5, Section 5.1, Eq. (45),
p. 34)][zhang2020sequencing] (not read; unverified). -/
noncomputable def marginalLaw {G : ℕ}
    (P : ProbabilityMeasure {x : Fin G → ℝ // (∀ g, 0 ≤ x g) ∧ ∑ g, x g = 1}) (g : Fin G) :
    Measure ℝ :=
  P.toMeasure.map fun x => x.1 g

/-- **Moments of a gene's relative expression.** For a law $P_X$ on the probability simplex of
$\mathbb{R}^G$, a gene $g$ and an integer $k$, the $k$-th moment of the marginal law $P_{X_g}$ is

$$M_{k,g} = \int y^k \, dP_{X_g}(y) = \mathbb{E}\bigl[X_{cg}^k\bigr].$$

The page takes $k \ge 1$; the definition also allows $k = 0$.

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`statistical-models-of-genomic-data/zinb-wave-factor-model-for-single-cell-counts/`
`sequencing-budget-allocation-in-single-cell-rna-seq/`
`poisson-sampling-model-of-single-cell-counts.md`, which credits [M. J. Zhang, V. Ntranos and
D. Tse, *Determining sequencing depth in a single-cell RNA-seq experiment* (Results, Eq. (2), and
Supplementary Information, Supplementary Note 1, Sections 1.1 and 1.2, Eqs. (4) to (6), pp. 24
to 25, Supplementary Note 2, Eq. (8), p. 26, and Supplementary Note 5, Section 5.1, Eq. (45),
p. 34)][zhang2020sequencing] (not read; unverified). -/
noncomputable def moment {G : ℕ}
    (P : ProbabilityMeasure {x : Fin G → ℝ // (∀ g, 0 ≤ x g) ∧ ∑ g, x g = 1}) (k : ℕ)
    (g : Fin G) : ℝ :=
  ∫ y, y ^ k ∂marginalLaw P g

/-- **First pairwise moment of two genes.** For a law $P_X$ on the probability simplex of
$\mathbb{R}^G$ and genes $g_1$, $g_2$, the first pairwise moment is

$$M_{11,g_1 g_2} = \int x_{g_1} x_{g_2}\, dP_X(x) = \mathbb{E}\bigl[X_{cg_1} X_{cg_2}\bigr].$$

The page takes $G \ge 2$ and $g_1 \ne g_2$; the definition also allows $g_1 = g_2$, and so
$G = 1$.

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`statistical-models-of-genomic-data/zinb-wave-factor-model-for-single-cell-counts/`
`sequencing-budget-allocation-in-single-cell-rna-seq/`
`poisson-sampling-model-of-single-cell-counts.md`, which credits [M. J. Zhang, V. Ntranos and
D. Tse, *Determining sequencing depth in a single-cell RNA-seq experiment* (Results, Eq. (2), and
Supplementary Information, Supplementary Note 1, Sections 1.1 and 1.2, Eqs. (4) to (6), pp. 24
to 25, Supplementary Note 2, Eq. (8), p. 26, and Supplementary Note 5, Section 5.1, Eq. (45),
p. 34)][zhang2020sequencing] (not read; unverified). -/
noncomputable def pairMoment {G : ℕ}
    (P : ProbabilityMeasure {x : Fin G → ℝ // (∀ g, 0 ≤ x g) ∧ ∑ g, x g = 1}) (g₁ g₂ : Fin G) :
    ℝ :=
  ∫ x, x.1 g₁ * x.1 g₂ ∂P.toMeasure

end Domains.Biology.Omics.SingleCellPoissonSampling
