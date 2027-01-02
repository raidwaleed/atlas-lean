/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.HellingerDistance
public import Mathlib.Probability.Distributions.Gaussian.Real
import MathlibExt.InformationTheory.GaussianAffinityFormula

/-!
# The Hellinger distance between Gaussian laws of the same variance

For real numbers $a$, $b$ and a variance $v > 0$, the Hellinger distance between the Gaussian laws
$N(a, v)$ and $N(b, v)$ on $\mathbb R$ satisfies the identities below, where
$d_{\mathrm{Hell}}(\mu, \nu)^2 = \frac12 \int (\sqrt{d\mu/d\zeta} - \sqrt{d\nu/d\zeta})^2\, d\zeta$
for any $\sigma$-finite measure $\zeta$ dominating both:

$$d_{\mathrm{Hell}}(N(a, v), N(b, v))^2 = 1 - e^{-(a - b)^2 / (8 v)}, \qquad
  2\, d_{\mathrm{Hell}}^2 \le \frac{(a - b)^2}{4 v}.$$

The geometric mean $\sqrt{f_a f_b}$ of the two densities is $e^{-(a - b)^2/(8 v)}$ times the
Gaussian density at the midpoint $(a + b)/2$, so $\int \sqrt{f_a f_b} = e^{-(a - b)^2/(8 v)}$, and
$\frac12 \int (\sqrt{f_a} - \sqrt{f_b})^2 = 1 - \int \sqrt{f_a f_b}$. The bound follows from
$1 - e^{-x} \le x$. The squared distance $2\, d_{\mathrm{Hell}}^2$ is the one written $D_H^2$ in
decision making with structured observations; with the Kullback–Leibler divergence
$(a - b)^2/(2 v)$, the bound improves $D_H^2 \le D_{\mathrm{KL}}$ by a factor $2$ for these laws.

The image of two finite measures under a measurable embedding keeps their Hellinger distance
(`hellingerDist_map`), so the same values hold for the laws of a Gaussian reward paired with a fixed
observation.

* `hellingerDist_map`: invariance under a measurable embedding.
* `hellingerDist_gaussianReal_sq`, `two_mul_hellingerDist_sq_gaussianReal_le`: the value and the
  bound.

## References

* D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive decision
  making*, lecture notes, arXiv:2312.16730v2, Section 8.5 (Example 7.4, continued), for the use of
  $D_H^2 \le D_{\mathrm{KL}}$ between Gaussian rewards; the values here are derived.
-/

@[expose] public section

namespace MathlibExt.Probability.HellingerDistance

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-- **For measurable spaces $\alpha$, $\beta$, a measurable embedding $f : \alpha \to \beta$ and
finite measures $\mu$, $\nu$ on $\alpha$, the images $f_*\mu$ and $f_*\nu$ have the Hellinger
distance of $\mu$ and $\nu$.** Here
$d_{\mathrm{Hell}}(\mu, \nu)^2 = \frac12 \int (\sqrt{d\mu/d\zeta} - \sqrt{d\nu/d\zeta})^2\, d\zeta$,
with $\zeta$ any $\sigma$-finite measure dominating both.

Source: derived here. -/
theorem hellingerDist_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f : α → β}
    (hf : MeasurableEmbedding f) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hellingerDist (μ.map f) (ν.map f) = hellingerDist μ ν := by
  unfold hellingerDist
  rw [← Measure.map_add _ _ hf.measurable, hf.integral_map]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [hf.rnDeriv_map μ (μ + ν), hf.rnDeriv_map ν (μ + ν)] with x h1 h2
  rw [h1, h2]

-- The equal-variance case of the public Gaussian affinity formula gives this integral.
private lemma integral_sqrt_sub_sq_gaussianPDFReal (a b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, (√(gaussianPDFReal a v x) - √(gaussianPDFReal b v x)) ^ 2 =
      2 - 2 * rexp (-(a - b) ^ 2 / (8 * v)) := by
  have hvpos : 0 < v := pos_iff_ne_zero.2 hv
  have h := (InformationTheory.gaussian_affinity_formula a b v v hvpos hvpos).2.2
  have hB : √(2 * √((v : ℝ) * v) / (v + v)) * rexp (-(a - b) ^ 2 / (4 * (v + v))) =
      rexp (-(a - b) ^ 2 / (8 * v)) := by
    rw [Real.sqrt_mul_self (by positivity),
      show (2 * (v : ℝ) / (v + v)) = 1 by field_simp; ring,
      Real.sqrt_one, one_mul]
    congr 1
    ring
  rw [hB] at h
  exact h

/-- **For real numbers $a$, $b$ and a variance $v > 0$, the squared Hellinger distance between the
Gaussian laws $N(a, v)$ and $N(b, v)$ is $1 - e^{-(a - b)^2/(8 v)}$.** Here
$d_{\mathrm{Hell}}(\mu, \nu)^2 = \frac12 \int (\sqrt{d\mu/d\zeta} - \sqrt{d\nu/d\zeta})^2\, d\zeta$,
with $\zeta$ any $\sigma$-finite measure dominating both.

Source: derived here. -/
theorem hellingerDist_gaussianReal_sq (a b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    hellingerDist (gaussianReal a v) (gaussianReal b v) ^ 2 =
      1 - rexp (-(a - b) ^ 2 / (8 * v)) := by
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    hellingerDist_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_ne_top) (ae_of_all _ fun _ => gaussianPDF_ne_top)]
  simp_rw [toReal_gaussianPDF]
  rw [integral_sqrt_sub_sq_gaussianPDFReal a b hv, Real.sq_sqrt]
  · ring
  · have : rexp (-(a - b) ^ 2 / (8 * v)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : (0 : ℝ) < v := by positivity
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (a - b)]) (by positivity)
    nlinarith

/-- **For real numbers $a$, $b$ and a variance $v > 0$, twice the squared Hellinger distance between
the Gaussian laws $N(a, v)$ and $N(b, v)$ is at most $(a - b)^2/(4 v)$.** Here
$d_{\mathrm{Hell}}(\mu, \nu)^2 = \frac12 \int (\sqrt{d\mu/d\zeta} - \sqrt{d\nu/d\zeta})^2\, d\zeta$,
with $\zeta$ any $\sigma$-finite measure dominating both; twice its square is the squared Hellinger
distance $D_H^2$ of decision making with structured observations.

Source: derived here; D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and
interactive decision making*, lecture notes, arXiv:2312.16730v2, Section 8.5, use
$D_H^2 \le D_{\mathrm{KL}} = (a - b)^2/2$ for $v = 1$. -/
theorem two_mul_hellingerDist_sq_gaussianReal_le (a b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    2 * hellingerDist (gaussianReal a v) (gaussianReal b v) ^ 2 ≤ (a - b) ^ 2 / (4 * v) := by
  rw [hellingerDist_gaussianReal_sq a b hv]
  have h := Real.add_one_le_exp (-(a - b) ^ 2 / (8 * v))
  have : (0 : ℝ) < v := by positivity
  have e : (a - b) ^ 2 / (4 * v) = 2 * ((a - b) ^ 2 / (8 * v)) := by field_simp; ring
  rw [e, neg_div] at *
  linarith

end MathlibExt.Probability.HellingerDistance
