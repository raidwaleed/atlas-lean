/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Function.LpOrderIntervalSplitting
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-!
# Order intervals for real functionals on `L^p`

On the nonnegative cone, the supremum and the negated infimum of a bounded functional on
`[0, f]` are additive and positively homogeneous. Their difference is the original functional.
-/

namespace MeasureTheory.Lp

open Set
open scoped ENNReal Pointwise

variable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable (L : Lp ℝ p μ →L[ℝ] ℝ) {f h : Lp ℝ p μ} {t : ℝ}

private theorem interval_lub (hf : 0 ≤ f) :
    IsLUB (L '' Icc 0 f) (sSup (L '' Icc 0 f)) ∧
      sSup (L '' Icc 0 f) ∈ Icc 0 (‖L‖ * ‖f‖) := by
  have hzero : (0 : ℝ) ∈ L '' Icc 0 f := ⟨0, ⟨le_rfl, hf⟩, map_zero L⟩
  have hb : ‖L‖ * ‖f‖ ∈ upperBounds (L '' Icc 0 f) := by
    rintro _ ⟨g, ⟨hg, hgf⟩, rfl⟩
    have hnorm : ‖g‖ ≤ ‖f‖ :=
      norm_le_norm_of_abs_le_abs (by rwa [abs_of_nonneg hg, abs_of_nonneg hf])
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using L.le_opNorm_of_le hnorm)
  have hs := isLUB_csSup ⟨_, hzero⟩ ⟨_, hb⟩
  exact ⟨hs, hs.1 hzero, hs.2 hb⟩

private theorem intervalSup_smul (hf : 0 ≤ f) (ht : 0 ≤ t) :
    sSup (L '' Icc 0 (t • f)) = t * sSup (L '' Icc 0 f) := by
  have him : (fun x => t • x) '' Icc 0 f = Icc 0 (t • f) := by
    rcases ht.eq_or_lt with rfl | ht
    · simpa only [zero_smul, Icc_self] using (nonempty_Icc.mpr hf).image_const (0 : Lp ℝ p μ)
    · let _ : PosSMulMono ℝ (Lp ℝ p μ) := by
        apply PosSMulMono.of_smul_nonneg
        intro r hr g hg
        apply (coeFn_nonneg _).mp
        filter_upwards [coeFn_smul r g, (coeFn_nonneg g).mpr hg] with x hx hxg
        rw [hx]
        exact mul_nonneg hr hxg
      simpa only [OrderIso.smulRight_apply, smul_zero] using (OrderIso.smulRight ht).image_Icc 0 f
  have hs := IsLUB.mul_left ht (interval_lub L hf).1
  rw [← him, image_image]
  simp only [map_smul, smul_eq_mul]
  rw [image_image] at hs
  exact hs.csSup_eq ((nonempty_Icc.mpr hf).image _)

private theorem intervalSup_add (hf : 0 ≤ f) (hh : 0 ≤ h) :
    sSup (L '' Icc 0 (f + h)) = sSup (L '' Icc 0 f) + sSup (L '' Icc 0 h) := by
  have hI : Icc 0 f + Icc 0 h = Icc 0 (f + h) := by
    refine Subset.antisymm (by simpa only [zero_add] using Icc_add_Icc_subset 0 f 0 h) ?_
    intro g hg
    obtain ⟨he, h₁, h₂, h₃, h₄⟩ := inf_sub_split_of_le_add hf hh hg.1 hg.2
    exact mem_add.mpr ⟨_, ⟨h₁, h₂⟩, _, ⟨h₃, h₄⟩, he.symm⟩
  apply (interval_lub L (add_nonneg hf hh)).1.unique
  rw [← hI, image_add]
  exact (interval_lub L hf).1.add (interval_lub L hh).1

private theorem intervalSup_sub (hf : 0 ≤ f) :
    L f = sSup (L '' Icc 0 f) - sSup ((-L) '' Icc 0 f) := by
  have he : {L f} + (-L) '' Icc 0 f = L '' Icc 0 f := by
    calc
      _ = L '' ((fun g => f - g) '' Icc 0 f) := by
        simp only [singleton_add, image_image, neg_apply, map_sub, ← sub_eq_add_neg]
      _ = _ := by rw [image_const_sub_Icc, sub_self, sub_zero]
  have hs := (isLUB_singleton (a := L f)).add (interval_lub (-L) hf).1
  rw [he] at hs
  exact eq_sub_iff_add_eq.mpr (hs.unique (interval_lub L hf).1)

/-- **Order-interval bounds and additivity for a real $L^p$ functional.** Let `L` be a bounded
real linear functional on real $L^p$ over $\mathbb R^n$. For nonnegative `f` let `P f` and `N f`
be the supremum and the negative of the infimum of `L` on the almost-everywhere order interval
`[0, f]`. On the nonnegative cone both maps are additive, homogeneous for nonnegative scalars
and take values between zero and `‖L‖ * ‖f‖`. Their difference is `L` there.

The result for a positive Radon measure and $1 \le p < \infty$ extends here to any Borel
measure on this space and $1 \le p \le \infty$.

Source: [Juha Kinnunen, *Real Analysis* (§5.1, Theorem 5.2, p. 115, and proof, step (11),
pp. 120–122, especially p. 121)][kinnunen2026real] (not read; unverified). The ATLAS page notes
that the source leaves the negative-part bound as an exercise. -/
public theorem orderInterval_functional_parts (hf : 0 ≤ f) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    let P := fun x => sSup (L '' Icc 0 x)
    let N := fun x => -sInf (L '' Icc 0 x)
    L f = P f - N f ∧ ∀ A ∈ ({P, N} : Set (Lp ℝ p μ → ℝ)),
      0 ≤ A f ∧ A f ≤ ‖L‖ * ‖f‖ ∧ A (f + h) = A f + A h ∧ A (t • f) = t * A f := by
  have hneg (x : Lp ℝ p μ) : -sInf (L '' Icc 0 x) = sSup ((-L) '' Icc 0 x) := by
    rw [← Real.sSup_neg, ← image_neg_eq_neg, image_image]
    rfl
  dsimp only
  rw [hneg f, funext hneg]
  refine ⟨intervalSup_sub L hf, ?_⟩
  intro A hA
  simp only [mem_insert_iff, mem_singleton_iff] at hA
  rcases hA with rfl | rfl
  · exact ⟨(interval_lub L hf).2.1, (interval_lub L hf).2.2,
      intervalSup_add L hf hh, intervalSup_smul L hf ht⟩
  · have hb := (interval_lub (-L) hf).2
    rw [_root_.norm_neg L] at hb
    exact ⟨hb.1, hb.2, intervalSup_add (-L) hf hh, intervalSup_smul (-L) hf ht⟩

/-- **Order-interval bounds and additivity for a real $L^p$ functional.** Let `μ` be a positive
Radon measure on $\mathbb R^n$ and $1 \le p < \infty$. For a bounded real linear functional `L`
on real $L^p$, let `P f` and `N f` be its supremum and negated infimum on the almost-everywhere
order interval `[0, f]`. On the nonnegative cone both maps are additive, homogeneous for
nonnegative scalars and bounded between zero and `‖L‖ * ‖f‖`, with difference `L`.

Regularity and finiteness of the exponent specify the setting of the statement. The general
order-interval result does not require these two restrictions.

Source: [Juha Kinnunen, *Real Analysis* (§5.1, Theorem 5.2, p. 115, and proof, step (11),
pp. 120–122, especially p. 121)][kinnunen2026real] (not read; unverified). The negative-part
bound is an exercise there according to the ATLAS page. -/
public theorem orderInterval_functional_parts_of_regular (_hμ : Measure.Regular μ) (_hp : p < ∞)
    (hf : 0 ≤ f) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    let P := fun x => sSup (L '' Icc 0 x)
    let N := fun x => -sInf (L '' Icc 0 x)
    L f = P f - N f ∧ ∀ A ∈ ({P, N} : Set (Lp ℝ p μ → ℝ)),
      0 ≤ A f ∧ A f ≤ ‖L‖ * ‖f‖ ∧ A (f + h) = A f + A h ∧ A (t • f) = t * A f :=
  orderInterval_functional_parts L hf hh ht

end MeasureTheory.Lp
