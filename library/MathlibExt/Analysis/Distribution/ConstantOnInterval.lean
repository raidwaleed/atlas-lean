/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.TemperedDistributionSectionModels
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Tactic.Linarith

/-! # Constant distributions on an open interval -/

open MeasureTheory Set TopologicalSpace
open scoped ContDiff
open MathlibExt.AlgebraicGeometry.TemperedDistributionSectionModels
  (ComplexDistribution ComplexTest)

namespace MathlibExt.Analysis.Distribution

variable {a b : ℝ}

local notation "Ω" => Opens.mk (Ioo a b) isOpen_Ioo

private lemma coe_test_deriv (φ : ComplexTest ℝ Ω) :
    ⇑(TestFunction.lineDerivCLM ℂ (1 : ℝ) φ : ComplexTest ℝ Ω) = deriv φ := by
  funext x
  rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le _ le_top]
  rfl

-- The primitive is zero on both sides of a closed subinterval, including for the zero test.
private lemma exists_test_primitive (hab : a < b) (φ : ComplexTest ℝ Ω)
    (hφ : ∫ x, φ x = 0) :
    ∃ ψ : ComplexTest ℝ Ω, TestFunction.lineDerivCLM ℂ (1 : ℝ) ψ = φ := by
  let F (x : ℝ) := ∫ t in a..x, φ t
  have hF (x : ℝ) : HasDerivAt F (φ x) x :=
    (φ.continuous.integral_hasStrictDerivAt a x).hasDerivAt
  have hd : deriv F = φ := funext fun x ↦ (hF x).deriv
  have hs : ContDiff ℝ ∞ F := contDiff_infty_iff_deriv.mpr
    ⟨fun x ↦ (hF x).differentiableAt, hd.symm ▸ φ.contDiff⟩
  let K := insert ((a + b) / 2) (tsupport φ)
  have hK : IsCompact K := φ.hasCompactSupport.insert _
  have hsub : K ⊆ Ioo a b := insert_subset (by constructor <;> linarith) φ.tsupport_subset
  obtain ⟨l, hl⟩ := hK.exists_isLeast (insert_nonempty _ _)
  obtain ⟨u, hu⟩ := hK.exists_isGreatest (insert_nonempty _ _)
  have hleft := (hsub hl.1).1
  have hright := (hsub hu.1).2
  have hsupport : tsupport F ⊆ Icc l u := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    have hne : (∫ t in a..x, φ t) ≠ 0 := hx
    constructor
    · by_contra! hxl
      have hz : EqOn φ 0 (uIcc a x) := by
        intro t ht
        exact image_eq_zero_of_notMem_tsupport fun h ↦
          (ht.2.trans_lt (max_lt hleft hxl)).not_ge (hl.2 (mem_insert_of_mem _ h))
      exact hne (by rw [intervalIntegral.integral_congr hz]; simp)
    · by_contra! hux
      apply hne
      refine (intervalIntegral.integral_eq_integral_of_support_subset ?_).trans hφ
      intro t ht
      have htK : t ∈ K := mem_insert_of_mem _ (subset_tsupport φ ht)
      exact ⟨(hsub htK).1, (hu.2 htK).trans hux.le⟩
  have hc : HasCompactSupport F := isCompact_Icc.of_isClosed_subset (isClosed_tsupport F) hsupport
  let ψ : ComplexTest ℝ Ω := ⟨F, hs, hc, hsupport.trans (Icc_subset_Ioo hleft hright)⟩
  exact ⟨ψ, DFunLike.coe_injective ((coe_test_deriv ψ).trans hd)⟩

private lemma exists_unit_integral_test (hab : a < b) :
    ∃ θ : ComplexTest ℝ Ω, ∫ x, θ x = 1 := by
  let ρ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 6, (b - a) / 3, by linarith, by linarith⟩
  have hρ : tsupport (ρ.normed volume) ⊆ Ioo a b := by
    rw [ρ.tsupport_normed_eq]
    intro x hx
    change dist x ((a + b) / 2) ≤ (b - a) / 3 at hx
    rw [Real.dist_eq, abs_le] at hx
    constructor <;> linarith [hx.1, hx.2]
  refine ⟨⟨Complex.ofRealCLM ∘ ρ.normed volume,
    Complex.ofRealCLM.contDiff.comp ρ.contDiff_normed,
    ρ.hasCompactSupport_normed.comp_left rfl,
    (tsupport_comp_subset (g := Complex.ofRealCLM) rfl _).trans hρ⟩, ?_⟩
  change (∫ x, (ρ.normed volume x : ℂ)) = 1
  rw [integral_complex_ofReal, ρ.integral_normed, Complex.ofReal_one]

/-- **Constant distributions on an interval.** For real $a < b$, a continuous complex-linear
functional $T$ on smooth compactly supported complex tests on $(a,b)$ vanishes on all test
derivatives if and only if there is a complex constant $c$ such that
$T(\varphi) = c \int_{(a,b)} \varphi(x)\,dx$ for every test $\varphi$. Test derivatives are
taken in the direction $1$. -/
public theorem apply_deriv_eq_zero_iff_exists_const (hab : a < b) (T : ComplexDistribution ℝ Ω) :
    (∀ φ : ComplexTest ℝ Ω, T (TestFunction.lineDerivCLM ℂ (1 : ℝ) φ) = 0) ↔
      ∃ c : ℂ, ∀ φ : ComplexTest ℝ Ω, T φ = c * ∫ x in Ioo a b, φ x := by
  constructor
  · intro hT
    obtain ⟨θ, hθ⟩ := exists_unit_integral_test hab
    refine ⟨T θ, fun φ ↦ ?_⟩
    let m := ∫ x, φ x
    have hz : ∫ x, (φ - m • θ) x = 0 := by
      change (∫ x, φ x - m * θ x) = 0
      rw [integral_sub (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
        ((θ.continuous.integrable_of_hasCompactSupport θ.hasCompactSupport).const_mul m),
        integral_const_mul, hθ, mul_one, sub_self]
    obtain ⟨ψ, hψ⟩ := exists_test_primitive hab _ hz
    have he := hT ψ
    rw [hψ, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at he
    have hm : (∫ x in Ioo a b, φ x) = m :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx ↦ φ.zero_on_compl hx
    rw [hm, mul_comm]
    exact he
  · rintro ⟨c, hc⟩ φ
    have hftc := intervalIntegral.integral_deriv_of_contDiffOn_Icc
      (φ.contDiff.of_le (by decide)).contDiffOn hab.le
    have ha : φ a = 0 := φ.zero_on_compl (show a ∉ Ioo a b by simp)
    have hb : φ b = 0 := φ.zero_on_compl (show b ∉ Ioo a b by simp)
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo, ha, hb, sub_zero]
      at hftc
    rw [hc, coe_test_deriv, hftc, mul_zero]

end MathlibExt.Analysis.Distribution
