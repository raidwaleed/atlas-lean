/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Covariance of consecutive averages

`MathlibExt.covariance_average_finite_dependence` groups the covariance entries by signed lag.
It gives an exact formula for each window and bounds the error relative to the full lag sum.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped Matrix

namespace MathlibExt

-- The smaller index ranges from zero through l - |h| - 1 along the diagonal j - i = h.
private lemma sum_by_lag (f : ℤ → ℝ) (l : ℕ) (hl : 1 ≤ l) :
    (∑ i ∈ range l, ∑ j ∈ range l, f ((j : ℤ) - i)) / l =
      ∑ h ∈ Ioo (-(l : ℤ)) l, (1 - (h.natAbs : ℝ) / l) * f h := by
  let D := Ioo (-(l : ℤ)) l
  have hreindex : (∑ i ∈ range l, ∑ j ∈ range l, f ((j : ℤ) - i)) =
      ∑ h ∈ D, ∑ _b ∈ range (l - h.natAbs), f h := by
    rw [← sum_product', sum_sigma' (σ := fun _ : ℤ ↦ ℕ) D (fun h ↦ range (l - h.natAbs))
      (fun h _ ↦ f h)]
    refine sum_bij' (fun p _ ↦ ⟨(p.2 : ℤ) - p.1, min p.1 p.2⟩)
      (fun p _ ↦ (p.2 + (-p.1).toNat, p.2 + p.1.toNat)) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨i, j⟩ hij
      simp only [D, mem_product, mem_range, mem_sigma, mem_Ioo] at *
      omega
    · rintro ⟨h, b⟩ hb
      simp only [D, mem_product, mem_range, mem_sigma, mem_Ioo] at *
      omega
    · rintro ⟨i, j⟩ _
      apply Prod.ext <;> dsimp <;> omega
    · rintro ⟨h, b⟩ _
      simp only [Sigma.mk.injEq, heq_eq_eq]
      omega
  rw [hreindex, sum_div]
  refine sum_congr rfl fun h hh ↦ ?_
  have ha : h.natAbs ≤ l := by rw [mem_Ioo] at hh; omega
  have hl' : (l : ℝ) ≠ 0 := by positivity
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub ha]
  field_simp

-- On the fixed support, the loss in weight is |h| / l inside the window and 1 outside it.
private lemma lag_average_bias {M l : ℕ} (f : ℤ → ℝ) (hz : ∀ h : ℤ, M < h.natAbs → f h = 0)
    (hl : 1 ≤ l) :
    |(∑ h ∈ Ioo (-(l : ℤ)) l, (1 - (h.natAbs : ℝ) / l) * f h) -
      ∑ h ∈ Icc (-(M : ℤ)) M, f h| ≤
      1 / (l : ℝ) * ∑ h ∈ Icc (-(M : ℤ)) M, h.natAbs * |f h| := by
  let A := Ioo (-(l : ℤ)) l
  let B := Icc (-(M : ℤ)) M
  let w := fun h : ℤ ↦ (1 - (h.natAbs : ℝ) / l) * f h
  have htrunc : ∑ h ∈ A, w h = ∑ h ∈ B, if h ∈ A then w h else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_comm]
    refine (sum_subset inter_subset_left ?_).symm
    intro h ha hb
    have hm : M < h.natAbs := by simp only [mem_inter, ha, true_and, B, mem_Icc] at hb; omega
    simp [w, hz h hm]
  rw [htrunc, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h _ ↦ ?_)
  have hl' : 0 < (l : ℝ) := by positivity
  by_cases hh : h ∈ A
  · rw [ite_eq_left hh]
    have he : w h - f h = -((h.natAbs : ℝ) / l) * f h := by unfold w; ring
    rw [he, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (h.natAbs : ℝ) / l)]
    exact le_of_eq (by ring)
  · rw [ite_eq_right hh, zero_sub, abs_neg]
    have hn : l ≤ h.natAbs := by simp only [A, mem_Ioo] at hh; omega
    have hge : 1 ≤ (h.natAbs : ℝ) / l := (one_le_div hl').mpr (by exact_mod_cast hn)
    calc
      _ ≤ h.natAbs / (l : ℝ) * |f h| := le_mul_of_one_le_left (abs_nonneg _) hge
      _ = _ := by ring

/-- **Covariance of averages of a stationary M-dependent sequence.** Let `X` be a sequence of
measurable real `n`-vectors on a probability space with finite second moments and common mean
`m`. For every nonnegative integer `t`, assume that the tuple through `t` is independent of the
tuple strictly after `t + M`, where `M` is a natural number. Assume the covariance of `X i`
with `X (i + d)` is `Γ d` for every `i` and every nonnegative lag `d`.

Extend `Γ` to `G` at negative lags by transpose. Then `G (-d) = (Γ d)ᵀ` even at zero, and `G`
vanishes for `|h| > M`. For any starting index `a` and length `l ≥ 1`, the block average `A a l`
has mean `m`. Its covariance times `l` is the sum `C l` of `G h` with weights `1 - |h| / l`
over `|h| < l`. Including the endpoints gives the same sum. For each entry the absolute error
relative to the full sum `L` over `|h| ≤ M` is at most the sum of `|h| * |G h r s|` over that
range divided by `l`. In particular `C l` converges to `L`. -/
public theorem covariance_average_finite_dependence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n M : ℕ} {X : ℕ → Ω → Fin n → ℝ} {m : Fin n → ℝ}
    {Γ : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hX : ∀ i, Measurable (X i) ∧ ∀ r, MemLp (fun ω ↦ X i ω r) 2 μ ∧ (∫ ω, X i ω r ∂μ) = m r)
    (hd : ∀ t : ℕ, IndepFun (fun ω (i : {i : ℕ // i ≤ t}) ↦ X i.1 ω)
      (fun ω (j : {j : ℕ // t + M < j}) ↦ X j.1 ω) μ)
    (hΓ : ∀ i d r s, cov[fun ω ↦ X i ω r, fun ω ↦ X (i + d) ω s; μ] = Γ d r s) :
    let G := fun h : ℤ ↦ if 0 ≤ h then Γ h.natAbs else (Γ h.natAbs)ᵀ
    let C := fun l : ℕ ↦ ∑ h ∈ Ioo (-(l : ℤ)) l, (1 - (h.natAbs : ℝ) / l) • G h
    let L := ∑ h ∈ Icc (-(M : ℤ)) M, G h
    let A := fun (a l : ℕ) (ω : Ω) (r : Fin n) ↦ (∑ i ∈ range l, X (a + i) ω r) / l
    (∀ d : ℕ, G (-(d : ℤ)) = (Γ d)ᵀ) ∧
    (∀ h : ℤ, M < h.natAbs → G h = 0) ∧
    (∀ a l : ℕ, 1 ≤ l →
      (∀ r, (∫ ω, A a l ω r ∂μ) = m r) ∧
      (∀ r s, (l : ℝ) * cov[fun ω ↦ A a l ω r, fun ω ↦ A a l ω s; μ] = C l r s) ∧
      C l = ∑ h ∈ Icc (-(l : ℤ)) l, (1 - (h.natAbs : ℝ) / l) • G h ∧
      ∀ r s, |(C l - L) r s| ≤ 1 / (l : ℝ) * ∑ h ∈ Icc (-(M : ℤ)) M, h.natAbs * |G h r s|) ∧
    Tendsto C atTop (𝓝 L) := by
  intro G C L A
  have hpos (d : ℕ) : G d = Γ d := by simp [G]
  have hneg (d : ℕ) : G (-(d : ℤ)) = (Γ d)ᵀ := by
    rcases d.eq_zero_or_pos with h | h
    · subst d
      ext r s
      simp only [Nat.cast_zero, neg_zero, G, le_refl, ↓reduceIte, Int.natAbs_zero,
        Matrix.transpose_apply, ← hΓ 0 0, add_zero]
      exact covariance_comm _ _
    · simp [G, h.ne']
  have hs (i j : ℕ) (r s : Fin n) :
      cov[fun ω ↦ X i ω r, fun ω ↦ X j ω s; μ] = G ((j : ℤ) - i) r s := by
    rcases le_total i j with hij | hji
    · rw [show (j : ℤ) - i = ↑(j - i) by omega, hpos, ← hΓ i, Nat.add_sub_of_le hij]
    · rw [show (j : ℤ) - i = -(↑(i - j) : ℤ) by omega, hneg, Matrix.transpose_apply,
        ← hΓ j, Nat.add_sub_of_le hji, covariance_comm]
  have hzero (d : ℕ) (hd' : M < d) : Γ d = 0 := by
    ext r s
    have hi : IndepFun (fun ω ↦ X 0 ω r) (fun ω ↦ X d ω s) μ := by
      exact (hd 0).comp ((measurable_pi_apply r).comp (measurable_pi_apply ⟨0, le_rfl⟩))
        ((measurable_pi_apply s).comp (measurable_pi_apply ⟨d, by omega⟩))
    rw [← hΓ 0 d, zero_add]
    exact hi.covariance_eq_zero ((hX 0).2 r).1 ((hX d).2 s).1
  have hz (h : ℤ) (hh : M < h.natAbs) : G h = 0 := by simp [G, hzero _ hh]
  have hb (l : ℕ) (hl : 1 ≤ l) (r s : Fin n) :
      |(C l - L) r s| ≤ 1 / (l : ℝ) * ∑ h ∈ Icc (-(M : ℤ)) M, h.natAbs * |G h r s| := by
    simp only [C, L, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact lag_average_bias (M := M) (fun h ↦ G h r s) (fun h hh ↦ by rw [hz h hh]; rfl) hl
  refine ⟨hneg, hz, fun a l hl ↦ ⟨?_, ?_, ?_, hb l hl⟩, ?_⟩
  · intro r
    have hl' : (l : ℝ) ≠ 0 := by positivity
    simp only [A, integral_div, integral_finsetSum (range l)
      (fun i _ ↦ ((hX (a + i)).2 r).1.integrable (by simp)), fun i ↦ ((hX i).2 r).2,
      sum_const, card_range, nsmul_eq_mul]
    field_simp
  · intro r s
    have hl' : (l : ℝ) ≠ 0 := by positivity
    simp only [A, covariance_fun_div_left, covariance_fun_div_right,
      covariance_fun_sum_fun_sum' (s := range l) (t := range l)
        (fun i _ ↦ ((hX (a + i)).2 r).1) (fun j _ ↦ ((hX (a + j)).2 s).1),
      hs, Nat.cast_add, add_sub_add_left_eq_sub, C, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [mul_div_cancel₀ _ hl']
    exact sum_by_lag (fun h ↦ G h r s) l hl
  · refine sum_subset Ioo_subset_Icc_self ?_
    intro h hh hout
    have he : h.natAbs = l := by rw [mem_Icc] at hh; rw [mem_Ioo] at hout; omega
    rw [he, div_self (by positivity : (l : ℝ) ≠ 0), sub_self, zero_smul]
  · refine tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun s ↦ ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (∑ h ∈ Icc (-(M : ℤ)) M, h.natAbs * |G h r s|))
    filter_upwards [eventually_ge_atTop 1] with l hl
    simpa only [Real.norm_eq_abs, Matrix.sub_apply, one_div, inv_mul_eq_div] using hb l hl r s

end MathlibExt
