/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Breit–Rabi energies for electronic spin one-half -/

open Matrix Filter Topology
open scoped Kronecker

namespace WantedExt.Physics

section Helpers

/-- Block index `l ∈ Fin (n + 2)` of a product basis state `(i, a) ∈ Fin (n + 1) × Fin 2`. -/
private def blockIdx {n : ℕ} (p : Fin (n + 1) × Fin 2) : Fin (n + 2) :=
  if p.2 = 0 then p.1.succ else p.1.castSucc

private lemma blockIdx_zero {n : ℕ} (i : Fin (n + 1)) :
    blockIdx (i, (0 : Fin 2)) = i.succ := rfl

private lemma blockIdx_one {n : ℕ} (i : Fin (n + 1)) :
    blockIdx (i, (1 : Fin 2)) = i.castSucc := rfl

private lemma blockIdx_eq_zero_iff {n : ℕ} (p : Fin (n + 1) × Fin 2) :
    blockIdx p = 0 ↔ p = (0, 1) := by
  rcases p with ⟨i, a⟩
  match a with
  | 0 =>
    simp only [blockIdx_zero, Prod.mk.injEq]
    constructor
    · intro h; exact absurd (congrArg Fin.val h) (by simp)
    · rintro ⟨_, h⟩; exact absurd h (by decide)
  | 1 =>
    simp only [blockIdx_one, Prod.mk.injEq, and_true]
    exact ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => by subst h; rfl⟩

private lemma blockIdx_eq_last_iff {n : ℕ} (p : Fin (n + 1) × Fin 2) :
    blockIdx p = Fin.last (n + 1) ↔ p = (Fin.last n, 0) := by
  rcases p with ⟨i, a⟩
  have hi := i.isLt
  fin_cases a
  · simp [blockIdx_zero, Fin.ext_iff]
  · simp [blockIdx_one, Fin.ext_iff]; omega

private lemma blockIdx_eq_interior_iff {n : ℕ} (k : Fin n) (p : Fin (n + 1) × Fin 2) :
    blockIdx p = k.succ.castSucc ↔ p = (k.castSucc, 0) ∨ p = (k.succ, 1) := by
  rcases p with ⟨i, a⟩
  fin_cases a
  · simp [blockIdx_zero, Fin.ext_iff]
  · simp [blockIdx_one, Fin.ext_iff]

private lemma hasEigenvalue_iff_exists_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (ε : ℂ) :
    Module.End.HasEigenvalue (toLin' M) ε ↔ ∃ v : ι → ℂ, v ≠ 0 ∧ M *ᵥ v = ε • v := by
  rw [Module.End.hasEigenvalue_iff]
  constructor
  · intro hne
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨v, hv0, by simpa [Module.End.mem_eigenspace_iff, toLin'_apply] using hv⟩
  · rintro ⟨v, hv0, hveq⟩ hbot
    have hvmem : v ∈ Module.End.eigenspace (toLin' M) ε := by
      simpa [Module.End.mem_eigenspace_iff, toLin'_apply] using hveq
    rw [hbot, Submodule.mem_bot] at hvmem
    exact hv0 hvmem

private lemma finrank_span_singleton_single {ι : Type*} [DecidableEq ι] (p : ι) :
    Module.finrank ℂ (Submodule.span ℂ ({Pi.single p (1 : ℂ)} : Set (ι → ℂ))) = 1 := by
  have hne : (Pi.single p (1 : ℂ) : ι → ℂ) ≠ 0 := by
    intro h
    have := congrFun h p
    simp at this
  exact finrank_span_singleton hne

private lemma finrank_span_pair_single {ι : Type*} [DecidableEq ι]
    {p q : ι} (hpq : p ≠ q) :
    Module.finrank ℂ
      (Submodule.span ℂ ({Pi.single p (1 : ℂ), Pi.single q (1 : ℂ)} : Set (ι → ℂ))) = 2 := by
  let f : Fin 2 → (ι → ℂ) := ![Pi.single p (1 : ℂ), Pi.single q (1 : ℂ)]
  have hli : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg p
    have h1 := congrFun hg q
    simp only [f, Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_apply, Pi.zero_apply,
      ite_true, mul_one, hpq, hpq.symm, ite_false, mul_zero, add_zero, zero_add] at h0 h1
    fin_cases i
    · exact h0
    · exact h1
  have hrange : Set.range f = {Pi.single p (1 : ℂ), Pi.single q (1 : ℂ)} := by
    ext v
    simp only [f, Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  rw [← hrange, finrank_span_eq_card hli]
  simp

private lemma hasEigenvalue_two_by_two_symm (c z q : ℝ) (ε : ℂ) :
    Module.End.HasEigenvalue
      (toLin' !![((c + z : ℝ) : ℂ), (q : ℂ); (q : ℂ), ((c - z : ℝ) : ℂ)]) ε ↔
      (ε - (c : ℂ)) ^ 2 = ((z ^ 2 + q ^ 2 : ℝ) : ℂ) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    !![((c + z : ℝ) : ℂ), (q : ℂ); (q : ℂ), ((c - z : ℝ) : ℂ)]
  rw [hasEigenvalue_iff_exists_mulVec]
  constructor
  · rintro ⟨v, hv0, hveq⟩
    have h0 := congrFun hveq 0
    have h1 := congrFun hveq 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.empty_val',
      Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_sub] at h0 h1
    have heq0 : ((ε - (c : ℂ)) ^ 2 - ((z ^ 2 + q ^ 2 : ℝ) : ℂ)) * v 0 = 0 := by
      push_cast
      linear_combination -(ε - (c : ℂ) + (z : ℂ)) * h0 - (q : ℂ) * h1
    have heq1 : ((ε - (c : ℂ)) ^ 2 - ((z ^ 2 + q ^ 2 : ℝ) : ℂ)) * v 1 = 0 := by
      push_cast
      linear_combination -(q : ℂ) * h0 - (ε - (c : ℂ) - (z : ℂ)) * h1
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv0; ext i; fin_cases i <;> [exact hall.1; exact hall.2]
    rcases hne with h | h
    · exact sub_eq_zero.mp ((mul_eq_zero.mp heq0).resolve_right h)
    · exact sub_eq_zero.mp ((mul_eq_zero.mp heq1).resolve_right h)
  · intro hsq
    by_cases hq : (q : ℂ) = 0
    · have hq0 : q = 0 := Complex.ofReal_eq_zero.mp hq
      have hfac : (ε - ((c + z : ℝ) : ℂ)) * (ε - ((c - z : ℝ) : ℂ)) = 0 := by
        have : (ε - (c : ℂ)) ^ 2 = (z : ℂ) ^ 2 := by simpa [hq0] using hsq
        push_cast
        linear_combination this
      rcases mul_eq_zero.mp hfac with h0 | h1
      · refine ⟨![1, 0], by intro h; simpa using congrFun h 0, ?_⟩
        have hε : ε = ((c + z : ℝ) : ℂ) := sub_eq_zero.mp h0
        ext i; fin_cases i <;>
          simp [mulVec, dotProduct, Fin.sum_univ_two, hq, hε]
      · refine ⟨![0, 1], by intro h; simpa using congrFun h 1, ?_⟩
        have hε : ε = ((c - z : ℝ) : ℂ) := sub_eq_zero.mp h1
        ext i; fin_cases i <;>
          simp [mulVec, dotProduct, Fin.sum_univ_two, hq, hε]
    · refine ⟨![(q : ℂ), ε - ((c + z : ℝ) : ℂ)],
        by intro h; exact hq (by simpa using congrFun h 0), ?_⟩
      ext i; fin_cases i
      · simp [mulVec, dotProduct, Fin.sum_univ_two]
        ring
      · simp [mulVec, dotProduct, Fin.sum_univ_two]
        have hsq' : (ε - (c : ℂ)) ^ 2 = (z : ℂ) ^ 2 + (q : ℂ) ^ 2 := by
          simpa [Complex.ofReal_add, Complex.ofReal_pow] using hsq
        linear_combination -hsq'

private lemma rad_arg_pos {α : ℝ} (hα : |α| < 1) (t : ℝ) :
    0 < 1 + 2 * α * t + t ^ 2 := by
  have h1 : α ^ 2 < 1 := by nlinarith [(abs_lt.mp hα).1, (abs_lt.mp hα).2]
  nlinarith [sq_nonneg (t + α)]

private lemma rad_asymptotic_diff {α : ℝ} (hα : |α| < 1) :
    Tendsto (fun t : ℝ => Real.sqrt (1 + 2 * α * t + t ^ 2) - |t| - α * Real.sign t)
      (Filter.comap (fun t : ℝ => |t|) atTop) (𝓝 0) := by
  have hα2 : 0 < 1 - α ^ 2 := by nlinarith [(abs_lt.mp hα).1, (abs_lt.mp hα).2]
  have hinv : Tendsto (fun t : ℝ => (1 - α ^ 2) / |t|)
      (Filter.comap (fun t : ℝ => |t|) atTop) (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_id).comp tendsto_comap
  refine squeeze_zero_norm' ?_ hinv
  have hev : ∀ᶠ t : ℝ in Filter.comap (fun t : ℝ => |t|) atTop, 2 < |t| :=
    tendsto_comap.eventually (Filter.eventually_gt_atTop 2)
  filter_upwards [hev] with t ht
  have ht0 : t ≠ 0 := by intro h; rw [h, abs_zero] at ht; linarith
  have htsign : |t| * Real.sign t = t := by
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · rw [abs_of_neg hlt, Real.sign_of_neg hlt]; ring
    · rw [abs_of_pos hgt, Real.sign_of_pos hgt]; ring
  have hsign2 : Real.sign t ^ 2 = 1 := by
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · rw [Real.sign_of_neg hlt]; norm_num
    · rw [Real.sign_of_pos hgt]; norm_num
  have hαsign : |α * Real.sign t| < 1 := by
    rw [abs_mul]
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · rw [Real.sign_of_neg hlt]; simpa using hα
    · rw [Real.sign_of_pos hgt]; simpa using hα
  have hden_ge : |t| < Real.sqrt (1 + 2 * α * t + t ^ 2) + (|t| + α * Real.sign t) := by
    have h1 : -1 < α * Real.sign t := (abs_lt.mp hαsign).1
    have h3 : 0 < |t| + α * Real.sign t := by linarith
    have h4 : |t| + α * Real.sign t ≤ Real.sqrt (1 + 2 * α * t + t ^ 2) := by
      rw [← Real.sqrt_sq h3.le]
      apply Real.sqrt_le_sqrt
      have : (|t| + α * Real.sign t) ^ 2 = t ^ 2 + 2 * α * t + α ^ 2 := by
        calc
          (|t| + α * Real.sign t) ^ 2
              = |t| ^ 2 + 2 * α * (|t| * Real.sign t) + α ^ 2 * Real.sign t ^ 2 := by ring
          _ = t ^ 2 + 2 * α * t + α ^ 2 := by rw [sq_abs, htsign, hsign2]; ring
      linarith [hα2]
    linarith
  have hden_pos : 0 < Real.sqrt (1 + 2 * α * t + t ^ 2) + (|t| + α * Real.sign t) :=
    lt_trans (by linarith) hden_ge
  have hrat : Real.sqrt (1 + 2 * α * t + t ^ 2) - |t| - α * Real.sign t =
      (1 - α ^ 2) / (Real.sqrt (1 + 2 * α * t + t ^ 2) + (|t| + α * Real.sign t)) := by
    rw [eq_div_iff hden_pos.ne']
    have hsq : Real.sqrt (1 + 2 * α * t + t ^ 2) ^ 2 = 1 + 2 * α * t + t ^ 2 :=
      Real.sq_sqrt (rad_arg_pos hα t).le
    calc
      (Real.sqrt (1 + 2 * α * t + t ^ 2) - |t| - α * Real.sign t) *
          (Real.sqrt (1 + 2 * α * t + t ^ 2) + (|t| + α * Real.sign t))
          = Real.sqrt (1 + 2 * α * t + t ^ 2) ^ 2 -
              (|t| ^ 2 + 2 * α * (|t| * Real.sign t) + α ^ 2 * Real.sign t ^ 2) := by ring
      _ = (1 + 2 * α * t + t ^ 2) - (t ^ 2 + 2 * α * t + α ^ 2) := by
          rw [hsq, sq_abs, htsign, hsign2]; ring
      _ = 1 - α ^ 2 := by ring
  rw [Real.norm_eq_abs, hrat, abs_of_pos (div_pos hα2 hden_pos)]
  exact div_le_div_of_nonneg_left hα2.le (by linarith) hden_ge.le

private lemma rad_tendsto_atTop {α : ℝ} (hα : |α| < 1) :
    Tendsto (fun t : ℝ => Real.sqrt (1 + 2 * α * t + t ^ 2))
      (Filter.comap (fun t : ℝ => |t|) atTop) atTop := by
  have h1 : Tendsto (fun t : ℝ => |t| - 1) (Filter.comap (fun t : ℝ => |t|) atTop) atTop :=
    (tendsto_atTop_add_const_right _ (-1) tendsto_id).comp tendsto_comap
  refine tendsto_atTop_mono' _ ?_ h1
  have hev : ∀ᶠ t : ℝ in Filter.comap (fun t : ℝ => |t|) atTop, 2 < |t| :=
    tendsto_comap.eventually (Filter.eventually_gt_atTop 2)
  filter_upwards [hev] with t ht
  have hnonneg : 0 ≤ |t| - 1 := by linarith
  rw [← Real.sqrt_sq hnonneg]
  apply Real.sqrt_le_sqrt
  have h1 : -|t| ≤ α * t := by
    have := neg_abs_le (α * t)
    rw [abs_mul] at this
    nlinarith [abs_nonneg t, (abs_lt.mp hα).2]
  nlinarith [sq_abs t]

private lemma rad_asymptotic_diag {α : ℝ} (hα : |α| < 1) :
    Tendsto (fun t : ℝ => (t + α) / Real.sqrt (1 + 2 * α * t + t ^ 2) - Real.sign t)
      (Filter.comap (fun t : ℝ => |t|) atTop) (𝓝 0) := by
  have hlim1 := rad_asymptotic_diff hα
  have hrad_top := rad_tendsto_atTop hα
  have hnorm : Tendsto
      (fun t : ℝ => |(Real.sqrt (1 + 2 * α * t + t ^ 2) - |t| - α * Real.sign t) /
        Real.sqrt (1 + 2 * α * t + t ^ 2)|)
      (Filter.comap (fun t : ℝ => |t|) atTop) (𝓝 0) := by
    simpa using (hlim1.div_atTop hrad_top).abs
  refine squeeze_zero_norm' ?_ hnorm
  have hev : ∀ᶠ t : ℝ in Filter.comap (fun t : ℝ => |t|) atTop, 0 < |t| :=
    tendsto_comap.eventually (Filter.eventually_gt_atTop 0)
  filter_upwards [hev] with t ht
  have ht0 : t ≠ 0 := abs_pos.mp ht
  have htsign : |t| * Real.sign t = t := by
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · rw [abs_of_neg hlt, Real.sign_of_neg hlt]; ring
    · rw [abs_of_pos hgt, Real.sign_of_pos hgt]; ring
  have hsign2 : Real.sign t ^ 2 = 1 := by
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · rw [Real.sign_of_neg hlt]; norm_num
    · rw [Real.sign_of_pos hgt]; norm_num
  have habs_sign : |Real.sign t| = 1 := by
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · rw [Real.sign_of_neg hlt]; norm_num
    · rw [Real.sign_of_pos hgt]; norm_num
  have hrad_ne : Real.sqrt (1 + 2 * α * t + t ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (rad_arg_pos hα t)).ne'
  have heq : (t + α) / Real.sqrt (1 + 2 * α * t + t ^ 2) - Real.sign t =
      -Real.sign t * ((Real.sqrt (1 + 2 * α * t + t ^ 2) - |t| - α * Real.sign t) /
        Real.sqrt (1 + 2 * α * t + t ^ 2)) := by
    apply mul_right_cancel₀ hrad_ne
    rw [sub_mul, div_mul_cancel₀ _ hrad_ne, mul_assoc (-Real.sign t), div_mul_cancel₀ _ hrad_ne]
    linear_combination -htsign - α * hsign2
  rw [Real.norm_eq_abs, heq, abs_mul, abs_neg, habs_sign, one_mul]

/-- Abstract block-diagonal spectrum lemma: if `H` preserves each `blockIdx`-eigenspace, then its
eigenvalues are the union of its 1D stretched eigenvalues and its 2D interior block eigenvalues. -/
private lemma hasEigenvalue_of_blockDiag {n : ℕ}
    (H : Matrix (Fin (n + 1) × Fin 2) (Fin (n + 1) × Fin 2) ℂ)
    (ES : Fin 2 → ℝ) (E : Fin n → Fin 2 → ℝ)
    (hblock : ∀ p q, blockIdx p ≠ blockIdx q → H p q = 0)
    (hES : ∀ a : Fin 2, H *ᵥ Pi.single (![(Fin.last n, 0), (0, 1)] a) 1 =
      (ES a : ℂ) • Pi.single (![(Fin.last n, 0), (0, 1)] a) 1)
    (hK : ∀ (k : Fin n) (ε : ℂ),
      Module.End.HasEigenvalue
        (toLin' (H.submatrix ![(k.castSucc, 0), (k.succ, 1)] ![(k.castSucc, 0), (k.succ, 1)])) ε ↔
        ∃ a : Fin 2, ε = (E k a : ℂ))
    (ε : ℂ) :
    Module.End.HasEigenvalue (toLin' H) ε ↔
      (∃ a : Fin 2, ε = (ES a : ℂ)) ∨ ∃ (k : Fin n) (a : Fin 2), ε = (E k a : ℂ) := by
  let stretched : Fin 2 → Fin (n + 1) × Fin 2 := ![(Fin.last n, 0), (0, 1)]
  let basis : Fin n → Fin 2 → Fin (n + 1) × Fin 2 := fun k => ![(k.castSucc, 0), (k.succ, 1)]
  constructor
  · intro heig
    obtain ⟨v, hv0, hveq⟩ := (hasEigenvalue_iff_exists_mulVec H ε).mp heig
    obtain ⟨p₀, hp₀⟩ : ∃ p₀, v p₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv0 (funext hall)
    let l := blockIdx p₀
    let w : Fin (n + 1) × Fin 2 → ℂ := fun p => if blockIdx p = l then v p else 0
    have hw0 : w ≠ 0 := by intro h; exact hp₀ (by simpa [w, l] using congrFun h p₀)
    have hweq : H *ᵥ w = ε • w := by
      ext p
      by_cases hp : blockIdx p = l
      · have h1 := congrFun hveq p
        simp only [w, hp, ite_true, Pi.smul_apply, smul_eq_mul] at h1 ⊢
        rw [← h1]
        simp only [mulVec, dotProduct]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq : blockIdx q = l
        · simp [hq]
        · rw [hblock p q (by rw [hp]; exact Ne.symm hq), zero_mul, zero_mul]
      · simp only [w, hp, ite_false, Pi.smul_apply, smul_eq_mul, mul_zero]
        simp only [mulVec, dotProduct]
        refine Finset.sum_eq_zero fun q _ => ?_
        by_cases hq : blockIdx q = l
        · rw [hblock p q (by rw [hq]; exact hp), zero_mul]
        · simp [hq]
    by_cases hl0 : l = 0
    · left; refine ⟨1, ?_⟩
      have hw_eq : w = w (stretched 1) • Pi.single (stretched 1) 1 := by
        ext p
        by_cases h : p = stretched 1
        · rw [h]; simp
        · have hne : blockIdx p ≠ l := by
            rw [hl0, ne_eq, blockIdx_eq_zero_iff]; exact h
          simp [w, hne, h]
      have hα0 : w (stretched 1) ≠ 0 := fun h => hw0 (by rw [hw_eq, h, zero_smul])
      have hmul : H *ᵥ (w (stretched 1) • Pi.single (stretched 1) 1) =
          ε • (w (stretched 1) • Pi.single (stretched 1) 1) := by rw [← hw_eq, hweq]
      rw [mulVec_smul, hES 1, smul_comm] at hmul
      have hc := congrFun hmul (stretched 1)
      dsimp only [stretched] at hc
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hc
      exact (mul_right_cancel₀ hα0 (by linear_combination hc)).symm
    · by_cases hl1 : l = Fin.last (n + 1)
      · left; refine ⟨0, ?_⟩
        have hw_eq : w = w (stretched 0) • Pi.single (stretched 0) 1 := by
          ext p
          by_cases h : p = stretched 0
          · rw [h]; simp
          · have hne : blockIdx p ≠ l := by
              rw [hl1, ne_eq, blockIdx_eq_last_iff]; exact h
            simp [w, hne, h]
        have hα0 : w (stretched 0) ≠ 0 := fun h => hw0 (by rw [hw_eq, h, zero_smul])
        have hmul : H *ᵥ (w (stretched 0) • Pi.single (stretched 0) 1) =
            ε • (w (stretched 0) • Pi.single (stretched 0) 1) := by rw [← hw_eq, hweq]
        rw [mulVec_smul, hES 0, smul_comm] at hmul
        have hc := congrFun hmul (stretched 0)
        dsimp only [stretched] at hc
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hc
        exact (mul_right_cancel₀ hα0 (by linear_combination hc)).symm
      · right
        have hl0' : l.val ≠ 0 := fun h => hl0 (Fin.ext h)
        have hl1' : l.val ≠ n + 1 := fun h => hl1 (Fin.ext h)
        let k : Fin n := ⟨l.val - 1, by omega⟩
        have hl_eq : l = k.succ.castSucc := Fin.ext (by simp [k]; omega)
        have hne01 : basis k 0 ≠ basis k 1 := by simp [basis]
        have hw_eq : w = w (basis k 0) • Pi.single (basis k 0) 1 +
            w (basis k 1) • Pi.single (basis k 1) 1 := by
          ext p
          by_cases h0 : p = basis k 0
          · rw [h0]; simp [hne01]
          · by_cases h1 : p = basis k 1
            · rw [h1]; simp [hne01.symm]
            · have hne : blockIdx p ≠ l := by
                rw [hl_eq, ne_eq, blockIdx_eq_interior_iff]; exact not_or.mpr ⟨h0, h1⟩
              simp only [w, hne, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
                Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1, smul_zero, add_zero]
        refine ⟨k, ?_⟩
        rw [← hK k ε, hasEigenvalue_iff_exists_mulVec]
        refine ⟨![w (basis k 0), w (basis k 1)], ?_, ?_⟩
        · intro h0'; apply hw0
          have ha : w (basis k 0) = 0 := by simpa using congrFun h0' 0
          have hb : w (basis k 1) = 0 := by simpa using congrFun h0' 1
          rw [hw_eq, ha, hb]; simp
        · ext i
          have hc := congrFun hweq (basis k i)
          conv_lhs at hc => rw [hw_eq]
          simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc
          have hs : ∀ a' : Fin 2, (H *ᵥ Pi.single (basis k a') 1) (basis k i) =
              H (basis k i) (basis k a') := fun a' => by
            simp [mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq']
          rw [hs 0, hs 1] at hc
          fin_cases i
          · dsimp only [basis] at hc ⊢
            simp at hc
            simp [mulVec, dotProduct, Fin.sum_univ_two, submatrix_apply]
            linear_combination hc
          · dsimp only [basis] at hc ⊢
            simp at hc
            simp [mulVec, dotProduct, Fin.sum_univ_two, submatrix_apply]
            linear_combination hc
  · rintro (⟨a, rfl⟩ | ⟨k, a, rfl⟩)
    · rw [hasEigenvalue_iff_exists_mulVec]
      exact ⟨Pi.single (stretched a) 1,
        fun h => by simpa using congrFun h (stretched a), hES a⟩
    · have hKeig := (hK k (E k a : ℂ)).mpr ⟨a, rfl⟩
      obtain ⟨u, hu0, hueq⟩ := (hasEigenvalue_iff_exists_mulVec _ _).mp hKeig
      rw [hasEigenvalue_iff_exists_mulVec]
      have hne01 : basis k 0 ≠ basis k 1 := by simp [basis]
      let v : Fin (n + 1) × Fin 2 → ℂ :=
        u 0 • Pi.single (basis k 0) 1 + u 1 • Pi.single (basis k 1) 1
      refine ⟨v, ?_, ?_⟩
      · intro hv0
        apply hu0; ext i; fin_cases i
        · have h := congrFun hv0 (basis k 0)
          simpa [v, Pi.single_apply, hne01] using h
        · have h := congrFun hv0 (basis k 1)
          simpa [v, Pi.single_apply, hne01.symm] using h
      · ext p
        by_cases h0 : p = basis k 0
        · rw [h0]
          have h1 := congrFun hueq 0
          simp only [mulVec, dotProduct, Fin.sum_univ_two, submatrix_apply,
            Pi.smul_apply, smul_eq_mul] at h1
          simp only [v, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_same, Pi.single_eq_of_ne hne01, mul_one, mul_zero, add_zero]
          have hs : ∀ a' : Fin 2, (H *ᵥ Pi.single (basis k a') 1) (basis k 0) =
              H (basis k 0) (basis k a') := fun a' => by
            simp [mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq']
          rw [hs 0, hs 1]
          linear_combination h1
        · by_cases h1 : p = basis k 1
          · rw [h1]
            have h2 := congrFun hueq 1
            simp only [mulVec, dotProduct, Fin.sum_univ_two, submatrix_apply,
              Pi.smul_apply, smul_eq_mul] at h2
            simp only [v, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_same, Pi.single_eq_of_ne hne01.symm, mul_one, mul_zero, zero_add]
            have hs : ∀ a' : Fin 2, (H *ᵥ Pi.single (basis k a') 1) (basis k 1) =
                H (basis k 1) (basis k a') := fun a' => by
              simp [mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq']
            rw [hs 0, hs 1]
            linear_combination h2
          · have hpne : blockIdx p ≠ k.succ.castSucc := by
              rw [ne_eq, blockIdx_eq_interior_iff]; exact not_or.mpr ⟨h0, h1⟩
            have hs0 : (H *ᵥ Pi.single (basis k 0) 1) p = 0 := by
              simp only [mulVec, dotProduct, mul_ite, mul_one, mul_zero, Pi.single_apply,
                Finset.sum_ite_eq', Finset.mem_univ, ite_true]
              exact hblock p (basis k 0) (by simpa [basis, blockIdx_zero] using hpne)
            have hs1 : (H *ᵥ Pi.single (basis k 1) 1) p = 0 := by
              simp only [mulVec, dotProduct, mul_ite, mul_one, mul_zero, Pi.single_apply,
                Finset.sum_ite_eq', Finset.mem_univ, ite_true]
              exact hblock p (basis k 1) (by simpa [basis, blockIdx_one] using hpne)
            simp only [v, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              hs0, hs1, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1, mul_zero, add_zero]

end Helpers

/-- The Breit–Rabi formula in units `ℏ = 1`, with nuclear spin `I = n / 2`, `n > 0`,
electronic spin `J = 1/2`, positive hyperfine constant `A` and Bohr magneton `μ`, and arbitrary
real `gJ`, `gI` and magnetic field `B`. The product basis is `|m_I, m_J⟩`, with
`m_I = -I + i` and electronic indices `0, 1` denoting `+1/2, -1/2`. The nuclear raising
matrix has the normalized spin coefficients `sqrt ((n - i) * (i + 1))`; its transpose is
the lowering matrix. Thus `dot` is `I_z J_z + (I₊ J₋ + I₋ J₊)/2 = I · J`, and
`H B = A I · J + μ B (gJ J_z - gI I_z)`. The negative nuclear Zeeman convention gives
`x B = (gJ + gI) μ B / Δ`, with `Δ = A (I + 1/2)`.

The eigenspaces of `F_z = I_z + J_z` form a direct sum of invariant blocks. For `s ∈ {+1, −1}`, the
stretched block `m = s*(I + 1/2)` is one-dimensional, with energy
`I*Δ/(2*I+1) + s*μ*B*(gJ/2 − I*gI)`. For `m = −I + 1/2, …, I − 1/2`, the ordered product basis is
`|m − 1/2, +1/2⟩`, `|m + 1/2, −1/2⟩`. Write `r_m(t) = sqrt(1 + 4*m*t/(2*I+1) + t^2)`. The two
energies are `E_s(B) = −Δ/(2*(2*I+1)) − gI*μ*m*B + s*Δ*r_m(x B)/2`, with `E_−(B) < E_+(B)`; together
with the stretched energies these exhaust the spectrum. The signs label the upper and lower energy
branches, not a total-spin measurement at nonzero field. At zero field `r_m(0) = 1`, so
`E_s(0) = −Δ/(2*(2*I+1)) + s*Δ/2`; the derivative with respect to `B` there is
`(−gI + s*(gJ+gI)/(2*I+1))*μ*m`. As `|t| → ∞`, `r_m(t) − |t| − 2*m*sign(t)/(2*I+1) → 0`. In the
normalized traceless block, the first diagonal entry minus `sign(t)` and the off-diagonal entry both
tend to zero. These limits use the dimensionless parameter `t` itself and do not require
`gJ + gI ≠ 0`.

Source: the supplied Breit–Rabi statement, citing G. Breit and I. I. Rabi,
“Measurement of Nuclear Spin”, Physical Review 38 (1931), 2082–2083,
https://doi.org/10.1103/PhysRev.38.2082.2; C. J. Foot, *Atomic Physics*, Oxford University
Press (2005), §6.3, Eq. (6.30), pp. 113–116; G. K. Woodgate, *Elementary Atomic Structure*,
2nd ed., Oxford University Press (1980), Chapter 9. These works are cited for attribution;
the source statement was supplied, and the works were not independently consulted. -/
public theorem breit_rabi_formula (n : ℕ) (hn : 0 < n)
    (A μ gJ gI : ℝ) (hA : 0 < A) (hμ : 0 < μ) :
    let I : ℝ := (n : ℝ) / 2
    let Δ : ℝ := A * (I + 1 / 2)
    let s : Fin 2 → ℝ := ![1, -1]
    let Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      diagonal (fun i => ((-I + (i.val : ℝ) : ℝ) : ℂ))
    let R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := of fun i j =>
      if i.val = j.val + 1 then
        (Real.sqrt (((n : ℝ) - (j.val : ℝ)) * ((j.val : ℝ) + 1)) : ℂ) else 0
    let Jz : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 0; 0, -1 / 2]
    let Jp : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    let Iz := Z ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let JZ := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ⊗ₖ Jz
    let dot := Z ⊗ₖ Jz + (1 / 2 : ℂ) • (R ⊗ₖ Jp.transpose + R.transpose ⊗ₖ Jp)
    let Fz := Iz + JZ
    let H : ℝ → Matrix (Fin (n + 1) × Fin 2) (Fin (n + 1) × Fin 2) ℂ := fun B =>
      (A : ℂ) • dot + ((μ * B : ℝ) : ℂ) • ((gJ : ℂ) • JZ - (gI : ℂ) • Iz)
    let M : Fin (n + 2) → ℝ := fun l => -(I + 1 / 2) + (l.val : ℝ)
    let m : Fin n → ℝ := fun k => -I + 1 / 2 + (k.val : ℝ)
    let space : ℝ → Submodule ℂ (Fin (n + 1) × Fin 2 → ℂ) := fun a =>
      Module.End.eigenspace (toLin' Fz) (a : ℂ)
    let stretched : Fin 2 → Fin (n + 1) × Fin 2 := ![(Fin.last n, 0), (0, 1)]
    let basis : Fin n → Fin 2 → Fin (n + 1) × Fin 2 := fun k =>
      ![(k.castSucc, 0), (k.succ, 1)]
    let K : Fin n → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun k B =>
      (H B).submatrix (basis k) (basis k)
    let x : ℝ → ℝ := fun B => (gJ + gI) * μ * B / Δ
    let rad : Fin n → ℝ → ℝ := fun k t =>
      Real.sqrt (1 + 4 * m k / (2 * I + 1) * t + t ^ 2)
    let E : Fin n → Fin 2 → ℝ → ℝ := fun k a B =>
      -Δ / (2 * (2 * I + 1)) - gI * μ * m k * B + s a * Δ / 2 * rad k (x B)
    let ES : Fin 2 → ℝ → ℝ := fun a B =>
      I / (2 * I + 1) * Δ + s a * μ * B * (gJ / 2 - I * gI)
    let c : Fin n → ℝ → ℝ := fun k B => -A / 4 - gI * μ * B * m k
    let z : Fin n → ℝ → ℝ := fun k B => (A * m k + (gJ + gI) * μ * B) / 2
    let q : Fin n → ℝ := fun k => A / 2 * Real.sqrt ((I + 1 / 2) ^ 2 - m k ^ 2)
    0 < I ∧ 0 < Δ ∧
    Module.finrank ℂ (Fin (n + 1) × Fin 2 → ℂ) = 2 * (n + 1) ∧
    (∀ B : ℝ, Commute Fz (H B)) ∧
    (∀ ε : ℂ, Module.End.HasEigenvalue (toLin' Fz) ε ↔
      ∃ l : Fin (n + 2), ε = (M l : ℂ)) ∧
    (∀ l : Fin (n + 2), Module.finrank ℂ (space (M l)) =
      if l.val = 0 ∨ l.val = n + 1 then 1 else 2) ∧
    (∀ v : Fin (n + 1) × Fin 2 → ℂ,
      ∃! w : Fin (n + 2) → (Fin (n + 1) × Fin 2 → ℂ),
        (∀ l, w l ∈ space (M l)) ∧ v = ∑ l, w l) ∧
    (∀ (B : ℝ) (l : Fin (n + 2)) (v : Fin (n + 1) × Fin 2 → ℂ),
      v ∈ space (M l) → (H B) *ᵥ v ∈ space (M l)) ∧
    (∀ a : Fin 2,
      space (s a * (I + 1 / 2)) = Submodule.span ℂ {Pi.single (stretched a) 1} ∧
      Module.finrank ℂ (space (s a * (I + 1 / 2))) = 1 ∧
      ∀ B : ℝ, (H B) *ᵥ Pi.single (stretched a) 1 =
        (ES a B : ℂ) • Pi.single (stretched a) 1) ∧
    (∀ k : Fin n, |m k| ≤ I - 1 / 2 ∧
      space (m k) = Submodule.span ℂ {Pi.single (basis k 0) 1, Pi.single (basis k 1) 1} ∧
      Module.finrank ℂ (space (m k)) = 2 ∧
      ∀ B : ℝ,
        K k B = !![((c k B + z k B : ℝ) : ℂ), (q k : ℂ);
          (q k : ℂ), ((c k B - z k B : ℝ) : ℂ)] ∧
        E k 1 B < E k 0 B ∧
        ∀ ε : ℂ, Module.End.HasEigenvalue (toLin' (K k B)) ε ↔
          ∃ a : Fin 2, ε = (E k a B : ℂ)) ∧
    (∀ (B : ℝ) (ε : ℂ), Module.End.HasEigenvalue (toLin' (H B)) ε ↔
      (∃ a : Fin 2, ε = (ES a B : ℂ)) ∨
        ∃ (k : Fin n) (a : Fin 2), ε = (E k a B : ℂ)) ∧
    (∀ k : Fin n, rad k 0 = 1 ∧ HasDerivAt (rad k) (2 * m k / (2 * I + 1)) 0) ∧
    (∀ (k : Fin n) (a : Fin 2),
      E k a 0 = -Δ / (2 * (2 * I + 1)) + s a * Δ / 2 ∧
      HasDerivAt (E k a) ((-gI + s a * (gJ + gI) / (2 * I + 1)) * μ * m k) 0) ∧
    (∀ k : Fin n,
      Tendsto (fun t : ℝ => rad k t - |t| - 2 * m k / (2 * I + 1) * Real.sign t)
        (Filter.comap (fun t : ℝ => |t|) atTop) (𝓝 0) ∧
      Tendsto (fun t : ℝ => (t + 2 * m k / (2 * I + 1)) / rad k t - Real.sign t)
        (Filter.comap (fun t : ℝ => |t|) atTop) (𝓝 0) ∧
      Tendsto (fun t : ℝ => (2 * q k / Δ) / rad k t)
        (Filter.comap (fun t : ℝ => |t|) atTop) (𝓝 0)) := by
  intro I Δ s Z R Jz Jp Iz JZ dot Fz H M m space stretched basis K x rad E ES c z q
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hI_pos : 0 < I := by dsimp [I]; positivity
  have h2I1_pos : 0 < 2 * I + 1 := by linarith
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hfinrank_total : Module.finrank ℂ (Fin (n + 1) × Fin 2 → ℂ) = 2 * (n + 1) := by
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  -- 1. `Fz` is diagonal with entries `M (blockIdx p)`
  have hFz_diag : ∀ p q' : Fin (n + 1) × Fin 2,
      Fz p q' = if p = q' then (M (blockIdx p) : ℂ) else 0 := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    dsimp [Fz, Iz, JZ, Z, Jz, M, I]
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      fin_cases a <;> fin_cases b
      · simp [blockIdx]
        ring
      · simp
      · simp
      · simp [blockIdx]
        ring
    · have hne : (i, a) ≠ (j, b) := fun h => hij (congrArg Prod.fst h)
      simp [hij, hne]
  have hFz_mulVec : ∀ (v : Fin (n + 1) × Fin 2 → ℂ) (p : Fin (n + 1) × Fin 2),
      (Fz *ᵥ v) p = (M (blockIdx p) : ℂ) * v p := by
    intro v p
    simp only [mulVec, dotProduct, hFz_diag, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hM_inj : Function.Injective (fun l : Fin (n + 2) => (M l : ℂ)) := by
    intro l₁ l₂ h
    have hr : M l₁ = M l₂ := Complex.ofReal_injective h
    dsimp [M] at hr
    exact Fin.ext (Nat.cast_injective (by linarith : (l₁.val : ℝ) = (l₂.val : ℝ)))
  have hmem_space : ∀ (l : Fin (n + 2)) (v : Fin (n + 1) × Fin 2 → ℂ),
      v ∈ space (M l) ↔ ∀ p, blockIdx p ≠ l → v p = 0 := by
    intro l v
    simp only [space, Module.End.mem_eigenspace_iff, toLin'_apply]
    constructor
    · intro hv p hp
      have h := congrFun hv p
      rw [hFz_mulVec, Pi.smul_apply, smul_eq_mul] at h
      have hne : (M (blockIdx p) : ℂ) - (M l : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (fun heq => hp (hM_inj heq))
      have hmul : ((M (blockIdx p) : ℂ) - (M l : ℂ)) * v p = 0 := by linear_combination h
      exact (mul_eq_zero.mp hmul).resolve_left hne
    · intro hv
      ext p
      rw [hFz_mulVec, Pi.smul_apply, smul_eq_mul]
      by_cases hp : blockIdx p = l
      · rw [hp]
      · rw [hv p hp, mul_zero, mul_zero]
  -- 2. Block-diagonality of `H B`
  have hH_block : ∀ (B : ℝ) (p q' : Fin (n + 1) × Fin 2),
      blockIdx p ≠ blockIdx q' → H B p q' = 0 := by
    rintro B ⟨i, a⟩ ⟨j, b⟩ hne
    dsimp [H, dot, Iz, JZ, Z, R, Jz, Jp]
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    fin_cases a <;> fin_cases b
    · have hij : i ≠ j := fun h => hne (by subst h; rfl)
      simp [hij]
    · have hij : j.val ≠ i.val + 1 := fun h =>
        hne (Fin.ext (by simp [blockIdx, h]))
      simp [hij]
    · have hij : i.val ≠ j.val + 1 := fun h =>
        hne (Fin.ext (by simp [blockIdx, h]))
      simp [hij]
    · have hij : i ≠ j := fun h => hne (by subst h; rfl)
      simp [hij]
  have hComm : ∀ B : ℝ, Commute Fz (H B) := by
    intro B
    rw [Commute, SemiconjBy]
    ext p q'
    simp only [Matrix.mul_apply, hFz_diag, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases h : blockIdx p = blockIdx q'
    · rw [h]; ring
    · rw [hH_block B p q' h, mul_zero, zero_mul]
  have hInv : ∀ (B : ℝ) (l : Fin (n + 2)) (v : Fin (n + 1) × Fin 2 → ℂ),
      v ∈ space (M l) → H B *ᵥ v ∈ space (M l) := by
    intro B l v hv
    rw [hmem_space] at hv ⊢
    intro p hp
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun q' _ => ?_
    by_cases hq : blockIdx q' = l
    · rw [hH_block B p q' (by rw [hq]; exact hp), zero_mul]
    · rw [hv q' hq, mul_zero]
  -- 3. Eigenvalues & direct sum of `Fz`
  have hFz_eigs : ∀ ε : ℂ, Module.End.HasEigenvalue (toLin' Fz) ε ↔
      ∃ l : Fin (n + 2), ε = (M l : ℂ) := by
    intro ε
    rw [hasEigenvalue_iff_exists_mulVec]
    constructor
    · rintro ⟨v, hv0, hveq⟩
      obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := by
        by_contra hall; push Not at hall; exact hv0 (funext hall)
      refine ⟨blockIdx p, ?_⟩
      have h := congrFun hveq p
      simp only [hFz_mulVec, Pi.smul_apply, smul_eq_mul] at h
      exact (mul_right_cancel₀ hp h).symm
    · rintro ⟨l, rfl⟩
      obtain ⟨p, hp⟩ : ∃ p : Fin (n + 1) × Fin 2, blockIdx p = l := by
        by_cases hl : l.val = 0
        · exact ⟨(0, 1), Fin.ext (by simp [blockIdx_one, hl])⟩
        · exact ⟨(⟨l.val - 1, by omega⟩, 0), Fin.ext (by simp [blockIdx_zero]; omega)⟩
      refine ⟨Pi.single p 1, fun h => by simpa using congrFun h p, ?_⟩
      ext q'
      rw [hFz_mulVec, Pi.smul_apply, smul_eq_mul]
      by_cases hq : q' = p
      · subst hq; rw [hp]
      · simp [hq]
  have hDirectSum : ∀ v : Fin (n + 1) × Fin 2 → ℂ,
      ∃! w : Fin (n + 2) → (Fin (n + 1) × Fin 2 → ℂ),
        (∀ l, w l ∈ space (M l)) ∧ v = ∑ l, w l := by
    intro v
    refine ⟨fun l p => if blockIdx p = l then v p else 0, ⟨?_, ?_⟩, ?_⟩
    · intro l; rw [hmem_space]; intro p hp; simp [hp]
    · ext p; simp [Finset.sum_apply, Finset.sum_ite_eq]
    · rintro w ⟨hw_mem, hv_eq⟩
      funext l p
      by_cases hp : blockIdx p = l
      · simp only [hp, ite_true]
        have hsum := congrFun hv_eq p
        rw [Finset.sum_apply, Finset.sum_eq_single l] at hsum
        · exact hsum.symm
        · intro l' _ hl'
          exact (hmem_space l' (w l')).mp (hw_mem l') p (by rw [hp]; exact hl'.symm)
        · intro h; exact (h (Finset.mem_univ l)).elim
      · simp only [hp, ite_false]
        exact (hmem_space l (w l)).mp (hw_mem l) p hp
  -- 4. Stretched blocks and 2x2 blocks spans & finranks
  have hM_stretched : ∀ a : Fin 2, s a * (I + 1 / 2) = M (blockIdx (stretched a)) := by
    intro a; fin_cases a
    · simp [s, M, stretched, blockIdx_zero, I]; ring
    · simp [s, M, stretched, blockIdx_one, I]
  have hspace_stretched : ∀ a : Fin 2,
      space (s a * (I + 1 / 2)) = Submodule.span ℂ {Pi.single (stretched a) 1} := by
    intro a
    rw [hM_stretched a]
    ext v
    rw [hmem_space, Submodule.mem_span_singleton]
    constructor
    · intro hv
      refine ⟨v (stretched a), ?_⟩
      ext p
      by_cases hp : p = stretched a
      · rw [hp]; simp
      · have hne : blockIdx p ≠ blockIdx (stretched a) := by
          fin_cases a
          · simpa [stretched, blockIdx_zero, blockIdx_eq_last_iff] using hp
          · simpa [stretched, blockIdx_one, blockIdx_eq_zero_iff] using hp
        simp [hp, hv p hne]
    · rintro ⟨α, rfl⟩ p hp
      have hne : p ≠ stretched a := fun h => hp (h ▸ rfl)
      simp [hne]
  have hES_eig : ∀ (a : Fin 2) (B : ℝ),
      H B *ᵥ Pi.single (stretched a) 1 = (ES a B : ℂ) • Pi.single (stretched a) 1 := by
    intro a B
    ext p
    simp only [mulVec, dotProduct, mul_ite, mul_one, mul_zero, Pi.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul]
    by_cases hp : p = stretched a
    · rw [hp]
      simp only [ite_true]
      fin_cases a
      · dsimp [H, dot, Iz, JZ, Z, R, Jz, Jp, stretched, ES, Δ, s, I]
        simp only [Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_zero,
          Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, ite_true, Fin.val_last,
          mul_zero, add_zero, mul_one, one_mul]
        have hden : (2 * ((n : ℝ) / 2) + 1 : ℂ) ≠ 0 := by exact_mod_cast h2I1_pos.ne'
        push_cast; field_simp [hden]; ring
      · dsimp [H, dot, Iz, JZ, Z, R, Jz, Jp, stretched, ES, Δ, s, I]
        simp only [Matrix.diagonal_apply, Matrix.one_apply, Matrix.cons_val_one,
          Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, ite_true, Fin.val_zero,
          mul_zero, add_zero, mul_one, one_mul]
        have hden : (2 * ((n : ℝ) / 2) + 1 : ℂ) ≠ 0 := by exact_mod_cast h2I1_pos.ne'
        push_cast; field_simp [hden]; ring
    · simp only [hp, ite_false]
      apply hH_block
      fin_cases a
      · simpa [stretched, blockIdx_zero, blockIdx_eq_last_iff] using hp
      · simpa [stretched, blockIdx_one, blockIdx_eq_zero_iff] using hp
  have hM_interior : ∀ k : Fin n, m k = M (k.succ.castSucc) := by
    intro k; dsimp [m, M]; simp; ring
  have hspace_interior : ∀ k : Fin n,
      space (m k) = Submodule.span ℂ {Pi.single (basis k 0) 1, Pi.single (basis k 1) 1} := by
    intro k
    rw [hM_interior k]
    have hne01 : basis k 0 ≠ basis k 1 := by simp [basis]
    ext v
    rw [hmem_space, Submodule.mem_span_pair]
    constructor
    · intro hv
      refine ⟨v (basis k 0), v (basis k 1), ?_⟩
      ext p
      by_cases h0 : p = basis k 0
      · rw [h0]; simp [hne01]
      · by_cases h1 : p = basis k 1
        · rw [h1]; simp [hne01.symm]
        · have hne : blockIdx p ≠ k.succ.castSucc := by
            rw [ne_eq, blockIdx_eq_interior_iff]; exact not_or.mpr ⟨h0, h1⟩
          simp [h0, h1, hv p hne]
    · rintro ⟨α, β, rfl⟩ p hp
      have h0 : p ≠ basis k 0 := fun h => hp (by rw [h]; simp [basis, blockIdx_zero])
      have h1 : p ≠ basis k 1 := fun h => hp (by rw [h]; simp [basis, blockIdx_one])
      simp [h0, h1]
  have hfinrank_l : ∀ l : Fin (n + 2),
      Module.finrank ℂ (space (M l)) = if l.val = 0 ∨ l.val = n + 1 then 1 else 2 := by
    intro l
    by_cases h0 : l.val = 0
    · simp only [h0, true_or, ↓reduceIte]
      have hl : l = blockIdx (stretched 1) :=
        Fin.ext (by simp [stretched, blockIdx, h0])
      rw [hl, ← hM_stretched 1, hspace_stretched 1, finrank_span_singleton_single]
    · by_cases h1 : l.val = n + 1
      · simp only [h1, or_true, ↓reduceIte]
        have hl : l = blockIdx (stretched 0) :=
          Fin.ext (by simp [stretched, blockIdx, h1])
        rw [hl, ← hM_stretched 0, hspace_stretched 0, finrank_span_singleton_single]
      · simp only [h0, h1, or_self, ↓reduceIte]
        let k : Fin n := ⟨l.val - 1, by omega⟩
        have hl : l = k.succ.castSucc := Fin.ext (by simp [k]; omega)
        rw [hl, ← hM_interior k, hspace_interior k, finrank_span_pair_single (by simp [basis])]
  -- 5. Interior 2x2 block `K k B` formula, eigenvalues, and strict ordering
  have hm_abs : ∀ k : Fin n, |m k| ≤ I - 1 / 2 := by
    intro k
    rw [abs_le]
    have hk1 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
    have hk2 : (k.val : ℝ) ≤ (n : ℝ) - 1 := by
      have : (k.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast k.isLt
      linarith
    dsimp [m, I]
    constructor <;> linarith
  have hα_lt : ∀ k : Fin n, |2 * m k / (2 * I + 1)| < 1 := by
    intro k
    rw [abs_div, abs_of_pos h2I1_pos, div_lt_one h2I1_pos, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hm_abs k]
  have hK_eq : ∀ (k : Fin n) (B : ℝ),
      K k B = !![((c k B + z k B : ℝ) : ℂ), (q k : ℂ);
        (q k : ℂ), ((c k B - z k B : ℝ) : ℂ)] := by
    intro k B
    have hrad_id : ((n : ℝ) - (k.val : ℝ)) * ((k.val : ℝ) + 1) = (I + 1 / 2) ^ 2 - m k ^ 2 := by
      dsimp [I, m]; ring
    have hsqrt_eq : Real.sqrt ((n : ℝ) - (k.val : ℝ)) * Real.sqrt ((k.val : ℝ) + 1) =
        Real.sqrt ((I + 2⁻¹) ^ 2 - m k ^ 2) := by
      rw [← Real.sqrt_mul (sub_nonneg.mpr (by exact_mod_cast k.isLt.le))]
      congr 1; dsimp [I, m]; ring
    ext a b
    fin_cases a <;> fin_cases b
    · dsimp [K, H, dot, Iz, JZ, Z, R, Jz, Jp, basis, c, z, m, I]
      simp [Matrix.cons_val_fin_one]
      ring
    · have hne : k.castSucc ≠ k.succ := by simp [Fin.ext_iff]
      have hsq : ((Real.sqrt ((n : ℝ) - (k.val : ℝ)) : ℂ) *
          (Real.sqrt ((k.val : ℝ) + 1) : ℂ)) =
          (Real.sqrt ((I + 2⁻¹) ^ 2 - m k ^ 2) : ℂ) := by
        rw [← Complex.ofReal_mul, hsqrt_eq]
      simp [K, H, dot, Iz, JZ, Z, R, Jz, Jp, basis, q, hne, Function.swap]
      linear_combination (A : ℂ) * (1 / 2) * hsq
    · have hne : k.succ ≠ k.castSucc := by simp [Fin.ext_iff]
      simp [K, H, dot, Iz, JZ, Z, R, Jz, Jp, basis, q, hne, hrad_id, Function.swap]
      ring
    · dsimp [K, H, dot, Iz, JZ, Z, R, Jz, Jp, basis, c, z, m, I]
      simp [Matrix.cons_val_fin_one]
      ring
  have hc_eq : ∀ (k : Fin n) (B : ℝ), c k B = -Δ / (2 * (2 * I + 1)) - gI * μ * m k * B := by
    intro k B; dsimp [c, Δ]; field_simp [h2I1_pos.ne']; ring
  have hzq_sq : ∀ (k : Fin n) (B : ℝ),
      z k B ^ 2 + q k ^ 2 = (Δ / 2 * rad k (x B)) ^ 2 := by
    intro k B
    have harg_nonneg : 0 ≤ (I + 1 / 2) ^ 2 - m k ^ 2 := by
      have hm := abs_le.mp (hm_abs k)
      nlinarith
    have hrad_nonneg : 0 ≤ 1 + 4 * m k / (2 * I + 1) * x B + x B ^ 2 := by
      have h := rad_arg_pos (hα_lt k) (x B)
      linarith [show 2 * (2 * m k / (2 * I + 1)) * x B = 4 * m k / (2 * I + 1) * x B by ring]
    dsimp only [rad, q]
    rw [mul_pow, mul_pow, Real.sq_sqrt hrad_nonneg, Real.sq_sqrt harg_nonneg]
    dsimp [z, x, Δ]
    field_simp [hA.ne', h2I1_pos.ne', (show I + 1 / 2 ≠ 0 by linarith)]
    ring
  have hrad_pos : ∀ (k : Fin n) (t : ℝ), 0 < rad k t := by
    intro k t
    dsimp [rad]
    apply Real.sqrt_pos.mpr
    have h := rad_arg_pos (hα_lt k) t
    linarith [show 2 * (2 * m k / (2 * I + 1)) * t = 4 * m k / (2 * I + 1) * t by ring]
  have hE_lt : ∀ (k : Fin n) (B : ℝ), E k 1 B < E k 0 B := by
    intro k B; dsimp [E, s]; nlinarith [hrad_pos k (x B)]
  have hK_eigs : ∀ (k : Fin n) (B : ℝ) (ε : ℂ),
      Module.End.HasEigenvalue (toLin' (K k B)) ε ↔ ∃ a : Fin 2, ε = (E k a B : ℂ) := by
    intro k B ε
    rw [hK_eq k B, hasEigenvalue_two_by_two_symm, hzq_sq k B]
    have hsq : (ε - (c k B : ℂ)) ^ 2 = (((Δ / 2 * rad k (x B) : ℝ) : ℂ) ^ 2) ↔
        ε - (c k B : ℂ) = ((Δ / 2 * rad k (x B) : ℝ) : ℂ) ∨
        ε - (c k B : ℂ) = -((Δ / 2 * rad k (x B) : ℝ) : ℂ) := sq_eq_sq_iff_eq_or_eq_neg
    rw [Complex.ofReal_pow, hsq, Fin.exists_fin_two]
    have hE0 : (E k 0 B : ℂ) = (c k B : ℂ) + ((Δ / 2 * rad k (x B) : ℝ) : ℂ) := by
      have : E k 0 B = c k B + Δ / 2 * rad k (x B) := by
        dsimp [E, s]; rw [hc_eq k B]; ring
      exact_mod_cast this
    have hE1 : (E k 1 B : ℂ) = (c k B : ℂ) - ((Δ / 2 * rad k (x B) : ℝ) : ℂ) := by
      have : E k 1 B = c k B - Δ / 2 * rad k (x B) := by
        dsimp [E, s]; rw [hc_eq k B]; ring
      exact_mod_cast this
    rw [hE0, hE1]
    constructor
    · rintro (h | h)
      · left; linear_combination h
      · right; linear_combination h
    · rintro (h | h)
      · left; linear_combination h
      · right; linear_combination h
  -- 6. Zero-field values & derivatives
  have hrad_zero : ∀ k : Fin n,
      rad k 0 = 1 ∧ HasDerivAt (rad k) (2 * m k / (2 * I + 1)) 0 := by
    intro k
    refine ⟨by dsimp [rad]; norm_num, ?_⟩
    have hpoly : HasDerivAt (fun t : ℝ => 1 + 4 * m k / (2 * I + 1) * t + t ^ 2)
        (4 * m k / (2 * I + 1)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + 4 * m k / (2 * I + 1) * t)
          (0 + 4 * m k / (2 * I + 1) * 1) 0 :=
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
          ((hasDerivAt_id (0 : ℝ)).const_mul (4 * m k / (2 * I + 1)))
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
        hasDerivAt_pow 2 (0 : ℝ)
      convert h1.add h2 using 1
      norm_num
    have hsqrt := hpoly.sqrt (by norm_num)
    convert hsqrt using 1
    norm_num [Real.sqrt_one]; ring
  have hE_zero : ∀ (k : Fin n) (a : Fin 2),
      E k a 0 = -Δ / (2 * (2 * I + 1)) + s a * Δ / 2 ∧
      HasDerivAt (E k a) ((-gI + s a * (gJ + gI) / (2 * I + 1)) * μ * m k) 0 := by
    intro k a
    refine ⟨?_, ?_⟩
    · have hx0 : x 0 = 0 := by dsimp [x]; ring
      dsimp only [E]
      rw [hx0, (hrad_zero k).1]
      ring
    · have hx0 : x 0 = 0 := by dsimp [x]; ring
      have hx_deriv : HasDerivAt x ((gJ + gI) * μ / Δ) 0 := by
        have h : x = fun B => ((gJ + gI) * μ / Δ) * B := by funext B; dsimp [x]; ring
        rw [h]
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul ((gJ + gI) * μ / Δ)
      have hrad_comp : HasDerivAt (fun B => rad k (x B))
          (2 * m k / (2 * I + 1) * ((gJ + gI) * μ / Δ)) 0 := by
        have h := (hrad_zero k).2; rw [← hx0] at h; exact h.comp 0 hx_deriv
      have hlin : HasDerivAt (fun B => -Δ / (2 * (2 * I + 1)) - gI * μ * m k * B)
          (-(gI * μ * m k)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (gI * μ * m k)).const_sub
          (-Δ / (2 * (2 * I + 1)))
      have htot := hlin.add (hrad_comp.const_mul (s a * Δ / 2))
      convert htot using 1
      field_simp [hΔ_pos.ne', h2I1_pos.ne']
  -- 7. High-field asymptotics
  have hasymp : ∀ k : Fin n,
      Tendsto (fun t : ℝ => rad k t - |t| - 2 * m k / (2 * I + 1) * Real.sign t)
        (Filter.comap (fun t : ℝ => |t|) atTop) (𝓝 0) ∧
      Tendsto (fun t : ℝ => (t + 2 * m k / (2 * I + 1)) / rad k t - Real.sign t)
        (Filter.comap (fun t : ℝ => |t|) atTop) (𝓝 0) ∧
      Tendsto (fun t : ℝ => (2 * q k / Δ) / rad k t)
        (Filter.comap (fun t : ℝ => |t|) atTop) (𝓝 0) := by
    intro k
    let α : ℝ := 2 * m k / (2 * I + 1)
    have hrad_eq : ∀ t, rad k t = Real.sqrt (1 + 2 * α * t + t ^ 2) := fun t => by
      dsimp [rad, α]; congr 1; ring
    have h1 := rad_asymptotic_diff (hα_lt k)
    have h2 := rad_asymptotic_diag (hα_lt k)
    have h3 := tendsto_const_nhds (x := 2 * q k / Δ).div_atTop (rad_tendsto_atTop (hα_lt k))
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hrad_eq] using h1
    · simpa only [hrad_eq] using h2
    · simpa only [hrad_eq] using h3
  -- 8. Assemble all conjuncts
  refine ⟨hI_pos, hΔ_pos, hfinrank_total, hComm, hFz_eigs, hfinrank_l, hDirectSum, hInv, ?_, ?_,
    fun B ε => hasEigenvalue_of_blockDiag (H B) (fun a => ES a B) (fun k a => E k a B)
      (hH_block B) (fun a => hES_eig a B) (fun k => hK_eigs k B) ε,
    hrad_zero, hE_zero, hasymp⟩
  · intro a
    exact ⟨hspace_stretched a, by rw [hspace_stretched a, finrank_span_singleton_single], hES_eig a⟩
  · intro k
    refine ⟨hm_abs k, hspace_interior k,
      by rw [hspace_interior k, finrank_span_pair_single (by simp [basis])], fun B => ?_⟩
    exact ⟨hK_eq k B, hE_lt k B, hK_eigs k B⟩

end WantedExt.Physics
