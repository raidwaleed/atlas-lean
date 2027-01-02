/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.IndustrialOrganization.GeneralEquilibriumOligopoly
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for the general equilibrium oligopoly with shareholder representation

The economy of the examples has two firms, `T = 1`, the utility
`log (1 + C) - L / 4 - L ^ 2 / 8`, the production function `F L = 3 * L` and fully diversified
owners, `φ = 1`.

* These data satisfy all conditions on an economy, and the weight `λ` is `1`.
* The price `1` and the wage `(1 + Λ) / (4 - Λ - Λ ^ 2)` at the total labor `Λ` are a price
  function. With them, the plan vector `(1/2, 1/2)` is a Cournot–Walras equilibrium in which every
  worker supplies the whole time `1` and consumes `1`, and every owner consumes `2`.
* The labor demands `(1, 1)` are no plan vector: they exceed the hours of the workers.
-/

namespace DomainsTest.Economics.IndustrialOrganization.GeneralEquilibriumOligopoly

open MeasureTheory Set unitInterval Domains.Economics.GeneralEquilibriumOligopoly

private noncomputable def util (C L : ℝ) : ℝ := Real.log (1 + C) - L / 4 - L ^ 2 / 8

private theorem deriv_C {C : ℝ} (hC : C ∈ Ioi (0 : ℝ)) (L : ℝ) :
    deriv (fun x => util x L) C = (1 + C)⁻¹ := by
  have h0 : (1 + C) ≠ 0 := (by linarith [mem_Ioi.1 hC] : (0 : ℝ) < 1 + C).ne'
  have h1 := (((hasDerivAt_id' C).const_add 1).log h0).sub_const (L / 4)
  have h : HasDerivAt (fun x => util x L) (1 + C)⁻¹ C := by
    simpa [util] using h1.sub_const (L ^ 2 / 8)
  exact h.deriv

private theorem deriv_L (C L : ℝ) : deriv (util C) L = -(1 / 4) - L / 4 := by
  have h1 := (((hasDerivAt_id' L).div_const 4).const_sub (Real.log (1 + C))).fun_sub
    ((hasDerivAt_pow 2 L).div_const 8)
  have h : HasDerivAt (util C) (-(1 / 4) - L / 4) L := by
    refine h1.congr_deriv ?_
    norm_num
    ring
  exact h.deriv

private theorem contDiffOn_util :
    ContDiffOn ℝ 2 (Function.uncurry util) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) := by
  have h : ∀ x ∈ Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1, 1 + x.1 ≠ 0 := fun x hx =>
    (by linarith [mem_Ici.1 hx.1] : (0 : ℝ) < 1 + x.1).ne'
  change ContDiffOn ℝ 2 (fun x : ℝ × ℝ => Real.log (1 + x.1) - x.2 / 4 - x.2 ^ 2 / 8) _
  exact (((contDiffOn_const.add contDiffOn_fst).log h).sub (contDiffOn_snd.div_const 4)).sub
    ((contDiffOn_snd.pow 2).div_const 8)

private noncomputable def economy : Economy 2 where
  T := 1
  U := util
  F l := 3 * l
  φ := 1
  J_pos := two_pos
  T_pos := one_pos
  continuousOn_U := contDiffOn_util.continuousOn
  contDiffOn_U := contDiffOn_util.mono (prod_mono Ioi_subset_Ici_self Ioo_subset_Icc_self)
  U_C_pos C hC L _ := by
    rw [deriv_C hC]
    exact inv_pos.2 (by linarith [mem_Ioi.1 hC])
  U_L_neg C _ L hL := by
    rw [deriv_L]
    linarith [hL.1]
  U_CC_neg C hC L _ := by
    have h0 : 0 < 1 + C := by linarith [mem_Ioi.1 hC]
    have he : (fun x => deriv (fun x' => util x' L) x) =ᶠ[nhds C] fun x => (1 + x)⁻¹ :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hC) fun x hx => deriv_C hx L
    have h : HasDerivAt (fun x : ℝ => (1 + x)⁻¹) (-1 / (1 + C) ^ 2) C :=
      ((hasDerivAt_id' C).const_add 1).fun_inv h0.ne'
    rw [he.deriv_eq, h.deriv]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  U_LL_neg C _ L _ := by
    have h : HasDerivAt (fun y : ℝ => -(1 / 4) - y / 4) (-(1 / 4)) L :=
      ((hasDerivAt_id' L).div_const 4).const_sub _
    simp only [deriv_L]
    rw [h.deriv]
    norm_num
  U_CL_nonpos C hC L _ := by
    simp only [deriv_C hC]
    simp
  contDiffOn_F := contDiffOn_const.mul contDiffOn_id
  F_deriv_pos L hL := by
    have h : HasDerivAt (fun x : ℝ => 3 * x) 3 L := by
      simpa using (hasDerivAt_id' L).const_mul (3 : ℝ)
    rw [h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 L hL)]
    norm_num
  F_zero_nonneg := by norm_num
  φ_mem := by norm_num

private theorem lam_eq : economy.lam = 1 := by
  norm_num [Economy.lam, economy]

/-- The wage of the examples at the total labor `x` in `[0, 1]`. -/
private noncomputable def wage (x : ℝ) : ℝ := (1 + x) / (4 - x - x ^ 2)

private theorem denom_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 < 4 - x - x ^ 2 := by
  nlinarith [hx.1, hx.2]

/-- In the economy of the examples, at the price `1` and the wage `wage x`, for `x` in `[0, 1]`, it
is optimal for a worker to supply `x` and to consume `wage x * x`. -/
private theorem isWorkerOptimal {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    economy.IsWorkerOptimal (wage x) 1 (wage x * x) x := by
  have hd := denom_pos hx
  have hw : 0 ≤ wage x := div_nonneg (by linarith [hx.1]) hd.le
  refine ⟨⟨mul_nonneg hw hx.1, hx, by rw [one_mul]⟩, fun c l hc hl hb => ?_⟩
  rw [one_mul] at hb
  have h1 : 0 < 1 + wage x * x := by linarith [mul_nonneg hw hx.1]
  have e : (1 + wage x * x) * (1 + x) = 4 * wage x := by
    rw [wage]
    field_simp
    ring
  have h2 : Real.log ((1 + c) / (1 + wage x * x)) ≤ (1 + c) / (1 + wage x * x) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) h1)
  rw [Real.log_div (by linarith) h1.ne'] at h2
  have h3 : (1 + c) / (1 + wage x * x) - 1 ≤ (1 + x) / 4 * (l - x) := by
    rw [sub_le_iff_le_add, div_le_iff₀ h1]
    have e2 : ((1 + x) / 4 * (l - x) + 1) * (1 + wage x * x) = 1 + wage x * l := by
      linear_combination (l - x) / 4 * e
    rw [e2]
    linarith
  change util c l ≤ util (wage x * x) x
  unfold util
  nlinarith [sq_nonneg (l - x)]

private theorem sum_mem {L : Fin 2 → ℝ} (hL : L ∈ economy.plans) : L 0 + L 1 ∈ Icc (0 : ℝ) 1 := by
  have h := hL.2
  rw [Fin.sum_univ_two] at h
  exact ⟨add_nonneg (hL.1 0) (hL.1 1), h⟩

/-- The allocation of the examples at the total labor `x` in `[0, 1]`. -/
private noncomputable def alloc (x : ℝ) : Economy.Allocation 2 where
  workerConsumption _ := wage x * x
  labor _ := x
  ownerConsumption _ := 3 * x - wage x * x

private theorem isCompetitiveEquilibrium {L : Fin 2 → ℝ} (hL : L ∈ economy.plans) :
    economy.IsCompetitiveEquilibrium L (wage (L 0 + L 1)) 1 (alloc (L 0 + L 1)) := by
  have hx := sum_mem hL
  refine ⟨div_nonneg (by linarith [hx.1]) (denom_pos hx).le, one_pos,
    fun _ => isWorkerOptimal hx, fun j => ?_, integrable_const _, integrable_const _, ?_, ?_⟩
  · have h : ∑ k ∈ Finset.univ.erase j, economy.φ * economy.profit (wage (L 0 + L 1)) 1 (L k) =
        ∑ k, economy.φ * economy.profit (wage (L 0 + L 1)) 1 (L k) -
          economy.φ * economy.profit (wage (L 0 + L 1)) 1 (L j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      ring
    rw [Economy.wealth, h, Fin.sum_univ_two]
    simp only [alloc, economy, Economy.profit]
    push_cast
    ring
  · simp [alloc, Fin.sum_univ_two]
  · simp only [alloc, economy, Fin.sum_univ_two, integral_const, probReal_univ, one_smul]
    push_cast
    ring

/-- In the economy of the examples, at the price `1` and the wage `wage x`, the sum of the two
profits at the total labor `x` in `[0, 1]` is at most `2`. -/
private theorem profits_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 3 * x - wage x * x ≤ 2 := by
  have h : wage x * x = (x + x ^ 2) / (4 - x - x ^ 2) := by
    rw [wage]
    ring
  rw [h, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (denom_pos hx)]
  nlinarith [mul_nonneg (sq_nonneg (x - 1)) (by linarith [hx.1] : (0 : ℝ) ≤ 3 * x + 8)]

private theorem objective_eq (L : Fin 2 → ℝ) (j : Fin 2) :
    economy.objective (fun L => wage (L 0 + L 1)) (fun _ => 1) L j =
      3 * (L 0 + L 1) - wage (L 0 + L 1) * (L 0 + L 1) := by
  have h : ∑ k ∈ Finset.univ.erase j, economy.profit (wage (L 0 + L 1)) 1 (L k) / 1 =
      ∑ k, economy.profit (wage (L 0 + L 1)) 1 (L k) / 1 -
        economy.profit (wage (L 0 + L 1)) 1 (L j) / 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    ring
  simp only [Economy.objective]
  rw [lam_eq, h, Fin.sum_univ_two]
  simp only [economy, Economy.profit]
  ring

private theorem half_mem : (fun _ => 1 / 2 : Fin 2 → ℝ) ∈ economy.plans :=
  ⟨fun _ => by norm_num, by norm_num [economy]⟩

example : economy.IsCournotWalrasEquilibrium (fun L => wage (L 0 + L 1)) (fun _ => 1) (alloc 1)
    fun _ => 1 / 2 := by
  have h1 : (1 / 2 + 1 / 2 : ℝ) = 1 := by norm_num
  refine ⟨fun L hL => ⟨_, isCompetitiveEquilibrium hL⟩, half_mem, ?_, fun j l hl => ?_⟩
  · simpa only [h1] using isCompetitiveEquilibrium half_mem
  · rw [objective_eq, objective_eq]
    refine (profits_le (sum_mem hl)).trans (le_of_eq ?_)
    norm_num [wage]

example : (alloc 1).workerConsumption 0 = 1 ∧ (alloc 1).labor 0 = 1 ∧
    (alloc 1).ownerConsumption 0 = 2 := by
  norm_num [alloc, wage]

example : (fun _ => 1 : Fin 2 → ℝ) ∉ economy.plans := fun h => by
  have := h.2
  norm_num [economy] at this

end DomainsTest.Economics.IndustrialOrganization.GeneralEquilibriumOligopoly
