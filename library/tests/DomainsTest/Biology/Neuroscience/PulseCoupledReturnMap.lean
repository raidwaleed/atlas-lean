/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.PulseCoupledReturnMap
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Two-class return maps

Use the strictly concave quadratic state function `f(x) = (3x - x²)/2` and its inverse on
`[0, 1]`. A pulse of strength `1/5` sends advanced phase `2/5` to phase `3/5`. This gives
a nonabsorbing orbit for two singletons and for a singleton coupled to a synchronized pair.
-/

namespace PulseCoupledReturnMapTest

open WantedExt.Biology.Neuroscience.PulseCoupledSynchronyWanted
open WantedExt.Biology.Neuroscience.PulseCoupledReturnMapWanted

private noncomputable def state (x : ℝ) : ℝ := (3 * x - x ^ 2) / 2

private noncomputable def phase (y : ℝ) : ℝ := (3 - √(9 - 8 * y)) / 2

private theorem state_deriv (x : ℝ) : HasDerivAt state ((3 - 2 * x) / 2) x := by
  unfold state
  simpa using (((hasDerivAt_id x).const_mul 3).sub ((hasDerivAt_id x).pow 2)).div_const 2

private theorem stateFunction : StateFunction state phase where
  contDiffOn := by unfold state; fun_prop
  map_zero := by norm_num [state]
  map_one := by norm_num [state]
  deriv_pos x hx := by
    rw [(state_deriv x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
    linarith [hx.2]
  deriv2_neg x hx := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (by unfold state; fun_prop) hx, iteratedDeriv_succ, iteratedDeriv_one]
    rw [show deriv state = fun y => (3 - 2 * y) / 2 from funext fun y => (state_deriv y).deriv]
    have hd := (((hasDerivAt_id x).const_mul 2).const_sub 3).div_const 2
    simp only [id_eq] at hd
    rw [hd.deriv]
    norm_num
  inv_mem y hy := by
    have hs := Real.sq_sqrt (show 0 ≤ 9 - 8 * y by linarith [hy.2])
    have hp := Real.sqrt_nonneg (9 - 8 * y)
    exact ⟨by unfold phase; nlinarith [hy.1], by unfold phase; nlinarith [hy.2]⟩
  f_g y hy := by
    have hs := Real.sq_sqrt (show 0 ≤ 9 - 8 * y by linarith [hy.2])
    unfold state phase
    nlinarith
  g_f x hx := by
    have hnonneg : 0 ≤ 3 - 2 * x := by linarith [hx.2]
    unfold state phase
    rw [show 9 - 8 * ((3 * x - x ^ 2) / 2) = (3 - 2 * x) ^ 2 by ring,
      Real.sqrt_sq hnonneg]
    ring

private def pairClass (i : Fin 3) : Fin 2 := if i = 2 then 1 else 0

private theorem pairClass_surjective : Function.Surjective pairClass := by
  intro j
  fin_cases j
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

private theorem two_singletons : Set.MapsTo (returnMap (N := 2) state phase (fun _ => 1 / 5) 2)
    (noAbsorptionSet state phase (fun _ => 1 / 5) id 0) (firingSection id 0) ∧
    Set.InjOn (returnMap (N := 2) state phase (fun _ => 1 / 5) 2)
      (noAbsorptionSet state phase (fun _ => 1 / 5) id 0) :=
  mapsTo_injOn_returnMap (N := 2) (K := 2) (hN := by decide) (hK := by decide)
    (f := state) (g := phase) (hfg := stateFunction) (s := fun _ => 1 / 5)
    (hs := fun _ _ => by norm_num) (part := id) (hsurj := Function.surjective_id) (c₀ := 0)

private theorem synchronized_pair : Set.MapsTo (returnMap (N := 3) state phase (fun _ => 1 / 5) 2)
    (noAbsorptionSet state phase (fun _ => 1 / 5) pairClass 1) (firingSection pairClass 1) ∧
    Set.InjOn (returnMap (N := 3) state phase (fun _ => 1 / 5) 2)
      (noAbsorptionSet state phase (fun _ => 1 / 5) pairClass 1) :=
  mapsTo_injOn_returnMap (N := 3) (K := 2) (hN := by decide) (hK := by decide)
    (f := state) (g := phase) (hfg := stateFunction) (s := fun _ => 1 / 5)
    (hs := fun _ _ => by norm_num) (part := pairClass) (hsurj := pairClass_surjective) (c₀ := 1)

private theorem fire_two_levels {N : ℕ} [Nonempty (Fin N)] {φ : Fin N → ℝ}
    (hφ : ∀ i, φ i = 0 ∨ φ i = 3 / 5) (hm : ∃ i, φ i = 3 / 5) :
    fire state phase (fun _ => 1 / 5) φ = fun i => 3 / 5 - φ i := by
  obtain ⟨m, hm⟩ := hm
  have hub (i) : φ i ≤ 3 / 5 := (hφ i).elim (fun h => by rw [h]; norm_num) Eq.le
  have hmax : (⨆ i, φ i) = 3 / 5 := le_antisymm (ciSup_le hub)
    (le_ciSup_of_le ⟨_, Set.forall_mem_range.mpr hub⟩ m hm.ge)
  have hre := stateFunction.g_f (3 / 5) (by constructor <;> norm_num)
  funext i
  delta fire
  rcases hφ i with hi | hi <;> norm_num [hmax, hi, state] at hre ⊢
  exact hre

private theorem sample_orbit {N : ℕ} [Nonempty (Fin N)] (p : Fin N → Fin 2)
    (hp : Function.Surjective p) (c : Fin 2) :
    (fun i => if p i = c then 0 else 3 / 5 : Fin N → ℝ) ∈
      noAbsorptionSet state phase (fun _ => 1 / 5) p c := by
  let v (j : Fin 2) : ℝ := if j = c then 0 else 3 / 5
  have hvinj : Function.Injective v := by
    intro i j he
    fin_cases c <;> fin_cases i <;> fin_cases j <;> norm_num [v] at *
  have hvalues (i) : v (p i) = 0 ∨ v (p i) = 3 / 5 := by simp only [v]; split <;> simp
  have hmax : ∃ i, v (p i) = 3 / 5 := by
    obtain ⟨i, hi⟩ := hp (c + 1)
    exact ⟨i, by simp [v, hi]⟩
  obtain ⟨m, hm⟩ := hp c
  have hstep : fire state phase (fun _ => 1 / 5) (v ∘ p) = fun i => 3 / 5 - v (p i) :=
    fire_two_levels hvalues hmax
  have hstep' : fire state phase (fun _ => 1 / 5) (fun i => 3 / 5 - v (p i)) = v ∘ p := by
    rw [fire_two_levels]
    · ext i
      simp
    · intro i
      rcases hvalues i with hi | hi <;> simp [hi]
    · exact ⟨m, by simp [v, hm]⟩
  refine ⟨⟨fun i hi => by simp [hi], fun i hi => by norm_num [hi],
    fun i j => hvinj.eq_iff⟩, ?_⟩
  change ∀ t, 1 ≤ t → t ≤ 2 →
    (Set.range ((fire state phase (fun _ => 1 / 5))^[t] (v ∘ p))).ncard = 2
  intro t ht ht'
  rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
  · rw [Function.iterate_one, hstep]
    change (Set.range ((fun j => 3 / 5 - v j) ∘ p)).ncard = 2
    rw [hp.range_comp, Set.ncard_range_of_injective (fun i j hij => hvinj (sub_right_inj.mp hij))]
    simp
  · rw [Function.iterate_succ_apply', Function.iterate_one, hstep, hstep', hp.range_comp,
      Set.ncard_range_of_injective hvinj]
    simp

private theorem singleton_orbit : (fun i : Fin 2 => if i = 0 then 0 else 3 / 5 : Fin 2 → ℝ) ∈
    noAbsorptionSet state phase (fun _ => 1 / 5) id 0 := sample_orbit id Function.surjective_id 0

private theorem paired_orbit : (fun i => if pairClass i = 1 then 0 else 3 / 5 : Fin 3 → ℝ) ∈
    noAbsorptionSet state phase (fun _ => 1 / 5) pairClass 1 :=
  sample_orbit pairClass pairClass_surjective 1

end PulseCoupledReturnMapTest
