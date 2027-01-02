/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.QuadricParameters
public import MathlibExt.NumberTheory.Rat.LocalGlobal
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weak approximation on a positive ternary quadric
-/

open Matrix Rat Rat.Place

namespace NumberTheory.QuadraticForms.Internal.Quadric

variable {T : Matrix (Fin 3) (Fin 3) ℤ}

private theorem perpendicular (ht : T.PosDef) (a : Fin 3 → ℚ) :
    ∃ c : Fin 3 → ℚ, product T c c ≠ 0 ∧ product T c a = 0 := by
  let u := (T.map fun z => (z : ℚ)) *ᵥ a
  obtain ⟨x, y, hxy, he⟩ : ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ (x : ℚ) * u 0 + y * u 1 = 0 := by
    by_cases h : u 0 = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h]⟩
    refine ⟨(u 1).num * (u 0).den, -((u 0).num * (u 1).den), Or.inr ?_, ?_⟩
    · exact neg_ne_zero.mpr
        (mul_ne_zero (Rat.num_ne_zero.mpr h) (by exact_mod_cast (u 1).den_ne_zero))
    · push_cast
      rw [← Rat.mul_den_eq_num, ← Rat.mul_den_eq_num]
      ring
  let c : Fin 3 → ℤ := ![x,y,0]
  have hn : c ≠ 0 := by
    intro hz
    exact hxy.elim (fun h => h (congrFun hz 0)) (fun h => h (congrFun hz 1))
  refine ⟨fun i => (c i : ℚ), ?_, ?_⟩
  · have hp := ht.dotProduct_mulVec_pos hn
    rw [star_trivial] at hp
    have hc : product T (fun i => (c i : ℚ)) (fun i => (c i : ℚ)) =
        ((c ⬝ᵥ T *ᵥ c : ℤ) : ℚ) := by
      simp only [product, dotProduct, mulVec, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
    rw [hc]
    exact_mod_cast hp.ne'
  · change (fun i => (c i : ℚ)) ⬝ᵥ u = 0
    simpa [c, dotProduct, Fin.sum_univ_three] using he

private theorem choose_close (S : Finset Place)
    (r : (v : S) → Bool → Fin 3 → CompletedField v.1)
    (e : S → ℝ) (he : ∀ v, 0 < e v) :
    ∃ t : Bool → Fin 3 → ℚ, ∀ v : S, dist (fun b => embedding v.1 ∘ t b) (r v) < e v := by
  have hc (b : Bool) (i : Fin 3) : ∃ q : ℚ, ∀ v : S, dist (embedding v.1 q) (r v b i) < e v := by
    let U : Set ((v : S) → CompletedField v.1) := ⋂ v : S,
      (fun f : (w : S) → CompletedField w.1 => f v) ⁻¹' Metric.ball (r v b i) (e v)
    have hopen : IsOpen U := isOpen_iInter_of_finite fun v =>
      Metric.isOpen_ball.preimage (continuous_apply v)
    have hne : U.Nonempty := ⟨fun v => r v b i,
      Set.mem_iInter.mpr fun v => Metric.mem_ball_self (he v)⟩
    obtain ⟨q, h⟩ := (denseRange_embedding_pi S).exists_mem_open hopen hne
    exact ⟨q, fun v => Set.mem_iInter.mp h v⟩
  choose t ht using hc
  refine ⟨t, fun v => (dist_pi_lt_iff (he v)).mpr fun b => ?_⟩
  exact (dist_pi_lt_iff (he v)).mpr fun i => ht b i v

/- A rational point on a nonzero shell can be moved simultaneously near prescribed local points. -/
public theorem weakApproximation (ht : T.PosDef) {a : Fin 3 → ℚ} {s : ℚ} (hs : s ≠ 0)
    (ha : product T a a = s) (S : Finset Place) (x : (v : S) → Fin 3 → CompletedField v.1)
    (hx : ∀ v, product T (x v) (x v) = embedding v.1 s) (ε : S → ℝ) (hε : ∀ v, 0 < ε v) :
    ∃ y : Fin 3 → ℚ, product T y y = s ∧
      ∀ v : S, dist (embedding v.1 ∘ y) (x v) < ε v := by
  obtain ⟨c, hc, hca⟩ := perpendicular ht a
  have hsym := ht.isHermitian.isSymm
  have paramAt (v : S) : ∃ r : Bool → Fin 3 → CompletedField v.1,
      (∀ b, product T (r b) (r b) ≠ 0) ∧ param T (embedding v.1 ∘ a) r = x v := by
    have ht2 : (2 : CompletedField v.1) ≠ 0 := by
      simpa using (map_ne_zero (embedding v.1)).mpr (two_ne_zero : (2 : ℚ) ≠ 0)
    apply exists_param hsym ht2 (c := embedding v.1 ∘ c)
    · rw [← map_product, ha]; exact (map_ne_zero _).mpr hs
    · rw [← map_product]; exact (map_ne_zero _).mpr hc
    · rw [← map_product, hca, map_zero]
    · rw [hx, ← map_product, ha]
  choose r hr hxr using paramAt
  have cont (v : S) := Metric.continuousAt_iff.mp
    (continuousAt_param (embedding v.1 ∘ a) (r v) (hr v)) (ε v) (hε v)
  choose δ hδ hnear using cont
  obtain ⟨t, ht'⟩ := choose_close S r δ hδ
  refine ⟨param T a t, (param_value hsym _ _).trans ha, fun v => ?_⟩
  rw [map_param, ← hxr v]
  exact hnear v (ht' v)

end NumberTheory.QuadraticForms.Internal.Quadric
