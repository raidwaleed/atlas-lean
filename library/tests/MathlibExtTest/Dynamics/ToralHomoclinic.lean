/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.ToralHomoclinic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests of the stable projection formula for toral homoclinic points

The matrix `A = [[2, 1], [1, 1]]` has the eigenvalues `a = (3 - √5) / 2` and `b = (3 + √5) / 2`,
with `0 < a < 1 < b` and `a b = 1`. The projection onto the stable line along the unstable one is
`P = (A - b I) / (a - b)`.

* For every point `x` of the torus, `x` is homoclinic to `0` under the automorphism of `A` exactly
  when `x` is the class of `P m` for an integer vector `m`.
-/

public section

open Filter
open MathlibExt.Dynamics.StableUnstableManifoldsWanted.Dynamics.StableUnstableManifoldsProblem
open WantedExt.Dynamics.ToralHomoclinicWanted
open scoped Matrix Topology

namespace MathlibExtTest.Dynamics.ToralHomoclinic

/-- The matrix `[[2, 1], [1, 1]]`. -/
private def A : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 1]

/-- Its real cast. -/
private noncomputable def Aℝ : Matrix (Fin 2) (Fin 2) ℝ := A.map (Int.cast : ℤ → ℝ)

/-- The action on the plane. -/
private noncomputable def L : E 2 →L[ℝ] E 2 := (Matrix.toEuclideanLin Aℝ).toContinuousLinearMap

/-- The action of the inverse matrix. -/
private noncomputable def Linv : E 2 →L[ℝ] E 2 :=
  (Matrix.toEuclideanLin Aℝ⁻¹).toContinuousLinearMap

private lemma cast_eq : Aℝ = !![2, 1; 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Aℝ, A]

private lemma inv_eq : Aℝ⁻¹ = !![1, -1; -1, 2] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [cast_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

private lemma L_apply (v : E 2) : L v 0 = 2 * v 0 + v 1 ∧ L v 1 = v 0 + v 1 := by
  constructor <;> change (Aℝ *ᵥ v.ofLp) _ = _ <;> rw [cast_eq] <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma Linv_apply (v : E 2) : Linv v 0 = v 0 - v 1 ∧ Linv v 1 = -v 0 + 2 * v 1 := by
  constructor <;> change (Aℝ⁻¹ *ᵥ v.ofLp) _ = _ <;> rw [inv_eq] <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

private lemma hyperbolic_L : IsHyperbolicLinear L := by
  intro z hz h1
  have h2 : (Aℝ.charpoly.map (algebraMap ℝ ℂ)).eval z = 0 := by
    have h3 := (Polynomial.mem_roots'.1 hz).2
    change ((Matrix.toEuclideanLin Aℝ).charpoly.map (algebraMap ℝ ℂ)).IsRoot z at h3
    rwa [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin] at h3
  rw [Matrix.charpoly_fin_two, cast_eq] at h2
  simp [Matrix.trace_fin_two, Matrix.det_fin_two] at h2
  -- `z² + 1 = 3 z` is impossible for `|z| = 1`
  have h4 : ‖(3 : ℂ) * z‖ ≤ ‖z ^ 2‖ + ‖(1 : ℂ)‖ := by
    rw [show (3 : ℂ) * z = z ^ 2 + 1 by linear_combination -h2]
    exact norm_add_le _ _
  norm_num [h1] at h4

/-- The stable eigenvalue. -/
private noncomputable def a : ℝ := (3 - √5) / 2

/-- The unstable eigenvalue. -/
private noncomputable def b : ℝ := (3 + √5) / 2

private lemma sq_five : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)

private lemma a_mem : 0 < a ∧ a < 1 := by
  have h1 : √5 < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h2 : 1 < √5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  constructor <;> rw [a] <;> linarith

private lemma sub_ne : a - b ≠ 0 := by
  have : a - b = -√5 := by rw [a, b]; ring
  rw [this]
  exact neg_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num))

private lemma char_a : a * a = 3 * a - 1 := by
  rw [a]
  linear_combination (1 / 4) * sq_five

private lemma char_b : b * b = 3 * b - 1 := by
  rw [b]
  linear_combination (1 / 4) * sq_five

private lemma mul_ab : a * b = 1 := by
  rw [a, b]
  linear_combination (-1 / 4) * sq_five

private lemma add_ab : a + b = 3 := by
  rw [a, b]
  ring

/-- The projection `(A - b) / (a - b)`. -/
private noncomputable def P : E 2 →ₗ[ℝ] E 2 :=
  (a - b)⁻¹ • ((L : E 2 →ₗ[ℝ] E 2) - b • LinearMap.id)

private lemma P_apply (v : E 2) : P v = (a - b)⁻¹ • (L v - b • v) := rfl

private lemma L_P (v : E 2) : L (P v) = a • P v := by
  have h1 : L (L v) = 3 • L v - v := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    · change L (L v) 0 = 3 • L v 0 - v 0
      rw [(L_apply (L v)).1, (L_apply v).1, (L_apply v).2, nsmul_eq_mul]
      push_cast
      ring
    · change L (L v) 1 = 3 • L v 1 - v 1
      rw [(L_apply (L v)).2, (L_apply v).1, (L_apply v).2, nsmul_eq_mul]
      push_cast
      ring
  rw [P_apply, map_smul, map_sub, map_smul, h1, smul_comm a]
  congr 1
  rw [smul_sub, smul_smul, mul_ab, one_smul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, ← add_ab,
    add_smul]
  abel

private lemma sub_P (v : E 2) : v - P v = (a - b)⁻¹ • (a • v - L v) := by
  have h1 : v = (a - b)⁻¹ • ((a - b) • v) := by rw [smul_smul, inv_mul_cancel₀ sub_ne, one_smul]
  nth_rw 1 [h1]
  rw [P_apply, ← smul_sub]
  congr 1
  rw [sub_smul]
  abel

private lemma Linv_L (v : E 2) : Linv (L v) = v := by
  refine PiLp.ext fun i => ?_
  fin_cases i
  · change Linv (L v) 0 = v 0
    rw [(Linv_apply _).1, (L_apply v).1, (L_apply v).2]
    ring
  · change Linv (L v) 1 = v 1
    rw [(Linv_apply _).2, (L_apply v).1, (L_apply v).2]
    ring

private lemma Linv_sub_P (v : E 2) : Linv (v - P v) = a • (v - P v) := by
  have h1 : Linv v = 3 • v - L v := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    · change Linv v 0 = 3 • v 0 - L v 0
      rw [(Linv_apply v).1, (L_apply v).1, nsmul_eq_mul]
      push_cast
      ring
    · change Linv v 1 = 3 • v 1 - L v 1
      rw [(Linv_apply v).2, (L_apply v).2, nsmul_eq_mul]
      push_cast
      ring
  rw [sub_P, map_smul, map_sub, map_smul, Linv_L, h1, smul_comm a]
  congr 1
  rw [smul_sub, smul_sub, smul_smul, char_a, sub_smul, one_smul, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, Nat.cast_ofNat, mul_comm a 3]
  abel

private lemma tendsto_pow (G : E 2 →L[ℝ] E 2) {v : E 2} (h : G v = a • v) :
    Tendsto (fun j : ℕ => (G ^ j) v) atTop (𝓝 0) := by
  have h1 : ∀ j : ℕ, (G ^ j) v = a ^ j • v := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, one_smul]; rfl
    | succ j ih =>
      have h2 : (G ^ (j + 1)) v = G ((G ^ j) v) := by rw [pow_succ']; rfl
      rw [h2, ih, map_smul, h, smul_smul, pow_succ]
  simp only [h1]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one a_mem.1.le a_mem.2).smul_const v

example (T : Equiv.Perm (Fin 2 → UnitAddCircle))
    (hT : ∀ v : E 2, T (fun i => ((v i : ℝ) : UnitAddCircle)) =
      fun i => ((L v i : ℝ) : UnitAddCircle)) (x : Fin 2 → UnitAddCircle) :
    Tendsto (fun j : ℤ => (T ^ j) x) cofinite (𝓝 0) ↔
      ∃ m : Fin 2 → ℤ, x = fun i =>
        ((P (WithLp.toLp 2 fun k => (m k : ℝ)) i : ℝ) : UnitAddCircle) :=
  toral_homoclinic_iff_stable_projection 2 le_rfl A
    ((Matrix.isUnit_iff_isUnit_det _).2 (by rw [A, Matrix.det_fin_two_of]; norm_num))
    L Linv rfl rfl hyperbolic_L T hT P
    (fun v => ⟨tendsto_pow L (L_P v), tendsto_pow Linv (Linv_sub_P v)⟩) x

end MathlibExtTest.Dynamics.ToralHomoclinic
