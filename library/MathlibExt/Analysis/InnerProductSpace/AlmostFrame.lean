/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximation by nearly orthonormal vectors

`AlmostFrame.unit_coefficient_approximation` approximates unit vectors in a subspace by
linear combinations with unit coefficient vector.
-/

@[expose] public section

namespace AlmostFrame

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

-- A nonzero kernel vector works as well as a preimage: zero lies on every ray.
private theorem exists_projected_sameRay (E : Submodule ℝ H) {k : ℕ}
    (hd : Module.finrank ℝ E = k) (v : Fin k → H) (u : H) (hu : u ∈ E) (h1 : ‖u‖ = 1) :
    ∃ a : Fin k → ℝ, ∑ i, a i ^ 2 = 1 ∧ SameRay ℝ u (E.starProjection (∑ i, a i • v i)) := by
  let T : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E := E.orthogonalProjectionOnto.toLinearMap.comp
    ((Fintype.linearCombination ℝ v).comp (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toLinearMap)
  let w : E := ⟨u, hu⟩
  have hex : ∃ b, b ≠ 0 ∧ SameRay ℝ w (T b) := by
    by_cases hi : Function.Injective T
    · have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = Module.finrank ℝ E := by
        rw [finrank_euclideanSpace_fin, hd]
      obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi w
      refine ⟨b, ?_, by rw [hb]⟩
      rintro rfl
      have hw : ‖w‖ = 1 := h1
      simp [← hb] at hw
    · obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (mt LinearMap.ker_eq_bot.mp hi)
      refine ⟨b, hb0, ?_⟩
      rw [LinearMap.mem_ker.mp hb]
      exact SameRay.zero_right _
  obtain ⟨b, hb, hr⟩ := hex
  let a := NormedSpace.normalize b
  refine ⟨a, ?_, ?_⟩
  · rw [← EuclideanSpace.real_norm_sq_eq a, NormedSpace.norm_normalize hb, one_pow]
  · have ha : SameRay ℝ w (T a) := by
      rw [show a = ‖b‖⁻¹ • b from rfl, map_smul]
      exact hr.nonneg_smul_right (by positivity)
    exact ha.map E.subtype

-- The diagonal terms need the same error estimate as the off-diagonal terms.
omit [FiniteDimensional ℝ H] in
private theorem norm_defect {k : ℕ} (v : Fin k → H) {κ : ℝ}
    (hg : ∀ i j, |⟪v i, v j⟫_ℝ - (if i = j then 1 else 0)| ≤ κ)
    (a : Fin k → ℝ) (ha : ∑ i, a i ^ 2 = 1) :
    |‖∑ i, a i • v i‖ - 1| ≤ (∑ i, |a i|) ^ 2 * κ := by
  let x := ∑ i, a i • v i
  have expand : ‖x‖ ^ 2 - 1 =
      ∑ i, ∑ j, a i * a j * (⟪v i, v j⟫_ℝ - (if i = j then 1 else 0)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · unfold x
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [real_inner_smul_left]
      simp only [inner_sum, real_inner_smul_right, Finset.mul_sum, mul_assoc]
    · simpa [mul_ite, sq] using ha.symm
  calc
    |‖x‖ - 1| ≤ |‖x‖ - 1| * (‖x‖ + 1) :=
      le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_left (norm_nonneg _))
    _ = |‖x‖ ^ 2 - 1| := by
      rw [show ‖x‖ ^ 2 - 1 = (‖x‖ - 1) * (‖x‖ + 1) by ring, abs_mul,
        abs_of_nonneg (show 0 ≤ ‖x‖ + 1 by positivity)]
    _ ≤ ∑ i, ∑ j, |a i| * |a j| * κ := by
      rw [expand]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hg i j) (by positivity)
    _ = _ := by rw [sq, Finset.sum_mul_sum]; simp_rw [Finset.sum_mul]

/-- **Approximation by nearly orthonormal vectors.** In a finite-dimensional real inner product
space let `E` have dimension `k ≥ 1`. Suppose each of `k` vectors is within `ρ` of its orthogonal
projection onto `E` and each entry of their Gram matrix is within `κ` of the corresponding
identity entry, with both tolerances nonnegative. Every unit vector in `E` is within
`9 * k * (ρ + κ)` of a linear combination whose coefficients have sum of squares one.

The statement and proof are derived here. The reference gives background on projecting
restricted eigenfunctions.

Source: [J. Calder and N. García Trillos, *Improved spectral convergence rates for graph
Laplacians on ε-graphs and k-NN graphs* (arXiv:1910.13476v2, §4.1, pp. 27–29)][calder2022improved]
(not read; unverified). -/
theorem unit_coefficient_approximation (E : Submodule ℝ H) (k : ℕ)
    (hd : Module.finrank ℝ E = k) (hk : 1 ≤ k) (v : Fin k → H) (ρ κ : ℝ)
    (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ) (hp : ∀ i, ‖v i - E.starProjection (v i)‖ ≤ ρ)
    (hg : ∀ i j, |⟪v i, v j⟫_ℝ - (if i = j then 1 else 0)| ≤ κ) :
    ∀ u ∈ E, ‖u‖ = 1 → ∃ a : Fin k → ℝ, ∑ i, a i ^ 2 = 1 ∧
      ‖u - ∑ i, a i • v i‖ ≤ 9 * k * (ρ + κ) := by
  intro u hu h1
  obtain ⟨a, ha, hray⟩ := exists_projected_sameRay E hd v u hu h1
  refine ⟨a, ha, ?_⟩
  let x := ∑ i, a i • v i
  have hsq : (∑ i, |a i|) ^ 2 ≤ (k : ℝ) := by
    simpa only [Finset.card_univ, Fintype.card_fin, sq_abs, ha, mul_one] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |a i|))
  have hsum : ∑ i, |a i| ≤ (k : ℝ) := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact le_of_sq_le_sq (hsq.trans (by nlinarith)) (by positivity)
  have hnorm : |‖x‖ - 1| ≤ k * κ :=
    (norm_defect v hg a ha).trans (mul_le_mul_of_nonneg_right hsq hκ)
  have herr : ‖x - E.starProjection x‖ ≤ k * ρ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum hρ)
    simp only [x, map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hp i) (abs_nonneg _)
  calc
    ‖u - x‖ ≤ ‖u - E.starProjection x‖ + ‖E.starProjection x - x‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (k * κ + k * ρ) + k * ρ := by
      rw [hray.norm_sub, h1, norm_sub_rev (E.starProjection x) x]
      refine add_le_add ((abs_sub_le _ ‖x‖ _).trans (add_le_add ?_ ?_)) herr
      · rwa [abs_sub_comm]
      · exact (abs_norm_sub_norm_le _ _).trans herr
    _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hρ,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hκ]

/-- In a finite-dimensional real inner product space, any family with fewer vectors than the
size of a basis of `E` misses a unit vector of `E`: it is orthogonal to every member and at
distance at least one from every linear combination. -/
theorem exists_unit_orthogonal_of_lt_finrank (E : Submodule ℝ H) (m : ℕ)
    (hm : m < Module.finrank ℝ E) (v : Fin m → H) :
    ∃ u ∈ E, ‖u‖ = 1 ∧ (∀ i, ⟪u, v i⟫_ℝ = 0) ∧ ∀ a : Fin m → ℝ, 1 ≤ ‖u - ∑ i, a i • v i‖ := by
  let T : E →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi fun i => (innerₗ H (v i)).comp E.subtype
  have hker : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_pi, Fintype.card_fin]
    exact hm)
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let u := NormedSpace.normalize b
  have h1 : ‖(u : H)‖ = 1 := NormedSpace.norm_normalize (x := b) hb0
  have horth (i) : ⟪(u : H), v i⟫_ℝ = 0 := by
    have hu : T u = 0 := by rw [show u = ‖b‖⁻¹ • b from rfl, map_smul, LinearMap.mem_ker.mp hb,
      smul_zero]
    rw [real_inner_comm]
    exact congrFun hu i
  refine ⟨u, u.property, h1, horth, fun a => ?_⟩
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real, h1, inner_sum]
  simp only [real_inner_smul_right, horth, mul_zero, Finset.sum_const_zero, sub_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

end AlmostFrame
