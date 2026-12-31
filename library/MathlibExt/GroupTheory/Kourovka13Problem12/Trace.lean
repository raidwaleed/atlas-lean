/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.MeanErgodic

/-!
# Comparing weighted traces along an injective contraction
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open Filter Topology ContinuousLinearMap
open scoped InnerProduct

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/- The complement of `Φ† Φ` is a contraction when `Φ` is a contraction. -/
private theorem norm_one_sub_adjoint_comp_le (Φ : H →L[ℝ] K) (hΦ : ‖Φ‖ ≤ 1) :
    ‖(1 : H →L[ℝ] H) - adjoint Φ ∘L Φ‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  have h₁ : ‖adjoint Φ (Φ x)‖ ≤ ‖Φ x‖ := by
    have h : ‖adjoint Φ‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
    simpa using (adjoint Φ).le_of_opNorm_le h (Φ x)
  have h₂ : inner ℝ x (adjoint Φ (Φ x)) = ‖Φ x‖ ^ 2 := by
    rw [adjoint_inner_right, real_inner_self_eq_norm_sq]
  change ‖x - adjoint Φ (Φ x)‖ ^ 2 ≤ _
  rw [norm_sub_sq_real, h₂]
  have := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  linarith [sq_nonneg ‖Φ x‖]

omit [CompleteSpace H] in
private theorem avg {L : Type*} [Fintype L] (n : ℕ) (W : H → H) (c : L → H) (γ : L → ℝ) :
    ∑ l, γ l * inner ℝ (birkhoffAverage ℝ W _root_.id n (c l)) (c l) =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∑ l, γ l * inner ℝ (W^[k] (c l)) (c l) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [birkhoffAverage, birkhoffSum, real_inner_smul_left, sum_inner, ← Finset.mul_sum]
  simp only [_root_.id]
  ring

/- For an injective contraction `Φ`, suppose the weighted traces of the powers of `1 - Φ† Φ`
and `1 - Φ Φ†` have equal defects from their respective initial values. If the right-hand weights
`β` are nonnegative, the initial trace on the left is at most that on the right. -/
theorem trace_le {I J : Type*} [Fintype I] [Fintype J] (a : I → H) (α : I → ℝ) (b : J → K)
    (β : J → ℝ) (hβ : ∀ j, 0 ≤ β j) (Φ : H →L[ℝ] K) (hΦ : ‖Φ‖ ≤ 1)
    (hinj : ∀ x, Φ x = 0 → x = 0)
    (htr : ∀ n : ℕ,
      ∑ i, α i * inner ℝ (((1 : H →L[ℝ] H) - adjoint Φ ∘L Φ)^[n] (a i)) (a i) -
          ∑ i, α i * inner ℝ (a i) (a i) =
        ∑ j, β j * inner ℝ (((1 : K →L[ℝ] K) - Φ ∘L adjoint Φ)^[n] (b j)) (b j) -
          ∑ j, β j * inner ℝ (b j) (b j)) :
    ∑ i, α i * inner ℝ (a i) (a i) ≤ ∑ j, β j * inner ℝ (b j) (b j) := by
  set U := (1 : H →L[ℝ] H) - adjoint Φ ∘L Φ
  set V := (1 : K →L[ℝ] K) - Φ ∘L adjoint Φ
  have nU : ‖U‖ ≤ 1 := norm_one_sub_adjoint_comp_le Φ hΦ
  have nV : ‖V‖ ≤ 1 := by
    have := norm_one_sub_adjoint_comp_le (adjoint Φ) (by rwa [LinearIsometryEquiv.norm_map])
    rwa [adjoint_adjoint] at this
  have fix : U.eqLocus (1 : H →L[ℝ] H) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hx' : x - adjoint Φ (Φ x) = x := hx
    rw [sub_eq_self] at hx'
    have h := adjoint_inner_right Φ x (Φ x)
    rw [hx', inner_zero_right, eq_comm, inner_self_eq_zero] at h
    exact hinj x h
  have lim₁ : Tendsto (fun n => ∑ i, α i * inner ℝ (birkhoffAverage ℝ U _root_.id n (a i)) (a i))
      atTop (𝓝 0) := by
    have h (i : I) : Tendsto
        (fun n => α i * inner ℝ (birkhoffAverage ℝ U _root_.id n (a i)) (a i)) atTop (𝓝 0) := by
      have h := U.tendsto_birkhoffAverage_orthogonalProjection nU (a i)
      have hz : (((U.eqLocus (1 : H →L[ℝ] H)).orthogonalProjectionOnto (a i) :
          U.eqLocus (1 : H →L[ℝ] H)) : H) = 0 := by
        have hm := ((U.eqLocus (1 : H →L[ℝ] H)).orthogonalProjectionOnto (a i)).2
        exact (Submodule.mem_bot ℝ).mp (fix.le hm)
      rw [hz] at h
      simpa using (h.inner tendsto_const_nhds).const_mul (α i)
    simpa using tendsto_finsetSum Finset.univ (fun i _ => h i)
  let p (j : J) : K := ((V.eqLocus (1 : K →L[ℝ] K)).orthogonalProjectionOnto (b j) :
          V.eqLocus (1 : K →L[ℝ] K))
  have lim₂ : Tendsto (fun n => ∑ j, β j * inner ℝ (birkhoffAverage ℝ V _root_.id n (b j)) (b j))
      atTop (𝓝 (∑ j, β j * inner ℝ (p j) (b j))) :=
    tendsto_finsetSum Finset.univ (fun j _ =>
      ((V.tendsto_birkhoffAverage_orthogonalProjection nV (b j)).inner
        tendsto_const_nhds).const_mul (β j))
  have hp : 0 ≤ ∑ j, β j * inner ℝ (p j) (b j) := by
    refine Finset.sum_nonneg fun j _ => mul_nonneg (hβ j) ?_
    exact (V.eqLocus (1 : K →L[ℝ] K)).re_inner_starProjection_nonneg (𝕜 := ℝ) (b j)
  have key (n : ℕ) (hn : n ≠ 0) :
      ∑ i, α i * inner ℝ (birkhoffAverage ℝ U _root_.id n (a i)) (a i) -
          ∑ i, α i * inner ℝ (a i) (a i) =
        ∑ j, β j * inner ℝ (birkhoffAverage ℝ V _root_.id n (b j)) (b j) -
          ∑ j, β j * inner ℝ (b j) (b j) := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hs := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.range n) => htr k)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at hs
    rw [avg, avg]
    field_simp
    linarith
  have lim := (lim₁.sub_const (∑ i, α i * inner ℝ (a i) (a i)))
  have lim' := (lim₂.sub_const (∑ j, β j * inner ℝ (b j) (b j)))
  have := tendsto_nhds_unique (lim.congr' ((eventually_ne_atTop 0).mono key)) lim'
  linarith

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
