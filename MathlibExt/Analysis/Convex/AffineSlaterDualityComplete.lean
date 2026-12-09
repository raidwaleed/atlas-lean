/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import MathlibExt.Analysis.Convex.MixedLagrangeDuality
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import MathlibExt.Analysis.Convex.LinearProgrammingDuality

/-!
# Slater's condition for a convex program with affine equalities

Proves `mixedDualValue_eq_and_attained_of_slater` (Boyd and Vandenberghe, *Convex Optimization*,
§5.2.3, equations (5.25)–(5.27)): under the refined Slater condition (a point in the relative
interior of `D` satisfying `A x = b`, affine inequalities weakly, and non-affine inequalities
strictly), strong duality holds and the mixed dual optimum is attained whenever `⊥ < d`.
-/

namespace MathlibExt.Analysis.Convex.LagrangeDuality

section Helpers

/-- Free-variable affine Farkas lemma deduced from `strong_linear_programming_duality`:
if `w ⬝ᵥ x ≤ α` on a nonempty polyhedron `{x | ∀ j, M *ᵥ x j ≤ r j}`, then there exists
`y ≥ 0` with `Mᵀ *ᵥ y = w` and `r ⬝ᵥ y ≤ α`, whence `w ⬝ᵥ x - α ≤ ∑ j, y j * (M *ᵥ x j - r j)`
for all `x`. -/
private lemma affine_farkas_le {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ)
    (r : Fin k → ℝ) (w : Fin n → ℝ) (α : ℝ)
    (hfeas : ∃ x₀ : Fin n → ℝ, ∀ j, (M.mulVec x₀) j ≤ r j)
    (hbdd : ∀ x : Fin n → ℝ, (∀ j, (M.mulVec x) j ≤ r j) → w ⬝ᵥ x ≤ α) :
    ∃ y : Fin k → ℝ, (∀ j, 0 ≤ y j) ∧
      ∀ x : Fin n → ℝ, w ⬝ᵥ x - α ≤ ∑ j : Fin k, y j * ((M.mulVec x) j - r j) := by
  let e : Fin (n + n) ≃ Fin n ⊕ Fin n := finSumFinEquiv.symm
  let M' : Matrix (Fin k) (Fin (n + n)) ℝ :=
    Matrix.of fun j idx => match e idx with
      | Sum.inl i => M j i
      | Sum.inr i => -M j i
  let w' : Fin (n + n) → ℝ := fun idx => match e idx with
    | Sum.inl i => w i
    | Sum.inr i => -w i
  have hmulVec_eq : ∀ u : Fin (n + n) → ℝ,
      M'.mulVec u = M.mulVec (fun i => u (finSumFinEquiv (Sum.inl i)) -
        u (finSumFinEquiv (Sum.inr i))) := by
    intro u
    ext j
    simp only [Matrix.mulVec, dotProduct, M', Matrix.of_apply]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [e, Equiv.symm_apply_apply, neg_mul, Finset.sum_neg_distrib]
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hdot_eq : ∀ u : Fin (n + n) → ℝ,
      w' ⬝ᵥ u = w ⬝ᵥ (fun i => u (finSumFinEquiv (Sum.inl i)) -
        u (finSumFinEquiv (Sum.inr i))) := by
    intro u
    simp only [dotProduct, w']
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [e, Equiv.symm_apply_apply, neg_mul, Finset.sum_neg_distrib]
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hfeas' : ∃ u : Fin (n + n) → ℝ, (∀ idx, 0 ≤ u idx) ∧ ∀ j, (M'.mulVec u) j ≤ r j := by
    obtain ⟨x₀, hx₀⟩ := hfeas
    let u₀ : Fin (n + n) → ℝ := fun idx => match e idx with
      | Sum.inl i => max (x₀ i) 0
      | Sum.inr i => max (-x₀ i) 0
    refine ⟨u₀, fun idx => ?_, fun j => ?_⟩
    · dsimp only [u₀]; cases e idx <;> exact le_max_right _ _
    · rw [hmulVec_eq]
      have hdiff : (fun i => u₀ (finSumFinEquiv (Sum.inl i)) -
          u₀ (finSumFinEquiv (Sum.inr i))) = x₀ := by
        ext i
        simp only [u₀, e, Equiv.symm_apply_apply]
        rcases le_total (x₀ i) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      rw [hdiff]
      exact hx₀ j
  have hbdd' : ∃ B : ℝ, ∀ u : Fin (n + n) → ℝ,
      (∀ idx, 0 ≤ u idx) → (∀ j, (M'.mulVec u) j ≤ r j) → w' ⬝ᵥ u ≤ B := by
    refine ⟨α, fun u _ hMu => ?_⟩
    rw [hmulVec_eq] at hMu
    rw [hdot_eq]
    exact hbdd _ hMu
  obtain ⟨uopt, y, _, hMuopt, hy, hMty, heq_obj⟩ :=
    LPDuality.strong_linear_programming_duality M' r w' hfeas' hbdd'
  have hry_le : r ⬝ᵥ y ≤ α := by
    rw [← heq_obj, hdot_eq]
    rw [hmulVec_eq] at hMuopt
    exact hbdd _ hMuopt
  have hMty_eq : M.transpose.mulVec y = w := by
    ext i
    have h1 := hMty (finSumFinEquiv (Sum.inl i))
    have h2 := hMty (finSumFinEquiv (Sum.inr i))
    have h1' : w i ≤ (M.transpose.mulVec y) i := by
      simpa only [w', M', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        e, Equiv.symm_apply_apply] using h1
    have h2' : -w i ≤ -(M.transpose.mulVec y) i := by
      have : (M'.transpose.mulVec y) (finSumFinEquiv (Sum.inr i)) = -(M.transpose.mulVec y) i := by
        simp only [M', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          e, Equiv.symm_apply_apply, neg_mul, Finset.sum_neg_distrib]
      rw [this] at h2
      simpa only [w', e, Equiv.symm_apply_apply] using h2
    linarith
  refine ⟨y, hy, fun x => ?_⟩
  have hwx : w ⬝ᵥ x = ∑ j : Fin k, y j * (M.mulVec x) j := by
    rw [← hMty_eq]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hry : r ⬝ᵥ y = ∑ j : Fin k, y j * r j := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hsub : (∑ j : Fin k, y j * ((M.mulVec x) j - r j)) = w ⬝ᵥ x - r ⬝ᵥ y := by
    rw [hwx, hry, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- Separating a convex function `h` on `D` from a polyhedron `K` meeting `intrinsicInterior ℝ D`,
producing a linear functional `w` and scalar `α` such that `w ⬝ᵥ (x - x₀) - α ≤ h x` on `D`
and `(-w) ⬝ᵥ (x - x₀) ≤ -α` on `K ∩ affineSpan ℝ D`. -/
private lemma exists_nonvertical_separator {n : ℕ}
    {D : Set (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ} (hh : ConvexOn ℝ D h)
    {K : Set (Fin n → ℝ)} (hK : Convex ℝ K)
    {x₀ : Fin n → ℝ} (hx₀D : x₀ ∈ intrinsicInterior ℝ D) (hx₀K : x₀ ∈ K)
    (hnonneg : ∀ x ∈ D, x ∈ K → 0 ≤ h x) :
    ∃ (w : Fin n → ℝ) (α : ℝ),
      (∀ x ∈ D, w ⬝ᵥ (x - x₀) - α ≤ h x) ∧
      (∀ x ∈ K, x - x₀ ∈ (affineSpan ℝ D).direction → (-w) ⬝ᵥ (x - x₀) ≤ -α) := by
  let S : AffineSubspace ℝ (Fin n → ℝ) := affineSpan ℝ D
  let W : Submodule ℝ (Fin n → ℝ) := S.direction
  have hx₀S : x₀ ∈ S := subset_affineSpan ℝ D (intrinsicInterior_subset hx₀D)
  -- Translate D and K into W via v ↦ x₀ + v
  let D₀ : Set W := {v : W | x₀ + v.1 ∈ D}
  let K₀ : Set W := {v : W | x₀ + v.1 ∈ K}
  let h₀ : W → ℝ := fun v => h (x₀ + v.1)
  have hD₀_conv : Convex ℝ D₀ := by
    intro u hu v hv a b ha hb hab
    change x₀ + (a • u.1 + b • v.1) ∈ D
    have heq : x₀ + (a • u.1 + b • v.1) = a • (x₀ + u.1) + b • (x₀ + v.1) := by
      rw [smul_add, smul_add]
      nth_rw 1 [← one_smul ℝ x₀]
      rw [← hab, add_smul]
      abel
    rw [heq]
    exact hh.1 hu hv ha hb hab
  have hK₀_conv : Convex ℝ K₀ := by
    intro u hu v hv a b ha hb hab
    change x₀ + (a • u.1 + b • v.1) ∈ K
    have heq : x₀ + (a • u.1 + b • v.1) = a • (x₀ + u.1) + b • (x₀ + v.1) := by
      rw [smul_add, smul_add]
      nth_rw 1 [← one_smul ℝ x₀]
      rw [← hab, add_smul]
      abel
    rw [heq]
    exact hK hu hv ha hb hab
  have hh₀_conv : ConvexOn ℝ D₀ h₀ := by
    refine ⟨hD₀_conv, fun u hu v hv a b ha hb hab => ?_⟩
    simp only [h₀, Submodule.coe_add, Submodule.coe_smul_of_tower]
    have heq : x₀ + (a • u.1 + b • v.1) = a • (x₀ + u.1) + b • (x₀ + v.1) := by
      rw [smul_add, smul_add]
      nth_rw 1 [← one_smul ℝ x₀]
      rw [← hab, add_smul]
      abel
    rw [heq]
    exact hh.2 hu hv ha hb hab
  -- 0 ∈ interior D₀ from x₀ ∈ intrinsicInterior ℝ D
  have h0_int : (0 : W) ∈ interior D₀ := by
    rw [mem_intrinsicInterior] at hx₀D
    obtain ⟨y, hy_int, hy_eq⟩ := hx₀D
    let φ : W → S := fun v => ⟨x₀ + v.1, by
      simpa only [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction v.2 hx₀S⟩
    have hφ_cont : Continuous φ := Continuous.subtype_mk
      (continuous_const.add continuous_subtype_val) _
    have hpre : φ ⁻¹' (interior ((Subtype.val : S → Fin n → ℝ) ⁻¹' D)) ⊆ D₀ := by
      intro v hv
      exact interior_subset (s := (Subtype.val : S → Fin n → ℝ) ⁻¹' D) hv
    have h0_mem : (0 : W) ∈ φ ⁻¹' (interior ((Subtype.val : S → Fin n → ℝ) ⁻¹' D)) := by
      have hφ0 : φ 0 = y := Subtype.ext (by simp [φ, hy_eq])
      simpa only [Set.mem_preimage, hφ0] using hy_int
    exact interior_maximal hpre (isOpen_interior.preimage hφ_cont) h0_mem
  -- Continuity of h₀ on interior D₀ (finite-dimensional!)
  have hh₀_cont : ContinuousOn h₀ (interior D₀) := hh₀_conv.continuousOn_interior
  -- Open strict epigraph E₁ and convex set E₂ = K₀ × {0} in W × ℝ
  let E₁ : Set (W × ℝ) := {q | q.1 ∈ interior D₀ ∧ h₀ q.1 < q.2}
  let E₂ : Set (W × ℝ) := K₀ ×ˢ {(0 : ℝ)}
  have hE₁_open : IsOpen E₁ := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨v, t⟩ ⟨hv_int, hvt⟩
    have hcontAt : ContinuousAt h₀ v := hh₀_cont.continuousAt (isOpen_interior.mem_nhds hv_int)
    have hcont_h₀ : ContinuousAt (h₀ ∘ Prod.fst) (v, t) :=
      hcontAt.comp continuousAt_fst
    have hcont_sub : ContinuousAt (fun q : W × ℝ => q.2 - h₀ q.1) (v, t) :=
      continuousAt_snd.sub hcont_h₀
    have hpos : (0 : ℝ) < t - h₀ v := sub_pos.mpr hvt
    have h1 : (fun q : W × ℝ => q.2 - h₀ q.1) ⁻¹' Set.Ioi 0 ∈ nhds (v, t) :=
      hcont_sub.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos)
    have h2 : Prod.fst ⁻¹' interior D₀ ∈ nhds (v, t) :=
      continuousAt_fst.preimage_mem_nhds (isOpen_interior.mem_nhds hv_int)
    filter_upwards [h1, h2] with q hq1 hq2
    exact ⟨hq2, sub_pos.mp hq1⟩
  have hE₁_conv : Convex ℝ E₁ := by
    rintro ⟨u, s⟩ ⟨hu, hus⟩ ⟨v, t⟩ ⟨hv, hvt⟩ a b ha hb hab
    refine ⟨hD₀_conv.interior hu hv ha hb hab, ?_⟩
    have hle := hh₀_conv.2 (interior_subset hu) (interior_subset hv) ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hle ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · nlinarith
  have hE₂_conv : Convex ℝ E₂ := hK₀_conv.prod (convex_singleton 0)
  have hdisj : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    rintro ⟨v, t⟩ ⟨hv_int, hvt⟩ ⟨hvK, ht0⟩
    have ht : t = 0 := Set.mem_singleton_iff.mp ht0
    subst ht
    have hvD : v ∈ D₀ := interior_subset hv_int
    have hvK' : x₀ + v.1 ∈ K := hvK
    have := hnonneg (x₀ + v.1) hvD hvK'
    linarith
  obtain ⟨φ, u, hφ₁, hφ₂⟩ := geometric_hahn_banach_open hE₁_conv hE₁_open hE₂_conv hdisj
  let ψ : W →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inl ℝ W ℝ)
  let β : ℝ := φ (0, 1)
  have hφ_decomp : ∀ (v : W) (t : ℝ), φ (v, t) = ψ v + β * t := by
    intro v t
    have hvt : (v, t) = (v, 0) + t • ((0 : W), (1 : ℝ)) := by ext <;> simp
    rw [hvt, map_add, map_smul, smul_eq_mul]
    simp [ψ, β, mul_comm]
  have h0K₀ : (0 : W) ∈ K₀ := by change x₀ + 0 ∈ K; simpa using hx₀K
  have hu_nonpos : u ≤ 0 := by
    have h := hφ₂ (0, 0) ⟨h0K₀, rfl⟩
    simpa [hφ_decomp] using h
  have hβ_neg : β < 0 := by
    have hβ_nonpos : β ≤ 0 := by
      by_contra! hβ_pos
      let t : ℝ := max (h₀ 0 + 1) ((u - ψ 0) / β + 1)
      have ht_gt : h₀ 0 < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have h1 := hφ₁ (0, t) ⟨h0_int, ht_gt⟩
      rw [hφ_decomp] at h1
      have h2 : (u - ψ 0) / β < t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have h3 : u - ψ 0 < β * t := by
        have := (div_lt_iff₀ hβ_pos).mp h2
        linarith
      linarith
    have hβ_ne : β ≠ 0 := by
      intro hβ0
      have h1 := hφ₁ (0, h₀ 0 + 1) ⟨h0_int, by linarith⟩
      rw [hφ_decomp, hβ0, zero_mul, add_zero, map_zero] at h1
      linarith
    exact lt_of_le_of_ne hβ_nonpos hβ_ne
  have hnegβ_pos : 0 < -β := neg_pos.mpr hβ_neg
  -- Normalize by (-β) > 0
  let ℓ : W →ₗ[ℝ] ℝ := (-β)⁻¹ • ψ.toLinearMap
  let α : ℝ := u / (-β)
  have hℓ_int : ∀ v ∈ interior D₀, ℓ v - α ≤ h₀ v := by
    intro v hv
    by_contra! hlt
    let ε : ℝ := ((ℓ v - α) - h₀ v) / 2
    have hε : 0 < ε := by positivity
    have h1 := hφ₁ (v, h₀ v + ε) ⟨hv, by linarith⟩
    rw [hφ_decomp] at h1
    have h2 : ψ v - u < (-β) * (h₀ v + ε) := by linarith
    have h3 : (ψ v - u) / (-β) < h₀ v + ε := (div_lt_iff₀ hnegβ_pos).mpr (by linarith)
    have h4 : ℓ v - α = (ψ v - u) / (-β) := by
      simp only [ℓ, α, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
      rw [inv_mul_eq_div, sub_div]
    dsimp only [ε] at h3
    linarith
  have hℓ_D₀ : ∀ v ∈ D₀, ℓ v - α ≤ h₀ v := by
    intro v hv
    by_contra! hlt
    have hcombo : ∀ t : ℝ, 0 < t → t < 1 → t • v ∈ interior D₀ := by
      intro t ht0 ht1
      have hmem := hD₀_conv.add_smul_sub_mem_interior hv h0_int (t := 1 - t)
        ⟨by linarith, by linarith⟩
      convert hmem using 1
      ext i
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
        Submodule.coe_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
      ring
    have hineq : ∀ t : ℝ, 0 < t → t < 1 →
        t * ℓ v - α ≤ (1 - t) * h₀ 0 + t * h₀ v := by
      intro t ht0 ht1
      have h1 := hℓ_int (t • v) (hcombo t ht0 ht1)
      rw [map_smul, smul_eq_mul] at h1
      have h2 := hh₀_conv.2 (interior_subset h0_int) hv (by linarith : 0 ≤ 1 - t)
        (le_of_lt ht0) (by ring)
      simp only [smul_zero, zero_add, smul_eq_mul] at h2
      linarith
    let δ : ℝ := (ℓ v - α) - h₀ v
    have hδ : 0 < δ := by linarith
    let M : ℝ := |ℓ v| + |h₀ 0| + |h₀ v| + 1
    have hM : 0 < M := by positivity
    let s : ℝ := min (1 / 2) (δ / (2 * M))
    have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
    have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have h1 := hineq (1 - s) (by linarith) (by linarith)
    have hs_le : s ≤ δ / (2 * M) := min_le_right _ _
    have hsM : s * M ≤ δ / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * M)).mp hs_le
      linarith
    have hbound : s * (h₀ 0 - h₀ v + ℓ v) ≤ s * M := by
      have h1' : h₀ 0 - h₀ v + ℓ v ≤ M := by
        have := le_abs_self (h₀ 0)
        have := neg_le_abs (h₀ v)
        have := le_abs_self (ℓ v)
        linarith
      exact mul_le_mul_of_nonneg_left h1' (le_of_lt hs0)
    linarith
  have hℓ_K₀ : ∀ v ∈ K₀, α ≤ ℓ v := by
    intro v hv
    have h1 := hφ₂ (v, 0) ⟨hv, rfl⟩
    rw [hφ_decomp, mul_zero, add_zero] at h1
    have h2 : u / (-β) ≤ ψ v / (-β) := div_le_div_of_nonneg_right h1 (le_of_lt hnegβ_pos)
    have h3 : ℓ v = ψ v / (-β) := by
      simp only [ℓ, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul,
        div_eq_inv_mul]
    rw [h3]
    exact h2
  -- Extend ℓ from W to all of Fin n → ℝ
  obtain ⟨L, hL⟩ := ℓ.exists_extend
  let w : Fin n → ℝ := fun k => L (Pi.single k 1)
  have hL_eq : ∀ z : Fin n → ℝ, L z = w ⬝ᵥ z := by
    intro z
    have hz : z = ∑ k : Fin n, z k • Pi.single k (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, w]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine ⟨w, α, ?_, ?_⟩
  · intro x hxD
    have hmemW : x - x₀ ∈ W := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ D hxD) hx₀S
    have hmemD₀ : (⟨x - x₀, hmemW⟩ : W) ∈ D₀ := by
      change x₀ + (x - x₀) ∈ D
      simpa using hxD
    have h1 := hℓ_D₀ ⟨x - x₀, hmemW⟩ hmemD₀
    have hLval : L (x - x₀) = ℓ ⟨x - x₀, hmemW⟩ := by
      have := LinearMap.congr_fun hL ⟨x - x₀, hmemW⟩
      simpa using this
    rw [← hLval, hL_eq] at h1
    simpa [h₀] using h1
  · intro x hxK hmemW
    have hmemK₀ : (⟨x - x₀, hmemW⟩ : W) ∈ K₀ := by
      change x₀ + (x - x₀) ∈ K
      simpa using hxK
    have h1 := hℓ_K₀ ⟨x - x₀, hmemW⟩ hmemK₀
    have hLval : L (x - x₀) = ℓ ⟨x - x₀, hmemW⟩ := by
      have := LinearMap.congr_fun hL ⟨x - x₀, hmemW⟩
      simpa using this
    rw [← hLval, hL_eq] at h1
    rw [neg_dotProduct]
    linarith

/-- Eliminating affine equality and inequality constraints on `D` once non-affine inequalities have
already been absorbed into the convex objective `h`. -/
private lemma exists_affine_multipliers {n m p : ℕ}
    {D : Set (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ} (hh : ConvexOn ℝ D h)
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ)) (b : Fin p → ℝ)
    (affine : Set (Fin m)) (g : Fin m → (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    {x₀ : Fin n → ℝ} (hx₀D : x₀ ∈ intrinsicInterior ℝ D)
    (hx₀A : A x₀ = b) (hx₀g : ∀ i ∈ affine, g i x₀ ≤ 0)
    (hnonneg : ∀ x ∈ D, A x = b → (∀ i ∈ affine, g i x ≤ 0) → 0 ≤ h x) :
    ∃ (μ_aff : Fin m → ℝ) (ν : Fin p → ℝ),
      (∀ i, 0 ≤ μ_aff i) ∧ (∀ i, i ∉ affine → μ_aff i = 0) ∧
      ∀ x ∈ D, 0 ≤ h x + ∑ j : Fin p, ν j * (A x - b) j +
        ∑ i : Fin m, μ_aff i * g i x := by
  classical
  let K : Set (Fin n → ℝ) := {x | A x = b ∧ ∀ i ∈ affine, g i x ≤ 0}
  have hK_conv : Convex ℝ K := by
    intro x hx y hy a b' ha hb' hab
    refine ⟨?_, fun i hi => ?_⟩
    · simp only [map_add, map_smul, hx.1, hy.1, ← add_smul, hab, one_smul]
    · have hcomb : a • x + b' • y = b' • (y - x) +ᵥ x := by
        rw [vadd_eq_add, smul_sub]
        have ha1 : a = 1 - b' := by linarith
        rw [ha1, sub_smul, one_smul]; abel
      have hlin : (g i).linear (y - x) = g i y - g i x := by
        simpa only [vsub_eq_sub] using (g i).linear_apply_vsub y x
      have hgi : g i (a • x + b' • y) = a * g i x + b' * g i y := by
        rw [hcomb, (g i).map_vadd, map_smul, hlin, vadd_eq_add, smul_eq_mul]
        have ha1 : a = 1 - b' := by linarith
        rw [ha1]; ring
      rw [hgi]
      nlinarith [hx.2 i hi, hy.2 i hi]
  have hx₀K : x₀ ∈ K := ⟨hx₀A, hx₀g⟩
  obtain ⟨w, α, hwD, hwK⟩ := exists_nonvertical_separator hh hK_conv hx₀D hx₀K
    (fun x hxD hxK => hnonneg x hxD hxK.1 hxK.2)
  -- Represent W = (affineSpan ℝ D).direction as ker B for a linear map B : ℝⁿ →ₗ ℝⁿ
  let W : Submodule ℝ (Fin n → ℝ) := (affineSpan ℝ D).direction
  obtain ⟨Q, hWQ⟩ := Submodule.exists_isCompl W
  let B : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    (Submodule.subtype Q).comp (Submodule.projectionOnto Q W hWQ.symm)
  have hkerB : ∀ v : Fin n → ℝ, B v = 0 ↔ v ∈ W := by
    intro v
    constructor
    · intro hv
      have htop : v ∈ W ⊔ Q := by
        rw [hWQ.codisjoint.eq_top]
        exact Submodule.mem_top
      obtain ⟨w', hw', q', hq', hv_eq⟩ := Submodule.mem_sup.mp htop
      have hBw : B w' = 0 := by
        have h1 : Submodule.projectionOnto Q W hWQ.symm w' = 0 :=
          Submodule.projectionOnto_apply_right hWQ.symm ⟨w', hw'⟩
        simp [B, h1]
      have hBq : B q' = q' := by
        have h1 : Submodule.projectionOnto Q W hWQ.symm q' = ⟨q', hq'⟩ :=
          Submodule.projectionOnto_apply_left hWQ.symm ⟨q', hq'⟩
        simp [B, h1]
      have hq0 : q' = 0 := by
        have : B v = B w' + B q' := by rw [← hv_eq, map_add]
        rw [hv, hBw, zero_add, hBq] at this
        exact this.symm
      rw [← hv_eq, hq0, add_zero]
      exact hw'
    · intro hv
      have h1 : Submodule.projectionOnto Q W hWQ.symm v = 0 :=
        Submodule.projectionOnto_apply_right hWQ.symm ⟨v, hv⟩
      simp [B, h1]
  -- Assemble the finite linear inequality system in x : Fin n → ℝ
  -- Index set: (Fin p ⊕ Fin p) ⊕ Fin n ⊕ Fin n ⊕ {i : Fin m // i ∈ affine}
  let ι_aff := {i : Fin m // i ∈ affine}
  let idxType := (Fin p ⊕ Fin p) ⊕ Fin n ⊕ Fin n ⊕ ι_aff
  let k : ℕ := Fintype.card idxType
  let eIdx : Fin k ≃ idxType := (Fintype.equivFin idxType).symm
  let rowLin : idxType → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun idx =>
    match idx with
    | Sum.inl (Sum.inl j) => (LinearMap.proj j).comp A
    | Sum.inl (Sum.inr j) => -((LinearMap.proj j).comp A)
    | Sum.inr (Sum.inl l) => (LinearMap.proj l).comp B
    | Sum.inr (Sum.inr (Sum.inl l)) => -((LinearMap.proj l).comp B)
    | Sum.inr (Sum.inr (Sum.inr i)) => (g i.1).linear
  let rowRhs : idxType → ℝ := fun idx =>
    match idx with
    | Sum.inl (Sum.inl j) => b j
    | Sum.inl (Sum.inr j) => -b j
    | Sum.inr (Sum.inl l) => B x₀ l
    | Sum.inr (Sum.inr (Sum.inl l)) => -B x₀ l
    | Sum.inr (Sum.inr (Sum.inr i)) => -(g i.1 0)
  let M : Matrix (Fin k) (Fin n) ℝ :=
    Matrix.of fun r c => rowLin (eIdx r) (Pi.single c 1)
  let rhs : Fin k → ℝ := fun r => rowRhs (eIdx r)
  have hM_apply : ∀ (r : Fin k) (x : Fin n → ℝ), (M.mulVec x) r = rowLin (eIdx r) x := by
    intro r x
    have hx : x = ∑ c : Fin n, x c • Pi.single c (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx]
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hg_decomp : ∀ (i : Fin m) (x : Fin n → ℝ), g i x = (g i).linear x + g i 0 := by
    intro i x
    have h1 := (g i).map_vadd (0 : Fin n → ℝ) x
    simpa [vadd_eq_add] using h1
  have hfeas_iff : ∀ x : Fin n → ℝ,
      (∀ r : Fin k, (M.mulVec x) r ≤ rhs r) ↔
        (A x = b ∧ x - x₀ ∈ W ∧ ∀ i ∈ affine, g i x ≤ 0) := by
    intro x
    constructor
    · intro hle
      have hle' : ∀ idx : idxType, rowLin idx x ≤ rowRhs idx := fun idx => by
        have h := hle (eIdx.symm idx)
        dsimp only [rhs] at h
        rwa [hM_apply, Equiv.apply_symm_apply] at h
      refine ⟨?_, ?_, ?_⟩
      · ext j
        have h1 : A x j ≤ b j := hle' (Sum.inl (Sum.inl j))
        have h2 : -A x j ≤ -b j := hle' (Sum.inl (Sum.inr j))
        linarith
      · rw [← hkerB]
        ext l
        have h1 : B x l ≤ B x₀ l := hle' (Sum.inr (Sum.inl l))
        have h2 : -B x l ≤ -B x₀ l := hle' (Sum.inr (Sum.inr (Sum.inl l)))
        change B (x - x₀) l = 0
        have hsub : B (x - x₀) l = B x l - B x₀ l := by simp [map_sub]
        rw [hsub]; linarith
      · intro i hi
        have h1 : (g i).linear x ≤ -(g i 0) := hle' (Sum.inr (Sum.inr (Sum.inr ⟨i, hi⟩)))
        rw [hg_decomp]
        linarith
    · rintro ⟨hAx, hW, hg⟩ r
      rw [hM_apply]
      dsimp only [rhs]
      rcases hidx : eIdx r with (j | j) | (l | (l | ⟨i, hi⟩))
      · simp [rowLin, rowRhs, hAx]
      · simp [rowLin, rowRhs, hAx]
      · have hB0 : B (x - x₀) = 0 := (hkerB _).mpr hW
        have hBl : B x l = B x₀ l := by
          have := congrFun hB0 l
          simp only [map_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
          exact this
        simp [rowLin, rowRhs, hBl]
      · have hB0 : B (x - x₀) = 0 := (hkerB _).mpr hW
        have hBl : B x l = B x₀ l := by
          have := congrFun hB0 l
          simp only [map_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
          exact this
        simp [rowLin, rowRhs, hBl]
      · have h1 := hg i hi
        rw [hg_decomp] at h1
        simp only [rowLin, rowRhs]
        linarith
  have hfeasM : ∃ x : Fin n → ℝ, ∀ r : Fin k, (M.mulVec x) r ≤ rhs r :=
    ⟨x₀, (hfeas_iff x₀).mpr ⟨hx₀A, by simp [W], hx₀g⟩⟩
  have hbddM : ∀ x : Fin n → ℝ,
      (∀ r : Fin k, (M.mulVec x) r ≤ rhs r) → (-w) ⬝ᵥ x ≤ (-α) + (-w) ⬝ᵥ x₀ := by
    intro x hx
    obtain ⟨hAx, hW, hg⟩ := (hfeas_iff x).mp hx
    have h1 := hwK x ⟨hAx, hg⟩ hW
    rw [dotProduct_sub] at h1
    linarith
  obtain ⟨y, hy, hy_ineq⟩ := affine_farkas_le M rhs (-w) ((-α) + (-w) ⬝ᵥ x₀) hfeasM hbddM
  let yIdx : idxType → ℝ := fun idx => y (eIdx.symm idx)
  let ν : Fin p → ℝ := fun j => yIdx (Sum.inl (Sum.inl j)) - yIdx (Sum.inl (Sum.inr j))
  let μ_aff : Fin m → ℝ := fun i =>
    if hi : i ∈ affine then yIdx (Sum.inr (Sum.inr (Sum.inr ⟨i, hi⟩))) else 0
  refine ⟨μ_aff, ν, ?_, ?_, ?_⟩
  · intro i
    dsimp only [μ_aff]
    split_ifs with hi
    · exact hy _
    · exact le_rfl
  · intro i hi
    simp [μ_aff, hi]
  · intro x hxD
    have hW : x - x₀ ∈ W :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ D hxD)
        (subset_affineSpan ℝ D (intrinsicInterior_subset hx₀D))
    have hB0 : B (x - x₀) = 0 := (hkerB _).mpr hW
    have hBx : B x = B x₀ := sub_eq_zero.mp (by rwa [← map_sub])
    have h1 := hy_ineq x
    have hsum_eq :
        (∑ r : Fin k, y r * ((M.mulVec x) r - rhs r)) =
          (∑ j : Fin p, ν j * (A x - b) j) + ∑ i : Fin m, μ_aff i * g i x := by
      have hreidx : (∑ r : Fin k, y r * ((M.mulVec x) r - rhs r)) =
          ∑ idx : idxType, yIdx idx * (rowLin idx x - rowRhs idx) := by
        rw [← Equiv.sum_comp eIdx.symm]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [hM_apply]
        simp only [yIdx, rhs, Equiv.apply_symm_apply]
      rw [hreidx]
      simp only [idxType, Fintype.sum_sum_type]
      have hA_part :
          (∑ j : Fin p, yIdx (Sum.inl (Sum.inl j)) * (rowLin (Sum.inl (Sum.inl j)) x -
            rowRhs (Sum.inl (Sum.inl j)))) +
          (∑ j : Fin p, yIdx (Sum.inl (Sum.inr j)) * (rowLin (Sum.inl (Sum.inr j)) x -
            rowRhs (Sum.inl (Sum.inr j)))) =
          ∑ j : Fin p, ν j * (A x - b) j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [rowLin, rowRhs, ν, LinearMap.comp_apply, LinearMap.proj_apply,
          LinearMap.neg_apply, Pi.sub_apply]
        ring
      have hB_part :
          (∑ l : Fin n, yIdx (Sum.inr (Sum.inl l)) * (rowLin (Sum.inr (Sum.inl l)) x -
            rowRhs (Sum.inr (Sum.inl l)))) +
          (∑ l : Fin n, yIdx (Sum.inr (Sum.inr (Sum.inl l))) *
            (rowLin (Sum.inr (Sum.inr (Sum.inl l))) x -
              rowRhs (Sum.inr (Sum.inr (Sum.inl l))))) = 0 := by
        have hB1 : ∀ l : Fin n, rowLin (Sum.inr (Sum.inl l)) x -
            rowRhs (Sum.inr (Sum.inl l)) = 0 := fun l => by
          simp [rowLin, rowRhs, hBx]
        have hB2 : ∀ l : Fin n, rowLin (Sum.inr (Sum.inr (Sum.inl l))) x -
            rowRhs (Sum.inr (Sum.inr (Sum.inl l))) = 0 := fun l => by
          simp [rowLin, rowRhs, hBx]
        simp [hB1, hB2]
      have hg_part :
          (∑ i : ι_aff, yIdx (Sum.inr (Sum.inr (Sum.inr i))) *
            (rowLin (Sum.inr (Sum.inr (Sum.inr i))) x -
              rowRhs (Sum.inr (Sum.inr (Sum.inr i))))) =
          ∑ i : Fin m, μ_aff i * g i x := by
        have hterm : ∀ i : ι_aff,
            rowLin (Sum.inr (Sum.inr (Sum.inr i))) x -
              rowRhs (Sum.inr (Sum.inr (Sum.inr i))) = g i.1 x := fun i => by
          simp only [rowLin, rowRhs, hg_decomp i.1 x]
          ring
        simp_rw [hterm]
        have hrew : (∑ i : ι_aff, yIdx (Sum.inr (Sum.inr (Sum.inr i))) * g i.1 x) =
            ∑ i : ι_aff, μ_aff i.1 * g i.1 x := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [μ_aff, i.2]
        rw [hrew, ← Finset.sum_subtype (Finset.univ.filter (· ∈ affine)) (p := (· ∈ affine))
          (fun i => by simp) (f := fun i => μ_aff i * g i x)]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ affine <;> simp [μ_aff, hi]
      linarith [hA_part, hB_part, hg_part]
    have h2 := hwD x hxD
    have hdot : (-w) ⬝ᵥ x - (-α + (-w) ⬝ᵥ x₀) = -(w ⬝ᵥ (x - x₀) - α) := by
      rw [neg_dotProduct, neg_dotProduct, dotProduct_sub]
      ring
    rw [hdot, hsum_eq] at h1
    linarith

end Helpers

/-- **Strong duality under the refined Slater condition.** Let `D` be a convex subset of `ℝⁿ`,
and let the objective `f₀` and every inequality function `f i` be convex on `D`. Suppose a point
in the relative interior of `D` satisfies `Ax = b`, satisfies the designated affine inequalities
weakly, and satisfies every other inequality strictly. The mixed dual and primal optimal values
are equal. Unless the dual value is `-∞`, the dual optimum is attained by a nonnegative inequality
multiplier and a free equality multiplier. Taking `affine = ∅` gives the usual strict Slater
condition. -/
public theorem mixedDualValue_eq_and_attained_of_slater {n m p : ℕ}
    {D : Set (Fin n → ℝ)} {f₀ : (Fin n → ℝ) → ℝ} {f : Fin m → (Fin n → ℝ) → ℝ}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ)) (b : Fin p → ℝ) (affine : Set (Fin m))
    (hf₀ : ConvexOn ℝ D f₀) (hf : ∀ i, ConvexOn ℝ D (f i))
    (haff : ∀ i ∈ affine, ∃ g : (Fin n → ℝ) →ᵃ[ℝ] ℝ, Set.EqOn (f i) g D)
    (hslater : ∃ x ∈ intrinsicInterior ℝ D, A x = b ∧
      (∀ i ∈ affine, f i x ≤ 0) ∧ (∀ i ∉ affine, f i x < 0)) :
    let a := fun x ↦ A x - b
    let d := mixedDualValue D f₀ f a
    d = primalValue {x ∈ D | a x = 0} f₀ f ∧
      (⊥ < d → ∃ (μ : Fin m → ℝ) (ν : Fin p → ℝ), 0 ≤ μ ∧ mixedDualFunction D f₀ f a μ ν = d) := by
  classical
  intro a d
  let pstar : EReal := primalValue {x ∈ D | a x = 0} f₀ f
  have hweak : d ≤ pstar := mixedDualValue_le_primalValue D f₀ f a
  obtain ⟨x₀, hx₀_int, hx₀A, hx₀_aff, hx₀_strict⟩ := hslater
  have hx₀D : x₀ ∈ D := intrinsicInterior_subset hx₀_int
  have hx₀_feas : x₀ ∈ {x ∈ D | a x = 0} ∧ ∀ i, f i x₀ ≤ 0 := by
    refine ⟨⟨hx₀D, by simp [a, hx₀A]⟩, fun i => ?_⟩
    by_cases hi : i ∈ affine
    · exact hx₀_aff i hi
    · exact le_of_lt (hx₀_strict i hi)
  have hp_lt_top : pstar < ⊤ :=
    lt_of_le_of_lt (iInf₂_le x₀ hx₀_feas) (EReal.coe_lt_top (f₀ x₀))
  by_cases hp_bot : pstar = ⊥
  · have hd_bot : d = ⊥ := le_antisymm (hp_bot ▸ hweak) bot_le
    refine ⟨hd_bot.trans hp_bot.symm, fun hlt => ?_⟩
    rw [hd_bot] at hlt
    exact (lt_irrefl _ hlt).elim
  · -- Finite optimal value p₀ : ℝ
    have hp_ne_top : pstar ≠ ⊤ := ne_of_lt hp_lt_top
    let p₀ : ℝ := pstar.toReal
    have hp_eq : pstar = (p₀ : EReal) := (EReal.coe_toReal hp_ne_top hp_bot).symm
    have hp_le : ∀ x ∈ D, A x = b → (∀ i, f i x ≤ 0) → p₀ ≤ f₀ x := by
      intro x hxD hAx hfx
      have hfeas : x ∈ {y ∈ D | a y = 0} ∧ ∀ i, f i x ≤ 0 :=
        ⟨⟨hxD, by simp [a, hAx]⟩, hfx⟩
      have hle : (p₀ : EReal) ≤ (f₀ x : EReal) := hp_eq ▸ iInf₂_le x hfeas
      exact EReal.coe_le_coe_iff.mp hle
    -- Choose affine extensions g i for i ∈ affine (and 0 otherwise)
    let g : Fin m → (Fin n → ℝ) →ᵃ[ℝ] ℝ := fun i =>
      if hi : i ∈ affine then (haff i hi).choose else 0
    have hg_eq : ∀ i ∈ affine, Set.EqOn (f i) (g i) D := fun i hi => by
      simp only [g, hi, ↓reduceDIte]
      exact (haff i hi).choose_spec
    -- Stage A: restrict to D_aff = {x ∈ D | A x = b ∧ ∀ i ∈ affine, f i x ≤ 0}
    let D_aff : Set (Fin n → ℝ) := {x ∈ D | A x = b ∧ ∀ i ∈ affine, f i x ≤ 0}
    have hD_aff_conv : Convex ℝ D_aff := by
      intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
      refine ⟨hf₀.1 hx.1 hy.1 hc₁ hc₂ hsum, ?_, fun i hi => ?_⟩
      · simp only [map_add, map_smul, hx.2.1, hy.2.1, ← add_smul, hsum, one_smul]
      · have hle := (hf i).2 hx.1 hy.1 hc₁ hc₂ hsum
        simp only [smul_eq_mul] at hle
        nlinarith [hx.2.2 i hi, hy.2.2 i hi]
    let ι_nonaff := {i : Fin m // i ∉ affine}
    have hslater_nonaff : ∃ x ∈ D_aff, ∀ i : ι_nonaff, f i.1 x < 0 :=
      ⟨x₀, ⟨hx₀D, hx₀A, hx₀_aff⟩, fun i => hx₀_strict i.1 i.2⟩
    obtain ⟨μ_nonaff, hμ_nonaff_nn, hμ_nonaff_bound⟩ :=
      exists_multiplier_of_slater (D := D_aff) (f₀ := f₀) (f := fun i : ι_nonaff => f i.1)
        (hf₀.subset (fun _ hx => hx.1) hD_aff_conv)
        (fun i => (hf i.1).subset (fun _ hx => hx.1) hD_aff_conv)
        hslater_nonaff p₀
        (fun x hxD_aff hfx => hp_le x hxD_aff.1 hxD_aff.2.1 fun i => by
          by_cases hi : i ∈ affine
          · exact hxD_aff.2.2 i hi
          · exact hfx ⟨i, hi⟩)
    -- Stage B: absorb non-affine inequalities into h and eliminate affine constraints
    let h : (Fin n → ℝ) → ℝ := fun x =>
      f₀ x + (∑ i : ι_nonaff, μ_nonaff i * f i.1 x) - p₀
    have hh_conv : ConvexOn ℝ D h := by
      refine ⟨hf₀.1, fun x hx y hy c₁ c₂ hc₁ hc₂ hsum => ?_⟩
      have hf₀_le := hf₀.2 hx hy hc₁ hc₂ hsum
      have hsum_le :
          ∑ i : ι_nonaff, μ_nonaff i * f i.1 (c₁ • x + c₂ • y) ≤
            c₁ * (∑ i : ι_nonaff, μ_nonaff i * f i.1 x) +
              c₂ * (∑ i : ι_nonaff, μ_nonaff i * f i.1 y) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have hfi := (hf i.1).2 hx hy hc₁ hc₂ hsum
        have hμi : 0 ≤ μ_nonaff i := hμ_nonaff_nn i
        simp only [smul_eq_mul] at hfi
        nlinarith
      simp only [h, smul_eq_mul] at hf₀_le ⊢
      have hp0 : c₁ * p₀ + c₂ * p₀ = p₀ := by linear_combination hsum * p₀
      linarith
    have hx₀g : ∀ i ∈ affine, g i x₀ ≤ 0 := fun i hi => by
      rw [← hg_eq i hi hx₀D]
      exact hx₀_aff i hi
    have hh_nonneg : ∀ x ∈ D, A x = b → (∀ i ∈ affine, g i x ≤ 0) → 0 ≤ h x := by
      intro x hxD hAx hxg
      have hxf : ∀ i ∈ affine, f i x ≤ 0 := fun i hi => by
        rw [hg_eq i hi hxD]; exact hxg i hi
      have h1 := hμ_nonaff_bound x ⟨hxD, hAx, hxf⟩
      unfold lagrangian at h1
      simp only [h]
      linarith
    obtain ⟨μ_aff, ν, hμ_aff_nn, hμ_aff_zero, haff_bound⟩ :=
      exists_affine_multipliers hh_conv A b affine g hx₀_int hx₀A hx₀g hh_nonneg
    -- Combine multipliers μ = μ_aff + μ_nonaff and ν
    let μ : Fin m → ℝ := fun i =>
      if hi : i ∈ affine then μ_aff i else μ_nonaff ⟨i, hi⟩
    have hμ_nn : 0 ≤ μ := by
      intro i
      dsimp only [μ]
      split_ifs with hi
      · exact hμ_aff_nn i
      · exact hμ_nonaff_nn ⟨i, hi⟩
    have hlag_bound : ∀ x ∈ D,
        p₀ ≤ lagrangian (fun y => f₀ y + ∑ j : Fin p, ν j * a y j) f x μ := by
      intro x hxD
      have h1 := haff_bound x hxD
      have hsplit : ∑ i : Fin m, μ i * f i x =
          (∑ i : Fin m, μ_aff i * g i x) + ∑ i : ι_nonaff, μ_nonaff i * f i.1 x := by
        have h1' : ∑ i : Fin m, μ i * f i x =
            (∑ i ∈ Finset.univ.filter (· ∈ affine), μ i * f i x) +
              (∑ i ∈ Finset.univ.filter (· ∉ affine), μ i * f i x) :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ affine) _).symm
        rw [h1']
        congr 1
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i ∈ affine
          · simp [μ, hi, hg_eq i hi hxD]
          · simp [hμ_aff_zero i hi, hi]
        · rw [Finset.sum_subtype (Finset.univ.filter (· ∉ affine)) (p := (· ∉ affine))
            (fun i => by simp)]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [μ, i.2]
      unfold lagrangian
      simp only [h, a] at h1 ⊢
      linarith
    have hdual_ge : (p₀ : EReal) ≤ mixedDualFunction D f₀ f a μ ν :=
      le_iInf₂ fun x hxD => EReal.coe_le_coe_iff.mpr (hlag_bound x hxD)
    have hdual_le : mixedDualFunction D f₀ f a μ ν ≤ d :=
      le_iSup_of_le μ (le_iSup_of_le hμ_nn (le_iSup_of_le ν le_rfl))
    have hd_eq : d = pstar := le_antisymm hweak (hp_eq ▸ hdual_ge.trans hdual_le)
    have hatt : mixedDualFunction D f₀ f a μ ν = d :=
      le_antisymm hdual_le (hd_eq ▸ hp_eq ▸ hdual_ge)
    exact ⟨hd_eq, fun _ => ⟨μ, ν, hμ_nn, hatt⟩⟩

end MathlibExt.Analysis.Convex.LagrangeDuality
