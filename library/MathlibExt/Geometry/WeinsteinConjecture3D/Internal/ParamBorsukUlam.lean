/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.BorsukUlam
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A Borsuk-Ulam theorem with parameters

Represent the parameter vector `v` by the tuple `(sᵢ v)ᵢ`. Simultaneous negation of this
tuple and the sphere vector `s` leaves the recovered parameter unchanged. This gives an odd
problem on the boundary of a larger ball. A cutoff in the complementary direction makes
the boundary values agree on the two faces of the product ball.
-/

@[expose] public section

open Metric Module Set

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

open MathlibExt.Topology.Homotopy.BorsukUlamWanted

private theorem odd_zero {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hd : finrank ℝ F < finrank ℝ E) (f : E → F) (hc : ContinuousOn f (sphere 0 1))
    (ho : ∀ x ∈ sphere (0 : E) 1, f (-x) = -f x) : ∃ x ∈ sphere (0 : E) 1, f x = 0 := by
  let n := finrank ℝ E - 1
  let A : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq
    (by rw [finrank_euclideanSpace_fin]; unfold n; omega)
  obtain ⟨B, hB⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank ℝ F ≤ finrank ℝ (EuclideanSpace ℝ (Fin n)) from by
      rw [finrank_euclideanSpace_fin]; unfold n; omega)
  let T := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let g := fun x : T => ‖A x‖⁻¹ • A x
  have hn (x : T) : A x ≠ 0 := A.map_ne_zero_iff.mpr (norm_ne_zero_iff.mp
    ((mem_sphere_zero_iff_norm.mp x.prop).trans_ne one_ne_zero))
  have hm (x : T) : g x ∈ sphere (0 : E) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) (hn x))
  have hA : Continuous (fun x : T => A x) := A.continuous.comp continuous_subtype_val
  have hg : Continuous g := (hA.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hn x)).smul hA
  obtain ⟨x,hx⟩ := borsukUlam (fun x => B (f (g x)))
    (B.continuous_of_finiteDimensional.comp (hc.comp_continuous hg hm))
  have he : g (-x) = -g x := by simp [g, coe_neg_sphere]
  have he' : f (g x) = f (g (-x)) := hB hx
  rw [he, ho _ (hm x)] at he'
  refine ⟨_, hm x, (smul_eq_zero_iff_right (two_ne_zero : (2 : ℝ) ≠ 0)).mp ?_⟩
  rw [two_smul ℝ (f (g x)), ← sub_neg_eq_add, sub_eq_zero]; exact he'

private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Params (p n : ℕ) := (Fin (n + 1) → Vec p) × Vec (n + 1)

private def encode {p n : ℕ} (s : Vec n) (v : Vec p) : Fin n → Vec p := fun i => s i • v

private def recover {p n : ℕ} (s : Vec n) (u : Fin n → Vec p) := ∑ i, s i • u i

private lemma recover_encode {p n : ℕ} (s : Vec n) (hs : ‖s‖ = 1) (v : Vec p) :
    recover s (encode s v) = v := by
  have h : ∑ i, s i * s i = 1 := by
    simp_rw [← sq]
    rw [← EuclideanSpace.real_norm_sq_eq, hs, one_pow]
  unfold recover encode
  simp_rw [smul_smul]
  rw [← Finset.sum_smul, h, one_smul]

private lemma encode_le {p n : ℕ} (s : Vec n) (hs : ‖s‖ = 1) (v : Vec p) : ‖encode s v‖ ≤ ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  rw [encode, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((PiLp.norm_apply_le s i).trans_eq hs)

/- **Borsuk-Ulam theorem with parameters.** Let `B` be the closed unit ball of `ℝᵖ` and `S` the
unit sphere of `ℝⁿ⁺¹`, and let `m ≤ n`. A continuous map `(g₁, g₂) : B × S → ℝᵖ × ℝᵐ` with
`g₁(v, -s) = g₁(v, s)` and `g₂(v, -s) = -g₂(v, s)`, equal to `(v, 0)` for `‖v‖ = 1`, has a zero. -/
theorem exists_zero_of_even_odd {p m n : ℕ} (hmn : m ≤ n)
    (g₁ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin p))
    (g₂ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (hg₁ : ContinuousOn g₁ (closedBall 0 1 ×ˢ sphere 0 1))
    (hg₂ : ContinuousOn g₂ (closedBall 0 1 ×ˢ sphere 0 1))
    (heven : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin p)) 1,
      ∀ s ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g₁ (v, -s) = g₁ (v, s))
    (hodd : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin p)) 1,
      ∀ s ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g₂ (v, -s) = -g₂ (v, s))
    (hbd₁ : ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
      ∀ s ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g₁ (v, s) = v)
    (hbd₂ : ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
      ∀ s ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g₂ (v, s) = 0) :
    ∃ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin p)) 1,
      ∃ s ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g₁ (v, s) = 0 ∧ g₂ (v, s) = 0 := by
  let S : Set (Params p n) := univ ×ˢ sphere 0 1
  let w := fun x : Params p n => recover x.2 x.1
  let v := fun x : Params p n => (max (1 / 2 : ℝ) ‖w x‖)⁻¹ • w x
  let d := fun x : Params p n => x.1 - encode x.2 (w x)
  let a := fun x : Params p n => max 0 (1 - 2 * ‖d x‖)
  let F := fun x : Params p n =>
    ((2 : ℝ) • x.1 + a x • encode x.2 (g₁ (v x, x.2) - v x), a x • g₂ (v x, x.2))
  have hv (x) : ‖v x‖ ≤ 1 := by
    have h : 0 < max (1 / 2 : ℝ) ‖w x‖ := lt_max_of_lt_left (by norm_num)
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr h).le,
      inv_mul_le_iff₀ h, mul_one]
    exact le_max_right _ _
  have hc : ContinuousOn F S := by
    have hw : Continuous w := by
      unfold w recover
      exact continuous_finsetSum _ fun i _ => ((PiLp.continuous_apply 2 _ i).comp
        continuous_snd).smul ((continuous_apply i).comp continuous_fst)
    have hmax : Continuous (fun x => max (1 / 2 : ℝ) ‖w x‖) := continuous_const.max hw.norm
    have hvc : Continuous v := (hmax.inv₀ fun x =>
      (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 1 / 2) : 0 < max _ ‖w x‖).ne').smul hw
    have h1 := hg₁.comp (hvc.prodMk continuous_snd).continuousOn
      (show MapsTo (fun x : Params p n => (v x,x.2)) S _ from fun x hx =>
        ⟨mem_closedBall_zero_iff.mpr (hv x), hx.2⟩)
    have h2 := hg₂.comp (hvc.prodMk continuous_snd).continuousOn
      (show MapsTo (fun x : Params p n => (v x,x.2)) S _ from fun x hx =>
        ⟨mem_closedBall_zero_iff.mpr (hv x), hx.2⟩)
    have hd : Continuous d := continuous_fst.sub (continuous_pi fun i =>
      ((PiLp.continuous_apply 2 _ i).comp continuous_snd).smul hw)
    have ha : Continuous a := by unfold a; fun_prop
    refine ContinuousOn.prodMk (ContinuousOn.add (continuousOn_fst.const_smul (2 : ℝ))
      (ha.continuousOn.smul ?_)) (ha.continuousOn.smul h2)
    exact continuousOn_pi.mpr fun i => ((PiLp.continuous_apply 2 _ i).comp
      continuous_snd).continuousOn.smul (h1.sub hvc.continuousOn)
  have hedge (x : Params p n) (hs : x ∈ S) (hx : 1 ≤ ‖x.1‖) : F x = ((2 : ℝ) • x.1, 0) := by
    by_cases hd : 1 / 2 ≤ ‖d x‖
    · simp [F, a, max_eq_left (by linarith : 1 - 2 * ‖d x‖ ≤ 0)]
    have hw : 1 / 2 ≤ ‖w x‖ := by
      have h := norm_sub_le_norm_sub_add_norm_sub x.1 (encode x.2 (w x)) 0
      rw [sub_zero, sub_zero] at h
      change ¬ 1 / 2 ≤ ‖x.1 - encode x.2 (w x)‖ at hd
      linarith [encode_le x.2 (mem_sphere_zero_iff_norm.mp hs.2) (w x)]
    have hv' : v x ∈ sphere (0 : Vec p) 1 := by
      unfold v
      rw [max_eq_right hw, mem_sphere_zero_iff_norm]
      exact norm_smul_inv_norm (norm_pos_iff.mp (by linarith : 0 < ‖w x‖))
    have hz : encode x.2 (0 : Vec p) = 0 := by funext i; simp [encode]
    simp [F, hbd₁ _ hv' _ hs.2, hbd₂ _ hv' _ hs.2, hz]
  classical
  let f := fun x : Params p n => if x ∈ S then F x else ((2 : ℝ) • x.1, 0)
  have hS : EqOn f F S := fun _ h => ite_eq_left h
  have ha (x : Params p n) (hx : x ∈ sphere (0 : Params p n) 1) (hs : x ∉ S) : 1 ≤ ‖x.1‖ := by
    rw [mem_sphere_zero_iff_norm, Prod.norm_def] at hx
    rcases max_choice ‖x.1‖ ‖x.2‖ with h | h
    · exact (h.symm.trans hx).ge
    · exact (hs ⟨trivial,mem_sphere_zero_iff_norm.mpr (h.symm.trans hx)⟩).elim
  have hfc : ContinuousOn f (sphere 0 1) := by
    let D := {x : Params p n | 1 ≤ ‖x.1‖}
    have he : EqOn f (fun x : Params p n => ((2 : ℝ) • x.1, 0)) D := by
      intro x hx
      by_cases h : x ∈ S
      · exact (hS h).trans (hedge x h hx)
      · exact ite_eq_right h
    have houter : Continuous (fun x : Params p n => ((2 : ℝ) • x.1, (0 : Vec m))) := by fun_prop
    refine ((hc.congr hS).union_of_isClosed (houter.continuousOn.congr he)
      (isClosed_univ.prod isClosed_sphere)
      (isClosed_le continuous_const continuous_fst.norm)).mono ?_
    exact fun x hx => or_iff_not_imp_left.mpr (ha x hx)
  have hodd' (x : Params p n) (_ : x ∈ sphere (0 : Params p n) 1) : f (-x) = -f x := by
    have hm : -x ∈ S ↔ x ∈ S := by
      simp only [S, mem_prod, Prod.snd_neg, mem_sphere_zero_iff_norm, norm_neg, mem_univ]
    unfold f
    by_cases hx : x ∈ S
    · rw [ite_eq_left (hm.mpr hx), ite_eq_left hx]
      have hw : w (-x) = w x := by simp [w, recover]
      have hve : v (-x) = v x := by simp [v, hw]
      have hd : d (-x) = -d x := by
        unfold d
        rw [hw]
        have h' : encode (-x).2 (w x) = -encode x.2 (w x) := by funext i; simp [encode]
        rw [h', Prod.fst_neg]; abel
      have hae : a (-x) = a x := by simp [a,hd]
      have hvm := mem_closedBall_zero_iff.mpr (hv x)
      refine Prod.ext ?_ ?_
      · funext i
        simp [F, encode, hve, hae, heven _ hvm _ hx.2, add_comm]
      · simp [F, hve, hae, hodd _ hvm _ hx.2]
    · rw [ite_eq_right (mt hm.mp hx), ite_eq_right hx]
      simp
  obtain ⟨x, hx, hz⟩ := odd_zero (F := (Fin (n + 1) → Vec p) × Vec m) (by
    simp only [Params, Vec, finrank_prod, finrank_euclideanSpace_fin]; omega) f hfc hodd'
  have hs : x ∈ S := by
    by_contra hn
    rw [show f x = ((2 : ℝ) • x.1, 0) from ite_eq_right hn] at hz
    have h : (2 : ℝ) • x.1 = 0 := congrArg Prod.fst hz
    rw [smul_eq_zero_iff_right two_ne_zero] at h
    have hh := ha x hx hn
    rw [h, norm_zero] at hh
    exact one_pos.not_ge hh
  rw [hS hs] at hz
  have hs' : ‖x.2‖ = 1 := mem_sphere_zero_iff_norm.mp hs.2
  have hz₁ : (2 : ℝ) • x.1 + a x • encode x.2 (g₁ (v x, x.2) - v x) = 0 := congrArg Prod.fst hz
  have hsmall : ‖w x‖ < 1 / 2 := by
    by_contra! h
    have hvm : v x ∈ sphere (0 : Vec p) 1 := by
      unfold v
      rw [max_eq_right h, mem_sphere_zero_iff_norm]
      exact norm_smul_inv_norm (norm_pos_iff.mp (by linarith : 0 < ‖w x‖))
    rw [hbd₁ _ hvm _ hs.2, sub_self, show encode x.2 (0 : Vec p) = 0 by funext i; simp [encode],
      smul_zero, add_zero, smul_eq_zero_iff_right two_ne_zero] at hz₁
    have hh : w x = 0 := by simp [w, hz₁, recover]
    rw [hh, norm_zero] at h
    exact (by norm_num : (0 : ℝ) < 1 / 2).not_ge h
  let b := g₁ (v x, x.2) - v x
  have he : x.1 = encode x.2 ((-a x / 2) • b) := by
    funext i
    have h := congrFun hz₁ i
    change (2 : ℝ) • x.1 i + a x • x.2 i • b = 0 at h
    change x.1 i = x.2 i • (-a x / 2) • b
    linear_combination (norm := module) (1 / 2 : ℝ) • h
  have hwe : w x = (-a x / 2) • b := by unfold w; rw [he, recover_encode _ hs']
  have haz : a x = 1 := by
    have hd : d x = 0 := by unfold d; rw [hwe, ← he, sub_self]
    simp [a,hd]
  have hve : v x = (2 : ℝ) • w x := by
    unfold v
    rw [max_eq_left hsmall.le, one_div, inv_inv]
  refine ⟨v x,mem_closedBall_zero_iff.mpr (hv x),x.2,hs.2,?_,?_⟩
  · rw [haz] at hwe
    have hb : b = -v x := by rw [hve,hwe]; module
    unfold b at hb
    exact (sub_eq_iff_eq_add.mp hb).trans (neg_add_cancel _)
  · have h : a x • g₂ (v x, x.2) = 0 := congrArg Prod.snd hz
    rwa [haz, one_smul] at h

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
