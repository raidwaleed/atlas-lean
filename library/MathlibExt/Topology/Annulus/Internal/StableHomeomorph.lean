/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.RadialScale
import MathlibExt.Topology.Annulus.Internal.InvertiblePaths
import MathlibExt.Topology.Manifold.SphereSimplicity.Compression
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.UnitInterval
/-!
# Homeomorphisms that are stable up to an isometry

A self-homeomorphism `h` of a finite-dimensional real normed space is *stable up to isometry* if on
every compact set it agrees with a linear isometry followed by a homeomorphism that is the identity
off a compact set. These homeomorphisms are closed under composition. They include every
homeomorphism that moves all points by a bounded amount, every homeomorphism that is the identity on
a nonempty open set and, in Euclidean space, every homeomorphism that is strictly differentiable
with invertible derivative at one point.
That homeomorphisms at bounded distance from the identity are stable is due to E. H. Connell,
*Approximating stable homeomorphisms by piecewise linear ones*, Ann. of Math. 78 (1963), and is
formalized here.
-/

@[expose] public section

open Metric Set Filter Topology

namespace MathlibExt.Topology.Annulus.Internal

-- The homeomorphism `g` is the identity off some compact set.
@[nolint docBlame]
def IsCompactlySupported {X : Type*} [TopologicalSpace X] (g : X ≃ₜ X) : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, g x = x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- On every compact set `h` agrees with a linear isometry followed by a compactly supported
-- homeomorphism.
@[nolint docBlame]
def IsStableUpToIsometry (h : E ≃ₜ E) : Prop :=
  ∀ K : Set E, IsCompact K → ∃ (r : E ≃ₗᵢ[ℝ] E) (g : E ≃ₜ E), IsCompactlySupported g ∧
    ∀ x ∈ K, h x = g (r x)

namespace IsCompactlySupported

variable {X : Type*} [TopologicalSpace X]

-- The identity has compact support.
theorem refl : IsCompactlySupported (Homeomorph.refl X) := ⟨∅, isCompact_empty, fun _ _ => rfl⟩

private theorem trans {f g : X ≃ₜ X} (hf : IsCompactlySupported f) (hg : IsCompactlySupported g) :
    IsCompactlySupported (f.trans g) := by
  obtain ⟨K, hK, hfK⟩ := hf
  obtain ⟨L, hL, hgL⟩ := hg
  refine ⟨K ∪ L, hK.union hL, fun x hx => ?_⟩
  rw [mem_union, not_or] at hx
  rw [Homeomorph.trans_apply, hfK x hx.1, hgL x hx.2]

private theorem symm {f : X ≃ₜ X} (hf : IsCompactlySupported f) : IsCompactlySupported f.symm := by
  obtain ⟨K, hK, hfK⟩ := hf
  exact ⟨K, hK, fun x hx => by rw [Homeomorph.symm_apply_eq, hfK x hx]⟩

-- A conjugate of a compactly supported homeomorphism is compactly supported.
private theorem conj {f : X ≃ₜ X} (hf : IsCompactlySupported f) (h : X ≃ₜ X) :
    IsCompactlySupported ((h.symm.trans f).trans h) := by
  obtain ⟨K, hK, hfK⟩ := hf
  refine ⟨h '' K, hK.image h.continuous, fun x hx => ?_⟩
  have h1 : h.symm x ∉ K := fun h1 => hx ⟨_, h1, h.apply_symm_apply x⟩
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hfK _ h1, h.apply_symm_apply]

-- Homeomorphisms with compact support are stable up to isometry.
theorem isStableUpToIsometry {f : E ≃ₜ E} (hf : IsCompactlySupported f) :
    IsStableUpToIsometry f :=
  fun _ _ => ⟨LinearIsometryEquiv.refl ℝ E, f, hf, fun _ _ => rfl⟩

end IsCompactlySupported

namespace IsStableUpToIsometry

private theorem of_isometry (r : E ≃ₗᵢ[ℝ] E) : IsStableUpToIsometry r.toHomeomorph :=
  fun _ _ => ⟨r, Homeomorph.refl E, .refl, fun _ _ => rfl⟩

private theorem trans {f g : E ≃ₜ E} (hf : IsStableUpToIsometry f) (hg : IsStableUpToIsometry g) :
    IsStableUpToIsometry (f.trans g) := by
  intro K hK
  obtain ⟨r, k, hk, hfr⟩ := hf K hK
  obtain ⟨r', k', hk', hgr⟩ := hg (f '' K) (hK.image f.continuous)
  refine ⟨r.trans r', ((r'.toHomeomorph.symm.trans k).trans r'.toHomeomorph).trans k',
    (hk.conj _).trans hk', fun x hx => ?_⟩
  rw [Homeomorph.trans_apply, hgr _ (mem_image_of_mem f hx), hfr x hx]
  simp

private theorem symm {f : E ≃ₜ E} (hf : IsStableUpToIsometry f) : IsStableUpToIsometry f.symm := by
  intro K hK
  obtain ⟨r, g, hg, hfr⟩ := hf (f.symm '' K) (hK.image f.symm.continuous)
  refine ⟨r.symm, (r.toHomeomorph.trans g.symm).trans r.toHomeomorph.symm, ?_, fun x hx => ?_⟩
  · exact hg.symm.conj r.toHomeomorph.symm
  · have h1 := hfr _ (mem_image_of_mem f.symm hx)
    rw [f.apply_symm_apply] at h1
    have h2 : g.symm x = r (f.symm x) := by rw [Homeomorph.symm_apply_eq, ← h1]
    simp [h2]

-- A homeomorphism of a proper normed space that is the identity on a nonempty open set is stable up
-- to isometry.
private theorem of_eqOn_open [ProperSpace E] {h : E ≃ₜ E} {U : Set E} (hU : IsOpen U)
    (hne : U.Nonempty)
    (hhU : ∀ x ∈ U, h x = x) : IsStableUpToIsometry h := by
  intro K hK
  obtain ⟨u, hu⟩ := hne
  -- a compactly supported homeomorphism `ρ` that moves `K` into `U`
  obtain ⟨ε, hε0, hε⟩ := Metric.isOpen_iff.1 hU u hu
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ K, ‖x - u‖ ≤ M := by
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall u
    exact ⟨max M 1, lt_max_of_lt_right one_pos, fun x hx => by
      rw [← dist_eq_norm]
      exact (hM hx).trans (le_max_left _ _)⟩
  have hb : 0 < min (ε / 2) M := lt_min (by positivity) hM0
  have hb1 : min (ε / 2) M < M + 1 := (min_le_right _ _).trans_lt (by linarith)
  set ρ₀ : E ≃ₜ E := ballPush M (min (ε / 2) M) (M + 1) hM0 hb (by linarith) hb1 with hρ₀
  set ρ : E ≃ₜ E := ((Homeomorph.addRight (-u)).trans ρ₀).trans (Homeomorph.addRight u) with hρ
  have hρapp : ∀ x, ρ x = ρ₀ (x - u) + u := fun x => by simp [hρ, sub_eq_add_neg]
  have hρc : IsCompactlySupported ρ := by
    refine ⟨closedBall u (M + 1), isCompact_closedBall _ _, fun x hx => ?_⟩
    have h1 : M + 1 ≤ ‖x - u‖ := by
      rw [mem_closedBall, dist_eq_norm, not_le] at hx
      exact hx.le
    rw [hρapp, hρ₀, ballPush_apply_of_ge hM0 hb (by linarith) hb1 h1, sub_add_cancel]
  have hρK : ∀ x ∈ K, ρ x ∈ U := by
    intro x hx
    refine hε ?_
    rw [mem_ball, dist_eq_norm, hρapp, add_sub_cancel_right]
    exact (norm_ballPush_le hM0 hb (by linarith) hb1 (hM x hx)).trans_lt
      ((min_le_left _ _).trans_lt (by linarith))
  refine ⟨LinearIsometryEquiv.refl ℝ E, ρ.trans ((h.symm.trans ρ.symm).trans h),
    hρc.trans (hρc.symm.conj h), fun x hx => ?_⟩
  have h1 : h.symm (ρ x) = ρ x := by rw [Homeomorph.symm_apply_eq, hhU _ (hρK x hx)]
  simp [h1]

end IsStableUpToIsometry

section Bounded

-- A homeomorphism of a proper normed space at bounded distance from the identity is stable up to
-- isometry.
private theorem IsStableUpToIsometry.of_bounded [ProperSpace E] {h : E ≃ₜ E} {C : ℝ}
    (hC : ∀ x, ‖h x - x‖ ≤ C) : IsStableUpToIsometry h := by
  intro K hK
  obtain ⟨M, hM0, hKM, hKM'⟩ : ∃ M : ℝ, 0 < M ∧ K ⊆ closedBall 0 M ∧ h '' K ⊆ closedBall 0 M := by
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨M', hM'⟩ := (hK.image h.continuous).isBounded.subset_closedBall 0
    exact ⟨max 1 (max M M'), lt_max_of_lt_left one_pos,
      hM.trans (closedBall_subset_closedBall ((le_max_left _ _).trans (le_max_right _ _))),
      hM'.trans (closedBall_subset_closedBall ((le_max_right _ _).trans (le_max_right _ _)))⟩
  -- conjugate `h` into a ball and extend by the identity
  obtain ⟨g, hg, hg'⟩ := Manifold.SphereSimplicity.compression hM0 h (D := C) fun x => by
    rw [dist_eq_norm]
    exact hC x
  refine ⟨LinearIsometryEquiv.refl ℝ E, g, ⟨closedBall 0 (2 * M), isCompact_closedBall _ _,
    fun x hx => hg' x ?_⟩, fun x hx => ?_⟩
  · rw [mem_closedBall_zero_iff, not_le] at hx
    exact hx.le
  · have h1 := hg x
    rw [Manifold.SphereSimplicity.compress_eq hM0 (mem_closedBall_zero_iff.1 (hKM hx)),
      Manifold.SphereSimplicity.compress_eq hM0
        (mem_closedBall_zero_iff.1 (hKM' (mem_image_of_mem h hx)))] at h1
    exact h1.symm

end Bounded

section Linear

/-- For `0 < δ`, a continuous function that is `1` up to `δ`, `0` from `2 * δ` on, and
`δ⁻¹`-Lipschitz. -/
private noncomputable def cutoff (δ t : ℝ) : ℝ := projIcc (0 : ℝ) 1 zero_le_one (2 - t / δ)

private theorem cutoff_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ δ) : cutoff δ t = 1 := by
  have h1 : t / δ ≤ 1 := (div_le_one hδ).2 ht
  rw [cutoff, projIcc_of_right_le _ (by linarith)]

private theorem cutoff_of_ge {δ t : ℝ} (hδ : 0 < δ) (ht : 2 * δ ≤ t) : cutoff δ t = 0 := by
  have h1 : 2 ≤ t / δ := (le_div_iff₀ hδ).2 ht
  rw [cutoff, projIcc_of_le_left _ (by linarith)]

private theorem cutoff_nonneg (δ t : ℝ) : 0 ≤ cutoff δ t := (projIcc _ _ _ _).2.1

private theorem cutoff_le_one (δ t : ℝ) : cutoff δ t ≤ 1 := (projIcc _ _ _ _).2.2

private theorem abs_cutoff_sub_le {δ : ℝ} (hδ : 0 < δ) (t u : ℝ) :
    |cutoff δ t - cutoff δ u| ≤ |t - u| / δ := by
  refine (abs_projIcc_sub_projIcc _).trans (le_of_eq ?_)
  rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_sub_comm, abs_of_pos hδ]

-- In a proper normed space a Lipschitz-small perturbation of the identity on a ball can be cut
-- off to a compactly supported homeomorphism that agrees with it on the ball of half the radius.
private theorem exists_isCompactlySupported_eq_add [ProperSpace E] {p : E → E} {δ c : ℝ}
    (hδ : 0 < δ)
    (hc : 0 ≤ c) (hc1 : 3 * c < 1) (hp0 : p 0 = 0)
    (hp : ∀ x ∈ closedBall (0 : E) (2 * δ), ∀ y ∈ closedBall (0 : E) (2 * δ),
      ‖p x - p y‖ ≤ c * ‖x - y‖) :
    ∃ g : E ≃ₜ E, IsCompactlySupported g ∧ ∀ x ∈ closedBall (0 : E) δ, g x = x + p x := by
  rcases subsingleton_or_nontrivial E with h | h
  · exact ⟨Homeomorph.refl E, .refl, fun _ _ => Subsingleton.elim _ _⟩
  set q : E → E := fun x => cutoff δ ‖x‖ • p x with hq
  have hq0 : ∀ x : E, 2 * δ ≤ ‖x‖ → q x = 0 := fun x hx => by
    simp only [hq, cutoff_of_ge hδ hx, zero_smul]
  have hpn : ∀ x ∈ closedBall (0 : E) (2 * δ), ‖p x‖ ≤ 2 * δ * c := by
    intro x hx
    have h1 := hp x hx 0 (mem_closedBall_self (by positivity))
    rw [hp0, sub_zero, sub_zero] at h1
    have h2 : ‖x‖ ≤ 2 * δ := by simpa using hx
    calc ‖p x‖ ≤ c * ‖x‖ := h1
      _ ≤ c * (2 * δ) := mul_le_mul_of_nonneg_left h2 hc
      _ = 2 * δ * c := mul_comm _ _
  -- the cut-off perturbation is Lipschitz with constant `3 * c`
  have hcut : ∀ x y : E, |cutoff δ ‖x‖ - cutoff δ ‖y‖| * (2 * δ * c) ≤ 2 * c * ‖x - y‖ := by
    intro x y
    have h1 := (abs_cutoff_sub_le hδ ‖x‖ ‖y‖).trans
      (div_le_div_of_nonneg_right (abs_norm_sub_norm_le x y) hδ.le)
    calc |cutoff δ ‖x‖ - cutoff δ ‖y‖| * (2 * δ * c) ≤ ‖x - y‖ / δ * (2 * δ * c) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * c * ‖x - y‖ := by field_simp
  have hqL : ∀ x y : E, ‖q x - q y‖ ≤ 3 * c * ‖x - y‖ := by
    have key : ∀ x y : E, y ∈ closedBall (0 : E) (2 * δ) → ‖q x - q y‖ ≤ 3 * c * ‖x - y‖ := by
      intro x y hy
      by_cases hx : x ∈ closedBall (0 : E) (2 * δ)
      · have h1 : q x - q y = cutoff δ ‖x‖ • (p x - p y) +
            (cutoff δ ‖x‖ - cutoff δ ‖y‖) • p y := by
          simp only [hq, smul_sub, sub_smul]
          abel
        rw [h1]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (cutoff_nonneg _ _), Real.norm_eq_abs]
        have h2 : cutoff δ ‖x‖ * ‖p x - p y‖ ≤ 1 * (c * ‖x - y‖) :=
          mul_le_mul (cutoff_le_one _ _) (hp x hx y hy) (norm_nonneg _) zero_le_one
        have h3 : |cutoff δ ‖x‖ - cutoff δ ‖y‖| * ‖p y‖ ≤ 2 * c * ‖x - y‖ :=
          (mul_le_mul_of_nonneg_left (hpn y hy) (abs_nonneg _)).trans (hcut x y)
        linarith
      · have hx' : 2 * δ ≤ ‖x‖ := by
          rw [mem_closedBall_zero_iff, not_le] at hx
          exact hx.le
        have h1 : q x - q y = (cutoff δ ‖x‖ - cutoff δ ‖y‖) • p y := by
          rw [hq0 x hx', cutoff_of_ge hδ hx', zero_sub, zero_sub, neg_smul]
        rw [h1, norm_smul, Real.norm_eq_abs]
        have h3 : |cutoff δ ‖x‖ - cutoff δ ‖y‖| * ‖p y‖ ≤ 2 * c * ‖x - y‖ :=
          (mul_le_mul_of_nonneg_left (hpn y hy) (abs_nonneg _)).trans (hcut x y)
        have h4 : 0 ≤ c * ‖x - y‖ := mul_nonneg hc (norm_nonneg _)
        linarith
    intro x y
    by_cases hy : y ∈ closedBall (0 : E) (2 * δ)
    · exact key x y hy
    · by_cases hx : x ∈ closedBall (0 : E) (2 * δ)
      · rw [norm_sub_rev, norm_sub_rev x y]
        exact key y x hx
      · rw [mem_closedBall_zero_iff, not_le] at hx hy
        rw [hq0 x hx.le, hq0 y hy.le, sub_self, norm_zero]
        positivity
  -- a Lipschitz-small perturbation of the identity is a homeomorphism
  obtain ⟨κ, hκ⟩ := exists_homeomorph_id_add (q := q) (K := ⟨3 * c, by positivity⟩)
    (LipschitzWith.of_dist_le_mul fun x y => by rw [dist_eq_norm, dist_eq_norm]; exact hqL x y) hc1
  refine ⟨κ, ⟨closedBall 0 (2 * δ), isCompact_closedBall _ _, fun x hx => ?_⟩, fun x hx => ?_⟩
  · rw [hκ, hq0 x, add_zero]
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact hx.le
  · rw [hκ]
    simp only [hq]
    rw [cutoff_of_le hδ (by simpa using hx), one_smul]

namespace IsStableUpToIsometry

-- A linear automorphism of a proper normed space close to the identity is stable up to isometry.
private theorem of_norm_sub_id_lt [ProperSpace E] {A : E ≃L[ℝ] E}
    (hA : 3 * ‖(A : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ < 1) :
    IsStableUpToIsometry A.toHomeomorph := by
  intro K hK
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨g, hg, hgA⟩ := exists_isCompactlySupported_eq_add (E := E)
    (p := fun x => ((A : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) x) (δ := max M 1)
    (lt_max_of_lt_right one_pos) (norm_nonneg _) hA (map_zero _) fun x _ y _ => by
      rw [← map_sub]
      exact ContinuousLinearMap.le_opNorm _ _
  refine ⟨LinearIsometryEquiv.refl ℝ E, g, hg, fun x hx => ?_⟩
  have h1 := hgA x (closedBall_subset_closedBall (le_max_left _ _) (hM hx))
  change A x = g x
  rw [h1]
  simp

-- A homeomorphism of a proper normed space that is strictly differentiable at some point, with a
-- derivative that is stable up to isometry, is stable up to isometry.
private theorem of_hasStrictFDerivAt [ProperSpace E] {h : E ≃ₜ E} {A : E ≃L[ℝ] E} {x₀ : E}
    (hh : HasStrictFDerivAt h (A : E →L[ℝ] E) x₀) (hA : IsStableUpToIsometry A.toHomeomorph) :
    IsStableUpToIsometry h := by
  have htr : ∀ v : E, IsStableUpToIsometry (Homeomorph.addRight v) := fun v =>
    of_bounded (C := ‖v‖) fun x => by simp
  -- normalize to a homeomorphism `w` with `w 0 = 0` and derivative the identity at `0`
  set w : E ≃ₜ E := ((Homeomorph.addRight x₀).trans h).trans
    ((Homeomorph.addRight (-h x₀)).trans A.symm.toHomeomorph) with hw
  have hwapp : ∀ x, w x = A.symm (h (x + x₀) - h x₀) := fun x => by
    simp [hw, sub_eq_add_neg]
  have hw0 : w 0 = 0 := by rw [hwapp, zero_add, sub_self, map_zero]
  have hwd : HasStrictFDerivAt w (ContinuousLinearMap.id ℝ E) 0 := by
    have h1 : HasStrictFDerivAt (fun x => h (x + x₀)) (A : E →L[ℝ] E) 0 := by
      have h2 : HasStrictFDerivAt (fun x : E => x + x₀) (ContinuousLinearMap.id ℝ E) 0 :=
        (hasStrictFDerivAt_id 0).add_const x₀
      have h3 : HasStrictFDerivAt h (A : E →L[ℝ] E) (0 + x₀) := by rwa [zero_add]
      simpa using h3.comp (0 : E) h2
    have h4 := (A.symm : E →L[ℝ] E).hasStrictFDerivAt.comp (0 : E) (h1.sub_const (h x₀))
    have h5 : (A.symm : E →L[ℝ] E).comp (A : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
      ext x
      simp
    rw [h5] at h4
    exact h4.congr_of_eventuallyEq (Eventually.of_forall fun x => (hwapp x).symm)
  -- cut off the perturbation `w - id` near `0`
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closedBall (0 : E) (2 * δ),
      ∀ y ∈ closedBall (0 : E) (2 * δ), ‖(w x - x) - (w y - y)‖ ≤ 1 / 4 * ‖x - y‖ := by
    have h1 := hwd.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 4)
    rw [Metric.eventually_nhds_iff] at h1
    obtain ⟨ε, hε0, hε⟩ := h1
    refine ⟨ε / 4, by positivity, fun x hx y hy => ?_⟩
    have h2 : dist (x, y) ((0 : E), (0 : E)) < ε := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · exact (mem_closedBall.1 hx).trans_lt (by linarith)
      · exact (mem_closedBall.1 hy).trans_lt (by linarith)
    have h3 := hε h2
    simp only [ContinuousLinearMap.coe_id', id] at h3
    have h4 : (w x - x) - (w y - y) = w x - w y - (x - y) := by abel
    rwa [h4]
  obtain ⟨g, hg, hgw⟩ := exists_isCompactlySupported_eq_add (p := fun x => w x - x) hδ0
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) (by rw [hw0, sub_zero]) hδ
  have hws : IsStableUpToIsometry w := by
    have h1 : IsStableUpToIsometry (w.trans g.symm) := by
      refine of_eqOn_open (U := ball 0 δ) isOpen_ball ⟨0, by simpa using hδ0⟩ fun x hx => ?_
      have h2 := hgw x (ball_subset_closedBall hx)
      rw [Homeomorph.trans_apply, Homeomorph.symm_apply_eq, h2]
      abel
    have h2 := h1.trans hg.isStableUpToIsometry
    have h3 : (w.trans g.symm).trans g = w := by ext x; simp
    rwa [h3] at h2
  have h1 : h = (((Homeomorph.addRight (-x₀)).trans w).trans A.toHomeomorph).trans
      (Homeomorph.addRight (h x₀)) := by
    ext x
    simp [hwapp]
  rw [h1]
  exact (((htr _).trans hws).trans hA).trans (htr _)

-- Along a continuous path of linear automorphisms of a proper normed space, stability at one end
-- gives stability at the other.
private theorem of_path [ProperSpace E] {γ : ℝ → E →L[ℝ] E} (hγ : ContinuousOn γ (Icc 0 1))
    (hinv : ∀ t ∈ Icc (0 : ℝ) 1, ∃ A : E ≃L[ℝ] E, (A : E →L[ℝ] E) = γ t) {A₀ A₁ : E ≃L[ℝ] E}
    (h0 : (A₀ : E →L[ℝ] E) = γ 0) (h1 : (A₁ : E →L[ℝ] E) = γ 1)
    (hA₀ : IsStableUpToIsometry A₀.toHomeomorph) : IsStableUpToIsometry A₁.toHomeomorph := by
  let P : ℝ → Prop := fun t => ∀ A : E ≃L[ℝ] E, (A : E →L[ℝ] E) = γ t →
    IsStableUpToIsometry A.toHomeomorph
  have huniq : ∀ A B : E ≃L[ℝ] E, (A : E →L[ℝ] E) = B → A = B := fun A B h =>
    ContinuousLinearEquiv.coe_injective h
  have hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ u in 𝓝[Icc 0 1] t, P t ↔ P u := by
    intro t ht
    obtain ⟨A, hA⟩ := hinv t ht
    -- close to `t` the quotient is close to the identity
    have h2 : ContinuousWithinAt
        (fun u => 3 * ‖(A.symm : E →L[ℝ] E).comp (γ u) - ContinuousLinearMap.id ℝ E‖) (Icc 0 1) t :=
      continuousWithinAt_const.mul
        (((continuousWithinAt_const (b := (A.symm : E →L[ℝ] E))).clm_comp (hγ t ht)).sub
          continuousWithinAt_const).norm
    have h3 : (A.symm : E →L[ℝ] E).comp (γ t) = ContinuousLinearMap.id ℝ E := by
      rw [← hA]
      ext x
      simp
    have h4 : ∀ᶠ u in 𝓝[Icc 0 1] t,
        3 * ‖(A.symm : E →L[ℝ] E).comp (γ u) - ContinuousLinearMap.id ℝ E‖ < 1 :=
      h2.tendsto.eventually (gt_mem_nhds (by rw [h3, sub_self, norm_zero]; norm_num))
    filter_upwards [h4, self_mem_nhdsWithin] with u hu huI
    obtain ⟨B, hB⟩ := hinv u huI
    have h5 : IsStableUpToIsometry (B.trans A.symm).toHomeomorph := by
      refine of_norm_sub_id_lt ?_
      have h6 : ((B.trans A.symm : E ≃L[ℝ] E) : E →L[ℝ] E) = (A.symm : E →L[ℝ] E).comp (γ u) := by
        rw [← hB]
        ext x
        simp
      rw [h6]
      exact hu
    constructor
    · intro h C hC
      have h6 := h5.trans (h A hA)
      have h7 : (B.trans A.symm).toHomeomorph.trans A.toHomeomorph = C.toHomeomorph := by
        rw [huniq C B (hC.trans hB.symm)]
        ext x
        simp
      rwa [h7] at h6
    · intro h C hC
      have h6 := h5.symm.trans (h B hB)
      have h7 : (B.trans A.symm).toHomeomorph.symm.trans B.toHomeomorph = C.toHomeomorph := by
        rw [huniq C A (hC.trans hA.symm)]
        ext x
        simp
      rwa [h7] at h6
  have h2 : P 0 ↔ P 1 :=
    isPreconnected_Icc.induction₂ (fun t u => P t ↔ P u) hloc
      (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) (by simp) (by simp)
  refine h2.1 (fun A hA => ?_) A₁ h1
  rwa [huniq A A₀ (hA.trans h0.symm)]

-- Every linear automorphism of Euclidean space is stable up to isometry.
private theorem of_continuousLinearEquiv {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsStableUpToIsometry A.toHomeomorph := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- the space is a point
    have h1 : A.toHomeomorph = (LinearIsometryEquiv.refl ℝ _).toHomeomorph :=
      Homeomorph.ext fun x => Subsingleton.elim _ _
    rw [h1]
    exact of_isometry _
  have : NeZero n := ⟨hn⟩
  set L := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  have hLc : Continuous L := LinearMap.continuous_of_finiteDimensional L.toAlgEquiv.toLinearMap
  obtain ⟨σ, γ, hγ, h0, h1, h2⟩ := exists_matrix_path_signMap A
  -- run through the path from the isometry to `A`
  refine of_path (γ := fun t => L (γ (1 - t))) (A₀ := (signMap σ).toContinuousLinearEquiv)
    (hLc.comp (hγ.comp (continuous_const.sub continuous_id))).continuousOn (fun t _ => ?_)
    (ContinuousLinearMap.ext fun x => ?_) (by rw [sub_self]; exact h0.symm)
    (of_isometry (signMap σ))
  · have hu : IsUnit (γ (1 - t)).det := isUnit_iff_ne_zero.2 (h2 _)
    refine ⟨ContinuousLinearEquiv.equivOfInverse (L (γ (1 - t))) (L (γ (1 - t))⁻¹) (fun x => ?_)
      (fun x => ?_), rfl⟩
    · rw [← mul_apply_eq_comp, ← map_mul, Matrix.nonsing_inv_mul _ hu, map_one]
      rfl
    · rw [← mul_apply_eq_comp, ← map_mul, Matrix.mul_nonsing_inv _ hu, map_one]
      rfl
  · rw [sub_zero]
    exact (h1 x).symm

-- A homeomorphism of Euclidean space at bounded distance from one that is strictly
-- differentiable with invertible derivative at some point is stable up to isometry.
theorem of_norm_sub_le_of_hasStrictFDerivAt {n : ℕ}
    {h φ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hC : ∀ x, ‖h x - φ x‖ ≤ C) {A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hφ : HasStrictFDerivAt φ (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x₀) :
    IsStableUpToIsometry h := by
  have h1 : IsStableUpToIsometry (φ.symm.trans h) := of_bounded (C := C) fun y => by
    have h2 := hC (φ.symm y)
    rwa [φ.apply_symm_apply] at h2
  have h2 := (of_hasStrictFDerivAt hφ (of_continuousLinearEquiv A)).trans h1
  have h3 : φ.trans (φ.symm.trans h) = h := by ext x; simp
  rwa [h3] at h2

end IsStableUpToIsometry

end Linear

end MathlibExt.Topology.Annulus.Internal
