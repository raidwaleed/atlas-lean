/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleMinMax
public import Mathlib.Topology.MetricSpace.HausdorffDimension

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleDeformation
import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleMinMaxPush

/-!
# Index of critical points at a min-max level

If every relevant critical point has index above the dimension bound on the parameters, then each
sufficiently low family can be changed into one whose maximum lies below the level by a uniform
amount.
-/

@[expose] public section

open Metric Set Filter Module
open scoped Topology ContDiff

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

private theorem exists_pos_le_list {α : Type*} (l : List α) (φ : α → ℝ) (h : ∀ p ∈ l, 0 < φ p) :
    ∃ m > 0, ∀ p ∈ l, m ≤ φ p := by
  induction l with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons p l ih =>
    obtain ⟨m, hm, h1⟩ := ih fun p' hp' ↦ h p' (by simp [hp'])
    refine ⟨min m (φ p), lt_min hm (h p (by simp)), fun p' hp' ↦ ?_⟩
    rcases List.mem_cons.1 hp' with rfl | hp'
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h1 p' hp')

/- Suppose the critical points at a Cerami level `c` outside an open set `O` have index greater
than `dim U + 2 k + 1`. For families at least `ρ > 0` away from `O`, there is a common lowering
window for compact invariant parameter sets with `d + 1` distinguished coordinates, one of modulus
at least `1 / (d + 1)` at every point. The function is circle invariant, differentiable with locally
Lipschitz derivative, and smooth near all critical points at the level `c`. Boundary values are
below `c`. Each real coordinate slice of the parameter set has Hausdorff dimension less than
`dim U + 2 k + 2`. -/
theorem exists_level_lowering_away {H c : ℝ} {k : ℕ} (d : ℕ) {f : U × W → ℝ}
    (hf : Differentiable ℝ f) (hf' : LocallyLipschitz (fderiv ℝ f))
    (hinv : ∀ u w, ∀ z : ℂ, ‖z‖ = 1 → f (u, z • w) = f (u, w))
    (hbd : ∀ v : U, ‖v‖ = 1 → f (H • v, 0) < c)
    (hC : IsCeramiAt f c)
    (hsm : ∀ x, fderiv ℝ f x = 0 → f x = c → ContDiffAt ℝ ∞ f x)
    {O : Set (U × W)} (ho : IsOpen O) {ρ : ℝ} (hρ : 0 < ρ)
    (hcon : ∀ x, fderiv ℝ f x = 0 → f x = c → x ∉ O →
      ∃ N : Submodule ℝ (U × W), (∀ y ∈ N, y ≠ 0 → fderiv ℝ (fderiv ℝ f) x y y < 0) ∧
        finrank ℝ U + 2 * k + 1 < finrank ℝ N) :
    ∃ ε > (0 : ℝ), ∀ {K : ℕ} (ι : Fin (d + 1) → Fin K)
      (P : Set (U × EuclideanSpace ℂ (Fin K))), IsCompact P →
      (∀ q ∈ P, ∃ j, 1 / ((d : ℝ) + 1) ≤ ‖q.2 (ι j)‖) →
      (∀ q ∈ P, ∀ z : ℂ, ‖z‖ = 1 → (q.1, z • q.2) ∈ P) →
      (∀ j, dimH (P ∩ {q | (q.2 j).im = 0}) < (finrank ℝ U + 2 * k + 2 : ℕ)) →
      ∀ (g : U × EuclideanSpace ℂ (Fin K) → U × W) (a : ℝ), ContinuousOn g P →
      (∀ q ∈ P, ∀ z : ℂ, ‖z‖ = 1 → g (q.1, z • q.2) = ((g q).1, z • (g q).2)) →
      (∀ q ∈ P, ‖q.1‖ = 1 → g q = (H • q.1, 0)) → (∀ q ∈ P, f (g q) ≤ a) → a < c + ε / 2 →
      (∀ q ∈ P, ∀ y ∈ O, ρ ≤ dist (g q) y) →
      ∃ g' : U × EuclideanSpace ℂ (Fin K) → U × W, ContinuousOn g' P ∧
        (∀ q ∈ P, ∀ z : ℂ, ‖z‖ = 1 → g' (q.1, z • q.2) = ((g' q).1, z • (g' q).2)) ∧
        (∀ q ∈ P, ‖q.1‖ = 1 → g' q = (H • q.1, 0)) ∧ ∀ q ∈ P, f (g' q) ≤ c - ε := by
  let C := critSet f c ∩ Oᶜ
  have hK : IsCompact C := (hC.isCompact_critSet hf hf'.continuous).inter_right ho.isClosed_compl
  have hball : ∀ x ∈ C, ∃ b : NegativeBall f (finrank ℝ U + 2 * k + 2), b.x = x ∧
      ∀ v : U, ‖v‖ = 1 → (H • v, 0) ∉ closedBall b.x (3 * b.ρ) := by
    rintro x ⟨hx, hxo⟩
    obtain ⟨N, hN, hNn⟩ := hcon x hx.1 hx.2 hxo
    have hS : IsClosed ((fun v : U ↦ ((H • v, 0) : U × W)) '' sphere 0 1) :=
      ((isCompact_sphere 0 1).image (by fun_prop)).isClosed
    have hxS : x ∉ (fun v : U ↦ ((H • v, 0) : U × W)) '' sphere 0 1 := by
      rintro ⟨v, hv, rfl⟩
      exact (hbd v (by simpa using hv)).ne hx.2
    obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.1 hS.isOpen_compl x hxS
    obtain ⟨b, hb1, hb2⟩ := exists_negativeBall (n := finrank ℝ U + 2 * k + 2) (hsm x hx.1 hx.2) hN
      hNn (show 0 < ε / 4 by positivity)
    refine ⟨b, hb1, fun v hv hmem ↦ ?_⟩
    refine hεS (closedBall_subset_ball (by linarith) (hb1 ▸ hmem)) ⟨v, by simpa using hv, rfl⟩
  choose b hb1 hb2 using hball
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx ↦ ball x (b x hx).ρ)
    fun x hx ↦ ball_mem_nhds x (b x hx).ρ_pos
  obtain ⟨δ₀, hδ₀, hδ'⟩ := hK.exists_cthickening_subset_open
    (isOpen_biUnion fun x _ ↦ isOpen_ball) ht
  let δ := min δ₀ ρ
  have hδ : 0 < δ := lt_min hδ₀ hρ
  -- the list of steps
  set l : List (Fin (d + 1) × NegativeBall f (finrank ℝ U + 2 * k + 2)) :=
    (Finset.univ ×ˢ t).toList.map fun p ↦ (p.1, b p.2 p.2.2) with hl
  have hlb : ∀ p ∈ l, ∀ v : U, ‖v‖ = 1 → (H • v, 0) ∉ closedBall p.2.x (3 * p.2.ρ) := by
    intro p hp
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hp
    exact hb2 a.2 a.2.2
  obtain ⟨ρm, hρm, hρm'⟩ := exists_pos_le_list l (fun p ↦ p.2.ρ) fun p _ ↦ p.2.ρ_pos
  obtain ⟨lm, hlm, hlm'⟩ := exists_pos_le_list l (fun p ↦ p.2.lam) fun p _ ↦ p.2.lam_pos
  have hJ : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  set J : ℝ := ((l.length : ℕ) : ℝ) with hJd
  set r := min ρm (δ / 2) / (J + 1) with hr
  have hmin : 0 < min ρm (δ / 2) := lt_min hρm (half_pos hδ)
  have hr0 : 0 < r := by positivity
  have hrJ : r * (J + 1) = min ρm (δ / 2) := by rw [hr]; field_simp
  have hr1 : r * (J + 1) ≤ ρm := hrJ.trans_le (min_le_left _ _)
  have hr2 : r * (J + 1) ≤ δ / 2 := hrJ.trans_le (min_le_right _ _)
  have hJr : 0 ≤ J * r := by positivity
  set Δ := lm * r ^ 2 / 2 with hΔ
  have hΔ0 : 0 < Δ := by positivity
  -- the boundary values lie below the level
  obtain ⟨m, hm, hm'⟩ : ∃ m > 0, ∀ v : U, ‖v‖ = 1 → m ≤ c - f (H • v, 0) := by
    obtain ⟨m, hm, hm'⟩ := (isCompact_sphere (0 : U) 1).exists_forall_le'
      (f := fun v ↦ c - f (H • v, 0)) (a := 0)
      (continuous_const.sub (hf.continuous.comp (by fun_prop))).continuousOn
      fun v hv ↦ sub_pos.2 (hbd v (by simpa using hv))
    exact ⟨m, hm, fun v hv ↦ hm' v (by simpa using hv)⟩
  -- the deformation
  obtain ⟨ε, ⟨hε, hεη⟩, h, hh, hhe, hh1, hh2, hh3⟩ :=
    exists_deformation_of_cerami hf hf' hinv hC
    (isOpen_thickening (δ := δ / 2) (E := critSet f c))
    (fun x e1 e2 ↦ self_subset_thickening (half_pos hδ) _ ⟨e1, e2⟩)
    (lt_min (show 0 < Δ / 4 by positivity) hm)
  refine ⟨ε, hε, ?_⟩
  intro K ι P hp hsphere hpinv hdim g₀ a hgc hge hgb hg₀' ha havoid
  let l' := l.map (fun p => (ι p.1, p.2))
  have hl' : (l'.length : ℝ) = J := by simp [l', hJd]
  have hmem (p) (hp : p ∈ l') : ∃ q ∈ l, q.2 = p.2 := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨q, hq, rfl⟩
  have hη : 0 < ε / (2 * (J + 1)) := by positivity
  obtain ⟨g₁, h1, h2, h3, h4, h5, h6⟩ := exists_push_list hf hf'.continuous hinv
    hp hpinv (n := finrank ℝ U + 2 * k + 2) hdim
    (show (0 : ℝ) < 1 / ((d : ℝ) + 1) by positivity) hr0 hη l'
    (fun p hp ↦ by
      obtain ⟨q, hq, he⟩ := hmem p hp
      rw [← he]
      exact (by nlinarith : r ≤ ρm).trans (hρm' q hq)) (Δ := Δ)
    (fun p hp ↦ by
      obtain ⟨q, hq, he⟩ := hmem p hp
      rw [← he, hΔ]
      have := hlm' q hq
      gcongr) hgc hge
  simp only [hl'] at h3 h4 h6
  have hηJ : J * (ε / (2 * (J + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hε1 : ε < Δ / 4 := hεη.trans_le (min_le_left _ _)
  refine ⟨h ∘ g₁, hh.comp_continuousOn h1, ?_, ?_, ?_⟩
  · intro q hq z hz
    change h (g₁ (phaseMul z q)) = phaseMul z (h (g₁ q))
    rw [h2 q hq z hz]
    exact hhe _ z hz
  · intro q hq hq1
    have e1 : g₀ q = (H • q.1, 0) := hgb q hq hq1
    have e2 : g₁ q = (H • q.1, 0) := by
      rw [h5 q hq (by rw [e1]) fun p hp ↦ by
        obtain ⟨q', hq', he⟩ := hmem p hp
        rw [e1, ← he]
        exact hlb q' hq' _ hq1, e1]
    rw [Function.comp_apply, e2]
    refine hh2 _ ((min_le_right _ _).trans ((hm' _ hq1).trans ?_))
    rw [abs_sub_comm]
    exact le_abs_self _
  · intro q hq
    have e0 : f (g₁ q) ≤ c + ε := by linarith [h4 q hq, hg₀' q hq]
    by_cases hqO : g₁ q ∈ thickening (δ / 2) (critSet f c)
    · obtain ⟨i, hj⟩ := hsphere q hq
      let j := ι i
      have hq0 : q.2 j ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hj)
      have hz : ‖(starRingEnd ℂ) (phase j q)‖ = 1 := by rw [RCLike.norm_conj, norm_phase hq0]
      have e4 : sliceVal j g₀ q ∈ cthickening δ₀ C := by
        obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hqO
        let z := starRingEnd ℂ (phase j q)
        have hclose : dist (sliceVal j g₀ q) (phaseMul z y) < δ := by
          rw [dist_eq_norm] at hxy ⊢
          unfold sliceVal z
          rw [phaseMul_sub, norm_phaseMul hz]
          have e7 := norm_sub_le_norm_sub_add_norm_sub (g₀ q) (g₁ q) y
          have e8 := h3 q hq
          rw [norm_sub_rev] at e8
          nlinarith
        have hnot : phaseMul z y ∉ O := by
          intro hmem
          have hh := havoid (phaseMul z q) (hpinv q hq z hz) _ hmem
          have heq : g₀ (phaseMul z q) = sliceVal j g₀ q := hge q hq z hz
          rw [heq] at hh
          exact (hclose.trans_le (min_le_right _ _)).not_ge hh
        exact mem_cthickening_of_dist_le _ _ _ _ ⟨phaseMul_mem_critSet hf hinv hz hy, hnot⟩
          (hclose.le.trans (min_le_left _ _))
      obtain ⟨x, hxt, hx⟩ := mem_iUnion₂.1 (hδ' e4)
      have hpi : (i, b x x.2) ∈ l :=
        List.mem_map.2 ⟨(i, x), by simpa using hxt, rfl⟩
      have hpl : (j, b x x.2) ∈ l' := List.mem_map.mpr ⟨_, hpi, rfl⟩
      have e6 : sliceVal j g₀ q ∈ ball (b x x.2).x (2 * (b x x.2).ρ - J * r) := by
        rw [hb1]
        refine ball_subset_ball ?_ hx
        have e8 := hρm' _ hpi
        simp only at e8
        nlinarith [(b x x.2).ρ_pos]
      have e9 := h6 _ hpl q hq hj e6
      have e10 := hh1 (g₁ q)
      rw [Function.comp_apply]
      linarith [hg₀' q hq]
    · exact hh3 _ e0 hqO

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
