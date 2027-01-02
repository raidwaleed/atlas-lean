/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleCollar
public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleIndexLower
import Mathlib.Tactic

/-!
# Surgery along a differentiable collar

Separate the dimension estimate from the estimates on the function. Where the collar joins
the unchanged part, the new coordinates have weight zero. On the other edge only the phase
and negative coordinates are retained.
-/

@[expose] public section

open Set Metric Module
open scoped ComplexConjugate

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {k K : ℕ} {H : ℝ} [MeasurableSpace U] [BorelSpace U]

omit [FiniteDimensional ℂ W] in
/- Let the inner tube `d ≤ 2` have equivariant slice coordinates, a phase and a vector in a space
of dimension less than `dim U + 2 k`, and collapse each fibre of the inner boundary `d = 1` onto
them. A continuous equivariant family on the retained part `d ≥ 1` that is constant on the collapsed
fibres gives a family on some parameter set of order `k` with precisely the same image. The tube
does not meet the parameter boundary. -/
theorem excise_collar {P : Set (U × EuclideanSpace ℂ (Fin K))} (hp : IsParam k P)
    {d : U × EuclideanSpace ℂ (Fin K) → ℝ} (hd : ContinuousOn d P)
    (hi : ∀ q ∈ P, ∀ z : ℂ, ‖z‖ = 1 → d (phaseMul z q) = d q)
    (hb : ∀ q ∈ P, ‖q.1‖ = 1 → 2 < d q)
    {z : U × EuclideanSpace ℂ (Fin K) → ℂ} {v : U × EuclideanSpace ℂ (Fin K) → V}
    (hdim : finrank ℝ V < finrank ℝ U + 2 * k)
    (hdiff : ∀ q ∈ P, d q ≤ 2 → DifferentiableAt ℝ d q ∧ DifferentiableAt ℝ z q ∧
      DifferentiableAt ℝ v q)
    (hu : ∀ q ∈ P, d q ≤ 2 → ‖z q‖ = 1)
    (he : ∀ q ∈ P, d q ≤ 2 → ∀ t : ℂ, ‖t‖ = 1 → z (phaseMul t q) = t * z q ∧
      v (phaseMul t q) = v q)
    {g : U × EuclideanSpace ℂ (Fin K) → U × W}
    (hg : IsFamily H {q ∈ P | 1 ≤ d q} g)
    (hfib : ∀ q ∈ P, d q = 1 → ∀ y ∈ P, d y = 1 → z q = z y → v q = v y → g q = g y) :
    ∃ (J : ℕ) (R : Set (U × EuclideanSpace ℂ (Fin J)))
      (h : U × EuclideanSpace ℂ (Fin J) → U × W), IsParam k R ∧ IsFamily H R h ∧
      h '' R = g '' {q ∈ P | 1 ≤ d q} := by
  obtain ⟨J, E, hE, hE₁, hEq, hEo, hEi, hinj⟩ := exists_collar_map U V K
  let Q := {q ∈ P | 1 ≤ d q}
  let S := {q ∈ P | d q ≤ 1}
  let A := {q ∈ Q | d q ≤ 2}
  let B := {q ∈ Q | 2 ≤ d q}
  let a := fun q => min (d q - 1) 1
  let e := fun q => E (q, a q, z q, v q)
  have hsub : Q ⊆ P := fun _ h => h.1
  have hQ : IsCompact Q := hp.isCompact.of_isClosed_subset
    (hp.isCompact.isClosed.isClosed_le continuousOn_const hd) hsub
  have hS : IsCompact S := hp.isCompact.of_isClosed_subset
    (hp.isCompact.isClosed.isClosed_le hd continuousOn_const)
    (fun _ h => h.1)
  have hc : Q = A ∪ B := by ext q; simp only [A, B, mem_ofPred_eq, mem_union]; grind
  have ha (q) (hq : q ∈ Q) : a q ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (sub_nonneg.mpr hq.2) zero_le_one, min_le_right _ _⟩
  have hn (q) (hq : q ∈ Q) : ‖q.2‖ = 1 := mem_sphere_zero_iff_norm.mp (hp.subset hq.1).2
  have hao (q) (hq : 2 ≤ d q) : a q = 1 := min_eq_right (by linarith)
  have haz (q) (hq : d q = 1) : a q = 0 := by simp [a, hq]
  have hz (q) (hq : q ∈ Q) : a q = 1 ∨ ‖z q‖ = 1 := by
    rcases le_total (d q) 2 with h | h
    · exact Or.inr (hu _ hq.1 h)
    · exact Or.inl (hao q h)
  have hf := hdiff
  have hDA : DifferentiableOn ℝ e A := by
    have hh : DifferentiableOn ℝ (fun q => E (q, d q - 1, z q, v q)) A := by
      intro q hq
      obtain ⟨hdq, hzq, hvq⟩ := hf q hq.1.1 hq.2
      have heq : a q = d q - 1 := min_eq_left (by linarith [hq.2])
      have hE' := (hE _ _ _ (v q) (hn q hq.1) (ha q hq.1) (hz q hq.1)).1
      rw [heq] at hE'
      exact (hE'.comp q (differentiableAt_id.prodMk
        ((hdq.sub_const _).prodMk (hzq.prodMk hvq)))).differentiableWithinAt
    exact hh.congr (fun q hq => by unfold e a; rw [min_eq_left (by linarith [hq.2])])
  have hDB : DifferentiableOn ℝ e B := by
    have hh : DifferentiableOn ℝ (fun q => E (q, 1, 0, 0)) B := by
      intro q hq
      have hE' := (hE q 1 0 0 (hn q hq.1) ⟨zero_le_one, le_rfl⟩ (Or.inl rfl)).1
      exact (hE'.comp q (differentiableAt_id.prodMk
        (differentiableAt_const _))).differentiableWithinAt
    exact hh.congr fun q hq => by unfold e; rw [hao q hq.2, hEo]
  have hce : ContinuousOn e Q := by
    rw [hc]
    exact hDA.continuousOn.union_of_isClosed hDB.continuousOn
      (hQ.isClosed.isClosed_le (hd.mono hsub) continuousOn_const)
      (hQ.isClosed.isClosed_le continuousOn_const (hd.mono hsub))
  have hiQ (q) (hq : q ∈ Q) (t : ℂ) (ht : ‖t‖ = 1) : phaseMul t q ∈ Q :=
    ⟨hp.smul_mem _ hq.1 _ ht, (hi _ hq.1 _ ht).symm ▸ hq.2⟩
  have heq (q) (hq : q ∈ Q) (t : ℂ) (ht : ‖t‖ = 1) : e (phaseMul t q) = phaseMul t (e q) := by
    have h' : a (phaseMul t q) = a q := by unfold a; rw [hi q hq.1 t ht]
    unfold e
    rw [h', ← hEq q _ _ _ _ ht]
    rcases le_total (d q) 2 with h | h
    · rw [(he q hq.1 h t ht).1, (he q hq.1 h t ht).2]
    · rw [hao q h, hEo, hEo (phaseMul t q) (t * z q)]
  have hball : MapsTo e Q (closedBall 0 1 ×ˢ sphere 0 1) := by
    intro q hq
    refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_sphere_zero_iff_norm.mpr
      (hE _ _ _ _ (hn q hq) (ha q hq) (hz q hq)).2⟩
    unfold e
    rw [hE₁, norm_smul, Real.norm_of_nonneg (ha q hq).1]
    exact (mul_le_of_le_one_right (ha _ hq).1
      (mem_closedBall_zero_iff.mp (hp.subset hq.1).1)).trans (ha _ hq).2
  have hparam : IsParam k (e '' Q) := by
    refine hp.excise hQ hS (by ext q; simp only [Q, S, mem_ofPred_eq, mem_union]; grind) hiQ
      (fun q hq t ht => ⟨hp.smul_mem _ hq.1 _ ht, (hi _ hq.1 _ ht).symm ▸ hq.2⟩)
      (fun q hq h => ⟨hq, by linarith [hb _ hq h]⟩) hce heq hball ?_ ?_
      (p := z) (v := v) ?_ ?_ ?_ ?_ ?_ hdim ?_
    · intro q hq h
      unfold e
      rw [hE₁, hao _ (hb _ hq.1 h).le, one_smul]
    · rw [hc, image_union, dimH_union]
      exact max_le (hDA.dimH_image_le.trans ((dimH_mono (show A ⊆ P from fun _ h => h.1.1)).trans
        hp.dimH_le)) (hDB.dimH_image_le.trans ((dimH_mono (show B ⊆ P from fun _ h => h.1.1)).trans
          hp.dimH_le))
    · exact fun q hq => (hf q hq.1 (by linarith [hq.2])).2.1.continuousAt.continuousWithinAt
    · exact fun q hq => hu _ hq.1 (by linarith [hq.2])
    · exact fun q hq t ht => (he q hq.1 (by linarith [hq.2]) t ht).1
    · exact fun q hq => (hf q hq.1 (by linarith [hq.2])).2.2.continuousAt.continuousWithinAt
    · exact fun q hq t ht => (he q hq.1 (by linarith [hq.2]) t ht).2
    · intro q hq y hy he'
      unfold e
      rw [haz _ (hq.2.2.antisymm hq.1.2), haz _ (hy.2.2.antisymm hy.1.2),
        hEi q _ _ (hu _ hq.1.1 (by linarith [hq.2.2])),
        hEi y _ _ (hu _ hy.1.1 (by linarith [hy.2.2])), he']
  obtain ⟨h, hh, he'⟩ := hg.descend hQ hiQ hce heq (by
    intro q hq hv
    unfold e at hv ⊢
    rw [hE₁, norm_smul, Real.norm_of_nonneg (ha q hq).1] at hv
    have h1 := mul_le_of_le_one_right (ha _ hq).1 (mem_closedBall_zero_iff.mp (hp.subset hq.1).1)
    rw [hE₁, le_antisymm (ha q hq).2 (hv ▸ h1 : 1 ≤ a q), one_smul]) (by
    intro q hq y hy hxy
    rcases hinj _ _ _ _ _ _ _ _ (hn q hq) (hn y hy) (ha _ hq) (ha _ hy) (hz _ hq) (hz _ hy) hxy with
      h | ⟨h₁, h₂, h₃, h₄⟩
    · rw [h]
    have h0 (q) (h : a q = 0) : d q = 1 := by unfold a at h; grind
    exact hfib q hq.1 (h0 _ h₁) y hy.1 (h0 _ h₂) h₃ h₄)
  exact ⟨J, _, h, hparam, hh, by rw [image_image]; exact image_congr he'⟩

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
