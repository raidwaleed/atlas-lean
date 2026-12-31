/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleIsolation
import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleCollarSurgery
import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleShell
import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleSmoothFamily
import Mathlib.Tactic

/-!
# Exclusion of nondegenerate critical circles of low index

Use the transverse negative projection on a collar and delete its interior. At the inner edge
the new family depends only on the phase and the projected vector. Contracting the other
coordinates in parameter space preserves the intersection property when the negative space
has dimension less than `dim U + 2k`. This gives a two-sided estimate at one min-max level.
-/

@[expose] public section

open Set Metric Module Filter
open scoped Topology ComplexConjugate ContDiff

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

open OrbitSlice

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {x : U × W} {f : U × W → ℝ} {H c : ℝ} {k K : ℕ} [MeasurableSpace U] [BorelSpace U]

private theorem replace_collar {P : Set (U × EuclideanSpace ℂ (Fin K))} (hp : IsParam k P)
    {g : U × EuclideanSpace ℂ (Fin K) → U × W} (hg : IsFamily H P g) (hd : Differentiable ℝ g)
    {a : ℝ} (hlevel : ∀ q ∈ P, f (g q) ≤ a) {N : Submodule ℝ (U × W)} (p : U × W →L[ℝ] N)
    (hdim : finrank ℝ N < finrank ℝ U + 2 * k) {r ρ σ : ℝ} (hr : 0 < r)
    (hrx : 2 * r < ‖x.2‖ ^ 2) (hσ : 0 < σ)
    (hfar : ∀ y, 2 * r ≤ radius x y → ρ ≤ dist y x)
    (hshell : ∀ q ∈ P, radius x (g q) ∈ Icc r (2 * r) → ∀ t ∈ Icc (0 : ℝ) 1,
      let w := phaseMul (angle x (g q)) (slide x p (rep x (g q)) t)
      f w ≤ a ∧ dist w (g q) ≤ σ ∧ ρ ≤ dist w x) :
    ∃ h : LevelFamily H k f a, (∀ q ∈ h.P, ∃ y ∈ P, dist (h.g q) (g y) ≤ σ) ∧
      ∀ q ∈ h.P, ρ ≤ dist (h.g q) x := by
  let d := fun q => radius x (g q) / r
  let z := fun q => angle x (g q)
  let y := fun q => rep x (g q)
  let v := fun q => p (y q - x)
  let F := fun q => phaseMul (z q) (slide x p (y q) (2 - d q))
  let h := fun q => if d q ≤ 2 then F q else g q
  let Q := {q ∈ P | 1 ≤ d q}
  let A := {q ∈ Q | d q ≤ 2}
  let B := {q ∈ Q | 2 ≤ d q}
  have hc : Continuous d := ((continuous_radius x).comp hd.continuous).div_const _
  have he (q) (hq : q ∈ P) (t : ℂ) (ht : ‖t‖ = 1) : g (phaseMul t q) = phaseMul t (g q) :=
    hg.equivariant _ hq _ ht
  have hi (q) (hq : q ∈ P) (t : ℂ) (ht : ‖t‖ = 1) : d (phaseMul t q) = d q := by
    unfold d
    rw [he q hq t ht, radius_phase x _ t ht]
  have hb (q) (hq : q ∈ P) (hv : ‖q.1‖ = 1) : 2 < d q := by
    exact (lt_div_iff₀ hr).mpr (hrx.trans_le (radius_fixed _ _ (by rw [hg.boundary _ hq hv])))
  have hn (q) (h : d q ≤ 2) : coord x (g q) ≠ 0 := coord_ne _ (((div_le_iff₀ hr).mp h).trans_lt hrx)
  have hy (q) (hq : q ∈ P) (t : ℂ) (ht : ‖t‖ = 1) : y (phaseMul t q) = y q := by
    unfold y
    rw [he q hq t ht, rep_phase _ _ _ ht]
  have hz (q) (hq : q ∈ P) (t : ℂ) (ht : ‖t‖ = 1) : z (phaseMul t q) = t * z q := by
    unfold z
    rw [he q hq t ht, angle_phase _ _ _ ht]
  have hA : EqOn h F A := fun q hq => ite_eq_left hq.2
  have hB : EqOn h g B := by
    intro q hq
    rcases hq.2.eq_or_lt with heq | hl
    · have hu := unrotate x (hn _ heq.ge)
      unfold h F
      rw [ite_eq_left heq.ge, ← heq, sub_self]
      simpa [slide, y, z] using hu
    · exact ite_eq_right hl.not_ge
  have hcont : ContinuousOn F A := by
    have hy' : ContinuousOn y A := fun q hq =>
      ((diff_near x (hn _ hq.2)).2.2.comp q (hd q)).continuousAt.continuousWithinAt
    have hz' : ContinuousOn z A := fun q hq =>
      ((diff_near x (hn _ hq.2)).2.1.comp q (hd q)).continuousAt.continuousWithinAt
    refine ContinuousOn.phaseMul hz' ?_
    unfold slide
    fun_prop
  have hfamily : IsFamily H Q h := by
    refine ⟨?_, ?_, ?_⟩
    · have hQ : IsClosed Q := hp.isCompact.isClosed.inter (isClosed_le continuous_const hc)
      have hcov : Q = A ∪ B := by ext q; simp only [A, B, mem_ofPred_eq, mem_union]; grind
      rw [hcov]
      exact (hcont.congr hA).union_of_isClosed (hd.continuous.continuousOn.congr hB)
        (hQ.inter (isClosed_le hc continuous_const)) (hQ.inter (isClosed_le continuous_const hc))
    · intro q hq t ht
      change h (phaseMul t q) = phaseMul t (h q)
      unfold h F
      rw [hi q hq.1 t ht, hz q hq.1 t ht, hy q hq.1 t ht, he q hq.1 t ht]
      split
      · rw [phaseMul_phaseMul]
      · rfl
    · intro q hq hv
      rw [hB ⟨hq, (hb q hq.1 hv).le⟩, hg.boundary _ hq.1 hv]
  have hdiff (q) (_ : q ∈ P) (hq : d q ≤ 2) : DifferentiableAt ℝ d q ∧
      DifferentiableAt ℝ z q ∧ DifferentiableAt ℝ v q := by
    obtain ⟨h₁, h₂, h₃⟩ := diff_near x (hn q hq)
    refine ⟨?_, h₂.comp q (hd q), p.differentiableAt.comp q ((h₃.comp q (hd q)).sub_const x)⟩
    unfold d
    simp only [div_eq_mul_inv]
    exact (h₁.comp q (hd q)).mul_const _
  have hh (q) (h1 : d q = 1) : h q = phaseMul (z q) (x + (v q : U × W)) := by
    unfold h F slide
    rw [ite_eq_left (by linarith : d q ≤ 2), h1]
    norm_num [v]
  obtain ⟨J, R, h', hR, hg', heq⟩ := excise_collar hp hc.continuousOn hi hb hdim hdiff
    (fun q _ hq => angle_unit _ (hn q hq))
    (fun q hq _ t ht => ⟨hz q hq t ht, by unfold v; rw [hy q hq t ht]⟩) hfamily
    (fun q _ hq q' _ hq' hzz hv => by rw [hh q hq, hh q' hq', hzz, hv])
  have hgood (q) (hq : q ∈ Q) : f (h q) ≤ a ∧ dist (h q) (g q) ≤ σ ∧ ρ ≤ dist (h q) x := by
    rcases le_total (d q) 2 with h₁ | h₁
    · have h₂ : 1 ≤ d q := hq.2
      have h₃ : r ≤ radius x (g q) := by simpa using (le_div_iff₀ hr).mp h₂
      rw [hA ⟨hq, h₁⟩]
      exact hshell _ hq.1 ⟨h₃, (div_le_iff₀ hr).mp h₁⟩ (2 - d q) ⟨by linarith, by linarith⟩
    · rw [hB ⟨hq, h₁⟩, dist_self]
      exact ⟨hlevel _ hq.1, hσ.le, hfar _ ((le_div_iff₀ hr).mp h₁)⟩
  have hpre (q) (hq : q ∈ R) : ∃ y ∈ Q, h y = h' q := by
    have hm := mem_image_of_mem h' hq
    rw [heq] at hm
    exact hm
  refine ⟨⟨J, R, h', hR, hg', ?_⟩, ?_, ?_⟩
  · intro q hq
    obtain ⟨w, hw, he'⟩ := hpre q hq
    rw [← he']; exact (hgood _ hw).1
  · intro q hq
    obtain ⟨w, hw, he'⟩ := hpre q hq
    refine ⟨w, hw.1, ?_⟩
    change dist (h' q) (g w) ≤ σ
    rw [← he']; exact (hgood _ hw).2.1
  · intro q hq
    obtain ⟨w, hw, he'⟩ := hpre q hq
    change ρ ≤ dist (h' q) x
    rw [← he']; exact (hgood _ hw).2.2

/- A nondegenerate free critical orbit is locally removable if every negative space has
real dimension strictly less than `dim U + 2k`. -/
private theorem locallyRemovable_of_low_index (hf : Differentiable ℝ f)
    (hinv : ∀ u w, ∀ z : ℂ, ‖z‖ = 1 → f (u, z • w) = f (u, w))
    (hx : x ∈ critSet f c) (hsm : ContDiffAt ℝ ∞ f x) (hne : x.2 ≠ 0)
    (hker : ∀ v, fderiv ℝ (fderiv ℝ f) x v = 0 → ∃ a : ℝ, v = (0, (a * Complex.I) • x.2))
    (hneg : ∀ N : Submodule ℝ (U × W), (∀ y ∈ N, y ≠ 0 → fderiv ℝ (fderiv ℝ f) x y y < 0) →
      finrank ℝ N + 2 ≤ finrank ℝ U + 2 * k + 1) : LocallyRemovable H k f c x := by
  have hk (v) (h : fderiv ℝ (fderiv ℝ f) x v = 0) :
      ∃ a : ℝ, v = a • ((0 : U), Complex.I • x.2) := by
    obtain ⟨a, rfl⟩ := hker v h
    exact ⟨a, Prod.ext (smul_zero a).symm (by simp [mul_smul, Complex.coe_smul])⟩
  refine removable_of_avoid_center hf hinv hx hsm hne hk ?_
  intro σ hσ
  obtain ⟨N, p, r, ρ, hN, hr, hrx, hρ, hfar, hshell⟩ :=
    exists_shell hf hinv hx.1 hsm hne hk (half_pos hσ)
  have hdim : finrank ℝ N < finrank ℝ U + 2 * k := by have := hneg _ hN; omega
  refine ⟨ρ, hρ, ρ / 2, half_pos hρ, ?_⟩
  intro ε hε g
  obtain ⟨h, hh, hdiff, hlevel, hclose⟩ := g.smooth hf.continuous hε.1 (half_pos hσ)
  have hmax (q) (hq : q ∈ g.P) : f (h q) ≤ c + 2 * ε := by linarith [hlevel _ hq]
  obtain ⟨b, hb, hsep⟩ := replace_collar g.param hh hdiff hmax p hdim hr hrx (half_pos hσ) hfar (by
    intro q hq hy t ht
    have h' := hshell _ hy (by linarith [hmax q hq, hε.2, hx.2]) t ht
    exact ⟨h'.1.trans (max_le (hmax q hq) (by linarith [hx.2, hε.1])), h'.2⟩)
  refine ⟨b, ?_, hsep⟩
  intro q hq
  obtain ⟨y, hy, hdist⟩ := hb q hq
  exact ⟨y, hy, (dist_triangle _ (h y) _).trans (by linarith [hclose y hy])⟩

/- **Two-sided index bound.** At a Cerami min-max level above the boundary values, with a lower
bound as in `IsSetBound` and with smoothness near the critical set, there is a critical point of
index at most `dim U + 2k + 1` which is not a transversely nondegenerate free circle of index
strictly less than `dim U + 2k`. -/
theorem exists_critical_setValue_two_sided (hf : Differentiable ℝ f)
    (hf' : LocallyLipschitz (fderiv ℝ f))
    (hinv : ∀ u w, ∀ z : ℂ, ‖z‖ = 1 → f (u, z • w) = f (u, w)) {β : ℝ}
    (hβ : IsSetBound H k f β)
    (hbd : ∀ v : U, ‖v‖ = 1 → f (H • v, 0) < setValue H k f)
    (hC : IsCeramiAt f (setValue H k f))
    (hsm : ∀ x, fderiv ℝ f x = 0 → f x = setValue H k f → ContDiffAt ℝ ∞ f x) :
    ∃ x, fderiv ℝ f x = 0 ∧ f x = setValue H k f ∧ IndexAtMost f (finrank ℝ U + 2 * k + 1) x ∧
      ¬ (x.2 ≠ 0 ∧ (∀ v, fderiv ℝ (fderiv ℝ f) x v = 0 → ∃ a : ℝ, v = (0, (a * Complex.I) • x.2)) ∧
        ∀ N : Submodule ℝ (U × W), (∀ y ∈ N, y ≠ 0 → fderiv ℝ (fderiv ℝ f) x y y < 0) →
          finrank ℝ N + 2 ≤ finrank ℝ U + 2 * k + 1) := by
  obtain ⟨x, hx, hi, hn⟩ := exists_critical_not_removable hf hf' hinv hβ hbd hC hsm
  exact ⟨x, hx.1, hx.2, hi, fun h => hn (locallyRemovable_of_low_index hf hinv hx
    (hsm x hx.1 hx.2) h.1 h.2.1 h.2.2)⟩

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
