/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleSets
public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleMinMaxDirection
import MathlibExt.Topology.Homotopy.SphereLowerHomotopy
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic

/-!
# Surgery on parameter sets

Suppose the parameters are covered by two closed pieces. Keep the first piece, changing its
coordinates so the common boundary factors through a phase and a low-dimensional vector. A
nowhere-zero test on the resulting set would give a nowhere-zero test on the old parameter
set: normalize the test, divide out the phase, and extend across the deleted piece.
-/

@[expose] public section

open Set Metric Module NormedSpace
open scoped ComplexConjugate

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {k K J : ℕ} {P Q S : Set (U × EuclideanSpace ℂ (Fin K))}

omit [FiniteDimensional ℝ U] [FiniteDimensional ℂ W] in
private lemma normalize_phase (z : ℂ) (hz : ‖z‖ = 1) (x : U × W) :
    normalize (phaseMul z x) = phaseMul z (normalize x) := by
  unfold NormedSpace.normalize
  rw [norm_phaseMul hz]
  exact Prod.ext rfl (smul_comm _ z _)

/- If a continuous map on a compact set is constant on the fibres of a second continuous map,
then it descends continuously to the image of that map. -/
private theorem continuous_descent_compact {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace Z] [Nonempty Z] {A : Set X} (ha : IsCompact A)
    {f : X → Y} {g : X → Z} (hf : ContinuousOn f A) (hg : ContinuousOn g A)
    (he : ∀ x ∈ A, ∀ y ∈ A, f x = f y → g x = g y) :
    ∃ h : Y → Z, ContinuousOn h (f '' A) ∧ ∀ x ∈ A, h (f x) = g x := by
  classical
  let h (y : Y) := if hy : y ∈ f '' A then g hy.choose else Classical.arbitrary Z
  have hh (x) (hx : x ∈ A) : h (f x) = g x := by
    have hx' := mem_image_of_mem f hx
    rw [show h (f x) = g hx'.choose from dite_eq_left hx']
    exact he _ hx'.choose_spec.1 _ hx hx'.choose_spec.2
  refine ⟨h, ?_, hh⟩
  let : CompactSpace A := isCompact_iff_compactSpace.mp ha
  have hc : Continuous (imageFactorization f A) := hf.domRestrict.subtype_mk _
  have hm := hc.isClosedMap.isQuotientMap hc imageFactorization_surjective
  rw [continuousOn_iff_continuous_domRestrict, hm.continuous_iff]
  exact hg.domRestrict.congr (fun x => (hh x x.prop).symm)

private theorem fill_slice {X : Type*} [TopologicalSpace X] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {A : Set X}
    (ha : IsCompact A) {v : X → V} (hv : ContinuousOn v A)
    (hd : finrank ℝ V < finrank ℝ U + 2 * k)
    {f : X → U × EuclideanSpace ℂ (Fin k)} (hc : ContinuousOn f A)
    (hn : ∀ x ∈ A, ‖f x‖ = 1) (he : ∀ x ∈ A, ∀ y ∈ A, v x = v y → f x = f y) :
    ∃ H : V → U × EuclideanSpace ℂ (Fin k), Continuous H ∧ (∀ y, ‖H y‖ = 1) ∧
      ∀ x ∈ A, H (v x) = f x := by
  obtain ⟨h, hh, hag⟩ := continuous_descent_compact ha hv hc he
  let B := v '' A
  have hB : IsClosed B := (ha.image_of_continuousOn hv).isClosed
  have hunit (y : B) : h y ∈ sphere (0 : U × EuclideanSpace ℂ (Fin k)) 1 := by
    obtain ⟨x, hx, hxy⟩ := y.prop
    rw [mem_sphere_zero_iff_norm, ← hxy, hag x hx, hn x hx]
  let g : C(B, sphere (0 : U × EuclideanSpace ℂ (Fin k)) 1) :=
    ⟨fun y => ⟨h y, hunit y⟩, hh.domRestrict.subtype_mk _⟩
  have hdim : finrank ℝ V < finrank ℝ (U × EuclideanSpace ℂ (Fin k)) := by
    rw [finrank_prod, finrank_real_of_complex, finrank_euclideanSpace_fin]
    exact hd
  obtain ⟨G, hG⟩ := SphereLowerHomotopy.exists_sphere_extension hdim hB g
  refine ⟨fun y => G y, continuous_subtype_val.comp G.continuous,
    fun y => mem_sphere_zero_iff_norm.mp (G y).prop, ?_⟩
  intro x hx
  have heq : (G (v x)).val = h (v x) :=
    congrArg Subtype.val (DFunLike.congr_fun hG ⟨v x, mem_image_of_mem _ hx⟩)
  exact heq.trans (hag _ hx)

variable [MeasurableSpace U] [BorelSpace U]

/- **Excision of a low-dimensional equivariant cell.** Let `P = Q ∪ S` be a parameter set
covered by two compact invariant pieces, with all boundary parameters in `Q`. An equivariant
map `e` on `Q` preserves the boundary rule, maps it to a ball times a unit sphere and has image
of Hausdorff dimension at most `dim U + 2k + 1`. Suppose `S` admits a unit phase and invariant
coordinates in a real space of dimension less than `dim U + 2k`. If on the overlap these
coordinates determine the image of `e` up to the prescribed phase, then `e '' Q` remains a
parameter set of the same order. -/
theorem IsParam.excise {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hp : IsParam k P) (hQ : IsCompact Q) (hS : IsCompact S)
    (hcov : P = Q ∪ S)
    (hiQ : ∀ q ∈ Q, ∀ z : ℂ, ‖z‖ = 1 → phaseMul z q ∈ Q)
    (hiS : ∀ q ∈ S, ∀ z : ℂ, ‖z‖ = 1 → phaseMul z q ∈ S)
    (hbd : ∀ q ∈ P, ‖q.1‖ = 1 → q ∈ Q)
    {e : U × EuclideanSpace ℂ (Fin K) → U × EuclideanSpace ℂ (Fin J)}
    (hc : ContinuousOn e Q) (he : ∀ q ∈ Q, ∀ z : ℂ, ‖z‖ = 1 → e (phaseMul z q) = phaseMul z (e q))
    (hball : MapsTo e Q (closedBall 0 1 ×ˢ sphere 0 1))
    (heb : ∀ q ∈ Q, ‖q.1‖ = 1 → (e q).1 = q.1)
    (hdim : dimH (e '' Q) ≤ (finrank ℝ U + 2 * k + 1 : ℕ))
    {p : U × EuclideanSpace ℂ (Fin K) → ℂ} (hpc : ContinuousOn p S)
    (hpn : ∀ q ∈ S, ‖p q‖ = 1)
    (hpe : ∀ q ∈ S, ∀ z : ℂ, ‖z‖ = 1 → p (phaseMul z q) = z * p q)
    {v : U × EuclideanSpace ℂ (Fin K) → V} (hvc : ContinuousOn v S)
    (hve : ∀ q ∈ S, ∀ z : ℂ, ‖z‖ = 1 → v (phaseMul z q) = v q)
    (hd : finrank ℝ V < finrank ℝ U + 2 * k)
    (hfib : ∀ x ∈ Q ∩ S, ∀ y ∈ Q ∩ S, v x = v y →
      phaseMul (conj (p x)) (e x) = phaseMul (conj (p y)) (e y)) : IsParam k (e '' Q) := by
  classical
  refine ⟨hQ.image_of_continuousOn hc, image_subset_iff.mpr hball, ?_, ?_, hdim⟩
  · rintro _ ⟨q, hq, rfl⟩ z hz
    exact ⟨_, hiQ _ hq _ hz, he q hq z hz⟩
  intro g hgc hge hgb
  by_contra! hn
  let F := fun q => normalize (g (e q))
  have hfn (q) (hq : q ∈ Q) : ‖F q‖ = 1 := norm_normalize (hn _ (mem_image_of_mem _ hq))
  have hfc : ContinuousOn F Q := by
    have hg := hgc.comp hc (mapsTo_image _ _)
    exact (hg.norm.inv₀ (fun _ hq => norm_ne_zero_iff.mpr (hn _ (mem_image_of_mem _ hq)))).smul hg
  have hge' (x) (hx : x ∈ e '' Q) (z : ℂ) (hz : ‖z‖ = 1) :
      g (phaseMul z x) = phaseMul z (g x) := hge x hx z hz
  have hfe (q) (hq : q ∈ Q) (z : ℂ) (hz : ‖z‖ = 1) : F (phaseMul z q) = phaseMul z (F q) := by
    unfold F
    rw [he q hq z hz, hge' _ (mem_image_of_mem _ hq) z hz, normalize_phase z hz]
  let D := fun q => phaseMul (conj (p q)) (F q)
  have hp' (q) (h : q ∈ Q ∩ S) : ‖conj (p q)‖ = 1 := by rw [RCLike.norm_conj, hpn _ h.2]
  have hdc : ContinuousOn D (Q ∩ S) := ContinuousOn.phaseMul
    (Complex.continuous_conj.comp_continuousOn (hpc.mono inter_subset_right))
    (hfc.mono inter_subset_left)
  have hd' (q) (h : q ∈ Q ∩ S) : D q = normalize (g (phaseMul (conj (p q)) (e q))) := by
    rw [hge' _ (mem_image_of_mem _ h.1) _ (hp' _ h), normalize_phase _ (hp' _ h)]
  obtain ⟨G, hGc, hGn, hG⟩ := fill_slice (hQ.inter_right hS.isClosed)
    (hvc.mono inter_subset_right) hd hdc (fun q h => by
      unfold D; rw [norm_phaseMul (hp' q h), hfn _ h.1])
    (fun x hx y hy hv => by rw [hd' x hx, hd' y hy, hfib x hx y hy hv])
  let T := fun q => phaseMul (p q) (G (v q))
  let H := fun q => if q ∈ Q then F q else T q
  have hF : EqOn H F Q := fun _ h => ite_eq_left h
  have hT : EqOn H T S := by
    intro q hq
    by_cases h : q ∈ Q
    · rw [hF h]
      unfold T
      rw [hG q ⟨h, hq⟩]
      unfold D
      rw [phaseMul_phaseMul, mul_conj_self_of_norm (hpn _ hq), phaseMul_one]
    · exact ite_eq_right h
  have htc : ContinuousOn T S := ContinuousOn.phaseMul hpc (hGc.comp_continuousOn hvc)
  have hH : ContinuousOn H P := hcov.symm ▸ (hfc.congr hF).union_of_isClosed (htc.congr hT)
    hQ.isClosed hS.isClosed
  have heq (q) (hq : q ∈ P) (z : ℂ) (hz : ‖z‖ = 1) : H (phaseMul z q) = phaseMul z (H q) := by
    rw [hcov] at hq
    rcases hq with h | h
    · rw [hF (hiQ _ h _ hz), hF h, hfe q h z hz]
    · rw [hT (hiS _ h _ hz), hT h]
      unfold T
      rw [hpe q h z hz, hve q h z hz, phaseMul_phaseMul]
  obtain ⟨q, hq, hz⟩ := hp.exists_zero H hH heq (by
    intro q hq hv
    have hq' := hbd _ hq hv
    have h₁ := heb q hq' hv
    rw [hF hq']
    unfold F
    rw [hgb _ (mem_image_of_mem _ hq') (by rw [h₁, hv]), h₁]
    exact normalize_eq_self_of_norm_eq_one (by simp [Prod.norm_def, hv]))
  have h1 : ‖H q‖ = 1 := by
    rw [hcov] at hq
    rcases hq with h | h
    · rw [hF h, hfn _ h]
    · rw [hT h]
      unfold T
      rw [norm_phaseMul (hpn _ h), hGn]
  simp [hz] at h1

omit [FiniteDimensional ℝ U] [FiniteDimensional ℂ W] [MeasurableSpace U] [BorelSpace U] in
/- A family on the retained piece descends to a new parameter set when its value is constant
on the fibres of the new coordinates. The spherical parameter boundary must pull back to
the old boundary with its first coordinate unchanged. -/
theorem IsFamily.descend {H : ℝ} {g : U × EuclideanSpace ℂ (Fin K) → U × W}
    (hg : IsFamily H Q g) (hQ : IsCompact Q)
    (hiQ : ∀ q ∈ Q, ∀ z : ℂ, ‖z‖ = 1 → phaseMul z q ∈ Q)
    {e : U × EuclideanSpace ℂ (Fin K) → U × EuclideanSpace ℂ (Fin J)}
    (hc : ContinuousOn e Q) (he : ∀ q ∈ Q, ∀ z : ℂ, ‖z‖ = 1 → e (phaseMul z q) = phaseMul z (e q))
    (hb : ∀ q ∈ Q, ‖(e q).1‖ = 1 → (e q).1 = q.1)
    (hfib : ∀ x ∈ Q, ∀ y ∈ Q, e x = e y → g x = g y) :
    ∃ h, IsFamily H (e '' Q) h ∧ ∀ q ∈ Q, h (e q) = g q := by
  obtain ⟨h, hh, hhg⟩ := continuous_descent_compact hQ hc hg.continuousOn hfib
  refine ⟨h, ⟨hh, ?_, ?_⟩, hhg⟩
  · rintro _ ⟨q, hq, rfl⟩ z hz
    change h (phaseMul z (e q)) = phaseMul z (h (e q))
    rw [← he _ hq _ hz, hhg _ (hiQ _ hq _ hz), hhg _ hq]
    exact hg.equivariant _ hq _ hz
  · rintro _ ⟨q, hq, rfl⟩ hv
    rw [hhg _ hq, hb _ hq hv, hg.boundary _ hq (by rwa [← hb _ hq hv])]

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
