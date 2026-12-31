/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import MathlibExt.Geometry.Manifold.HadamardGlobalInverse
import MathlibExt.Geometry.Manifold.LocalDiffeomorphOfBijectiveMFDeriv
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

@[expose] public section

/-!
# Smooth inverses of smooth families of maps

Let `P` and `E` be finite-dimensional real normed spaces and let `H : P × E → E` be smooth. Suppose
that, for every parameter `t`, the map `H (t, ·)` is the identity outside a compact subset of `E`
that does not depend on `t`, and that its derivative is invertible at every point. Then every map
`H (t, ·)` is bijective, and the inverse maps form a smooth map `P × E → E`.
-/

noncomputable section

open scoped ContDiff Manifold
open MathlibExt.Geometry.Manifold.HadamardGlobalInverseWanted Set

namespace Diffeomorph.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An injective continuous linear endomorphism of a finite-dimensional space is invertible. -/
lemma isInvertible_of_injective {A : E →L[ℝ] E} (hA : Function.Injective A) : A.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo A.toLinearMap hA).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ ↦ rfl⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
/-- The map `q ↦ (q.1, H q)` has injective derivatives if the maps `H (t, ·)` do. -/
private lemma injective_fderiv_graph {H : P × E → E} (hH : ContDiff ℝ ∞ H) {q : P × E}
    (hD : Function.Injective (fderiv ℝ (fun y ↦ H (q.1, y)) q.2)) :
    Function.Injective (fderiv ℝ (fun q : P × E ↦ (q.1, H q)) q) := by
  obtain ⟨t, x⟩ := q
  have hdH : HasFDerivAt H (fderiv ℝ H (t, x)) (t, x) :=
    (hH.differentiable (by simp) (t, x)).hasFDerivAt
  have hslice : fderiv ℝ (fun y ↦ H (t, y)) x =
      (fderiv ℝ H (t, x)).comp (ContinuousLinearMap.inr ℝ P E) :=
    (hdH.comp x (hasFDerivAt_prodMk_right t x)).fderiv
  rw [(hasFDerivAt_fst.prodMk hdH).fderiv]
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨τ, ξ⟩ h
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.mk_eq_zero] at h
  obtain ⟨rfl, h⟩ := h
  rw [hD (a₁ := ξ) (a₂ := 0) (by rw [map_zero]; simpa [hslice] using h), Prod.mk_zero_zero]

/-- A jointly smooth family of self-maps of a finite-dimensional space that have invertible
derivatives and all are the identity off one compact set has a jointly smooth family of inverses. -/
theorem exists_contDiff_inverse_family {H : P × E → E} (hH : ContDiff ℝ ∞ H) {K : Set E}
    (hK : IsCompact K) (hHK : ∀ t, ∀ x ∉ K, H (t, x) = x)
    (hD : ∀ t x, (fderiv ℝ (fun y ↦ H (t, y)) x).IsInvertible) :
    ∃ H' : P × E → E, ContDiff ℝ ∞ H' ∧ (∀ t x, H (t, H' (t, x)) = x) ∧
      ∀ t x, H' (t, H (t, x)) = x := by
  let Φ : P × E → P × E := fun q ↦ (q.1, H q)
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_fst.prodMk hH
  have hproper : IsProperMap Φ := isProperMap_iff_isCompact_preimage.mpr ⟨hΦ.continuous, fun C hC ↦
    ((hC.image continuous_fst).prod (hK.union (hC.image continuous_snd))).of_isClosed_subset
      (hC.isClosed.preimage hΦ.continuous) fun q hq ↦ ⟨⟨_, hq, rfl⟩,
        or_iff_not_imp_left.mpr fun hqK ↦ ⟨_, hq, hHK q.1 q.2 hqK⟩⟩⟩
  -- apply Hadamard's global inverse theorem in Euclidean coordinates
  let u := toEuclidean (E := P × E)
  have hu : ContDiff ℝ ∞ fun z ↦ u (Φ (u.symm z)) := u.contDiff.comp (hΦ.comp u.symm.contDiff)
  obtain ⟨Ψ, hΨ⟩ := hadamard_caccioppoli_global_inverse (fun z ↦ u (Φ (u.symm z)))
    (u.toHomeomorph.isProperMap.comp (hproper.comp u.symm.toHomeomorph.isProperMap))
    (.of_injective_mfderiv rfl (by simp) hu.contMDiff fun z ↦ by
      have h : HasFDerivAt (fun z ↦ u (Φ (u.symm z))) _ z :=
        u.hasFDerivAt.comp z ((hΦ.differentiable (by simp) (u.symm z)).hasFDerivAt.comp z
          u.symm.hasFDerivAt)
      rw [mfderiv_eq_fderiv, h.fderiv]
      exact u.injective.comp
        ((injective_fderiv_graph hH (hD _ _).injective).comp u.symm.injective))
  have hΨu : ∀ q, Ψ (u q) = u (Φ q) := fun q ↦ by simp only [hΨ, u.symm_apply_apply]
  have h1 : ∀ q, Φ (u.symm (Ψ.symm (u q))) = q := fun q ↦ u.injective (by
    rw [← hΨu, u.apply_symm_apply, Ψ.apply_symm_apply])
  have h2 : ∀ q, u.symm (Ψ.symm (u (Φ q))) = q := fun q ↦ by
    rw [← hΨu, Ψ.symm_apply_apply, u.symm_apply_apply]
  refine ⟨fun q ↦ (u.symm (Ψ.symm (u q))).2,
    contDiff_snd.comp (u.symm.contDiff.comp (Ψ.symm.contDiff.comp u.contDiff)), fun t x ↦ ?_,
    fun t x ↦ congrArg Prod.snd (h2 (t, x))⟩
  have h : ((u.symm (Ψ.symm (u (t, x)))).1, H (u.symm (Ψ.symm (u (t, x))))) = (t, x) := h1 (t, x)
  rw [Prod.mk.injEq] at h
  rw [show (t, (u.symm (Ψ.symm (u (t, x)))).2) = u.symm (Ψ.symm (u (t, x))) from
    Prod.ext h.1.symm rfl, h.2]

end Diffeomorph.Internal
