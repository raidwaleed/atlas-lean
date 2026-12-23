/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.AffinePOTVirtualClassSplittingIndependence
import MathlibExt.AlgebraicGeometry.POTVirtualPullback

/-!
For an obstruction theory `F` over a Noetherian `ℂ`-algebra presented by a polynomial ring in
finitely many variables over `ℂ`, these tests compare the cone coordinate rings for two splittings
and show that a kernel-valued perturbation with `u v ≠ 0` preserves `p` as a cone equation when
`atlasHom F p = 0`.
-/

open MathlibExt.AlgebraicGeometry.AffineConeAtlas
open MathlibExt.AlgebraicGeometry.POTVirtualPullback
open WantedExt.AlgebraicGeometry.AffinePOTVirtualClassWanted

variable {B : Type} [CommRing B] [Algebra ℂ B] [IsNoetherianRing B]
  {P : Algebra.Extension.{0} ℂ B} (F : ConePresentation P)
  (hP : ∃ n : ℕ, Nonempty (P.Ring ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)) (hF : IsObstructionTheory F)

example (s t : P.CotangentSpace →ₗ[B] (Fin F.zeroRank → B))
    (hs : F.zeroMap ∘ₗ s = LinearMap.id) (ht : F.zeroMap ∘ₗ t = LinearMap.id) :
    let I : Ideal (bundleRing F) := coneIdeal (changeSplitting F s hs)
    let J : Ideal (bundleRing F) := coneIdeal (changeSplitting F t ht)
    ∃ e : (bundleRing F ⧸ I) ≃ₐ[B] (bundleRing F ⧸ J),
      ∀ p, e (Ideal.Quotient.mk I p) = Ideal.Quotient.mk J p := by
  intro I J
  have h : I = J := (splitting_ideal_independence P F hP hF s hs).symm.trans
    (splitting_ideal_independence P F hP hF t ht)
  exact ⟨Ideal.quotientEquivAlgOfEq B h, Ideal.quotientEquivAlgOfEq_mk B h⟩

example (u : P.CotangentSpace →ₗ[B] LinearMap.ker F.zeroMap) (v : P.CotangentSpace)
    (hu : u v ≠ 0) (p : SymmetricAlgebra B (Fin F.negativeRank → B)) (hp : atlasHom F p = 0) :
    ∃ (s : P.CotangentSpace →ₗ[B] (Fin F.zeroRank → B)) (hs : F.zeroMap ∘ₗ s = LinearMap.id),
      s v ≠ F.splitting v ∧ atlasHom (changeSplitting F s hs) p = 0 := by
  let s := F.splitting + (LinearMap.ker F.zeroMap).subtype ∘ₗ u
  have hs : F.zeroMap ∘ₗ s = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    change F.zeroMap (F.splitting x + (u x).val) = x
    rw [map_add, (u x).property, add_zero]
    exact LinearMap.congr_fun F.split x
  refine ⟨s, hs, ?_, ?_⟩
  · intro he
    exact hu (Subtype.ext (add_left_cancel (he.trans (add_zero _).symm)))
  · change p ∈ RingHom.ker (atlasHom (changeSplitting F s hs)).toRingHom
    rw [← splitting_ideal_independence P F hP hF s hs]
    exact hp
