/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import MathlibExt.AlgebraicGeometry.AffineConeAtlas
import MathlibExt.AlgebraicGeometry.AffinePOTVirtualClassConeTranslationStability

/-!
# Splitting independence of the affine cone ideal

Let a Noetherian `ℂ`-algebra be presented as a quotient of a polynomial ring in finitely many
variables over `ℂ`. For a cone presentation that is an obstruction theory, any two linear right
inverses of its degree-zero map give the same kernel ideal in the obstruction bundle coordinates.

## References

* [K. Behrend and B. Fantechi, *The Intrinsic Normal Cone*
  (§2, pp. 16–17; §4, p. 34; §5, p. 38)][behrendFantechi1996cone]
-/

public section

namespace WantedExt.AlgebraicGeometry.AffinePOTVirtualClassWanted

open MathlibExt.AlgebraicGeometry.AffineConeAtlas

variable {B : Type} [CommRing B] [Algebra ℂ B]
  (P : Algebra.Extension.{0} ℂ B) (F : ConePresentation P)

private theorem ker_le_changeSplitting [IsNoetherianRing B]
    (polynomial : ∃ n : ℕ, Nonempty (P.Ring ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ))
    (pot : IsObstructionTheory F)
    (s : P.CotangentSpace →ₗ[B] (Fin F.zeroRank → B)) (hs : F.zeroMap ∘ₗ s = LinearMap.id) :
    RingHom.ker (atlasHom F).toRingHom ≤
      RingHom.ker (atlasHom (changeSplitting F s hs)).toRingHom := by
  let G := changeSplitting F s hs
  let e : LinearMap.ker F.zeroMap →ₗ[B] atlasAlgebra F :=
    Algebra.TensorProduct.includeRight.toLinearMap ∘ₗ SymmetricAlgebra.ι B _
  let proj : (Fin F.zeroRank → B) →ₗ[B] LinearMap.ker F.zeroMap := excessProjection G
  let t := e ∘ₗ (proj - excessProjection F)
  -- Translating the universal point realizes the new atlas map through the old one.
  obtain ⟨m, hm⟩ := polynomial
  obtain ⟨a, ha⟩ := cone_translation_stability P F ⟨Fin m, hm⟩ (atlasAlgebra F) ⟨.id B _⟩ t
  let g : SymmetricAlgebra B (Fin F.negativeRank → B) →ₐ[B] atlasAlgebra F := atlasHom G
  have hcomp : a.map.comp (atlasHom F) = g := by
    apply SymmetricAlgebra.algHom_ext (R := B) (M := Fin F.negativeRank → B) (A := atlasAlgebra F)
    refine ha.trans (LinearMap.ext fun x => ?_)
    let n : (Fin F.negativeRank → B) →ₗ[B] atlasAlgebra F :=
      Algebra.TensorProduct.includeLeft.toLinearMap ∘ₗ normalCotangent P ∘ₗ F.negativeMap
    change SymmetricAlgebra.lift (n + e ∘ₗ excessProjection F ∘ₗ F.differential)
        (SymmetricAlgebra.ι B _ x) + t (F.differential x) =
      SymmetricAlgebra.lift (n + e ∘ₗ proj ∘ₗ F.differential) (SymmetricAlgebra.ι B _ x)
    rw [SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply]
    change n x + e (excessProjection F _) + e (proj _ - excessProjection F _) = n x + e (proj _)
    rw [map_sub]
    abel
  intro x hx
  calc
    g x = a.map (atlasHom F x) := (DFunLike.congr_fun hcomp x).symm
    _ = 0 := by rw [show atlasHom F x = 0 from hx, map_zero]

/-- Changing the actual splitting preserves the literal closed cone ideal. -/
public theorem splitting_ideal_independence [IsNoetherianRing B]
    (_polynomial : ∃ n : ℕ, Nonempty (P.Ring ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ))
    (_pot : IsObstructionTheory F)
    (s : P.CotangentSpace →ₗ[B] (Fin F.zeroRank → B))
    (hs : F.zeroMap ∘ₗ s = LinearMap.id) :
    RingHom.ker (atlasHom F).toRingHom = RingHom.ker (atlasHom (changeSplitting F s hs)).toRingHom
    := le_antisymm
      (ker_le_changeSplitting P F _polynomial _pot s hs)
      (ker_le_changeSplitting P (changeSplitting F s hs) _polynomial _pot F.splitting F.split)

end WantedExt.AlgebraicGeometry.AffinePOTVirtualClassWanted
