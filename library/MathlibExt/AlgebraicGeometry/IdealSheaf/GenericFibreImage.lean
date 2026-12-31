/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Noetherian
import MathlibExt.AlgebraicGeometry.IdealSheaf.GenericFibreClosure

/-!
# Recovering a closed subscheme of the generic fibre from its schematic closure

The result `Scheme.IdealSheafData.comap_ker_subschemeι_comp_pullbackFst_of_isFractionRing`
identifies two ideal sheaves over the fraction field of an affine integral base. Here the
base may be any integral scheme, and the input is an arbitrary closed immersion into the
fibre over its generic point. We give the pullback square, so morphisms to the generic
fibre of the closure can be constructed using its universal property.

Use the ideal sheaf formula for a flat monomorphism from `IdealSheaf.GenericFibreClosure`.
The map from the spectrum of the residue field at the generic point is flat because the
local ring there is a field. Its base change is also a quasi-compact flat monomorphism.
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

universe u

variable {C X Y S : Scheme.{u}}

private lemma pullback_image_of_flat_mono (g : X ⟶ Y) [Flat g] [Mono g] [QuasiCompact g]
    (i : C ⟶ X) [IsClosedImmersion i] :
    IsPullback i (i ≫ g).toImage g (i ≫ g).imageι := by
  let p := i ≫ g
  have h : (i.imageι ≫ g).ker = p.ker := by
    rw [← Scheme.Hom.ker_comp_of_isIso i.toImage (i.imageι ≫ g), ← Category.assoc,
      Scheme.Hom.toImage_imageι]
  have hk : i.ker = (pullback.fst g p.imageι).ker := by
    change i.ker = p.ker.comap g
    rw [← h]
    exact (i.ker.comap_ker_subschemeι_comp_of_flat_of_mono g).symm
  have sq : CommSq i p.toImage g p.imageι := ⟨p.toImage_imageι.symm⟩
  let m := pullback.lift i p.toImage sq.w
  have hm : m ≫ pullback.fst g p.imageι = i := pullback.lift_fst _ _ _
  have : IsIso m := IsClosedImmersion.isIso_of_ker_eq i (pullback.fst g p.imageι) m hm hk
  exact IsPullback.of_iso_pullback sq (asIso m) hm (pullback.lift_snd _ _ _)

/-- **The generic fibre of the schematic closure over an integral scheme.** Let `q : X ⟶ S`
be a morphism of schemes with `S` integral and generic point `η`. For a closed immersion
`i : C ⟶ X_η`, let `p` be its composite with the projection to `X`. The square with top map
`C ⟶ p.image`, left map `C ⟶ Spec κ(η)`, right map `p.image ⟶ S` and bottom map
`Spec κ(η) ⟶ S` is cartesian. Thus `C` is the generic fibre of its scheme-theoretic closure
in `X`, without any reducedness assumption on `C`.

This gives the generic-fibre identification of
`comap_ker_subschemeι_comp_pullbackFst_of_isFractionRing` over a possibly nonaffine base,
as a pullback rather than an equality of ideal sheaves.

Related work: [The Stacks Project authors, *The Stacks Project* (Tag 081I)][stacks-project]
(not read; unverified). -/
theorem Scheme.Hom.isPullback_genericFiber_image [IsIntegral S] (q : X ⟶ S)
    (i : C ⟶ q.fiber (genericPoint S)) [IsClosedImmersion i] :
    let p := i ≫ q.fiberι (genericPoint S)
    IsPullback p.toImage (i ≫ q.fiberToSpecResidueField (genericPoint S))
      (p.imageι ≫ q) (S.fromSpecResidueField (genericPoint S)) := by
  let η := genericPoint S
  let j := S.fromSpecResidueField η
  have : Flat j := by
    refine Flat.of_stalkMap j fun x ↦ RingHom.Flat.of_isField ?_ _
    rw [show j x = η from Scheme.fromSpecResidueField_apply η x]
    exact Field.toIsField S.functionField
  have : Flat (q.fiberι η) := inferInstanceAs (Flat (pullback.fst q j))
  have : QuasiCompact (q.fiberι η) := inferInstanceAs (QuasiCompact (pullback.fst q j))
  have sq := pullback_image_of_flat_mono (q.fiberι η) i
  exact sq.flip.paste_vert (IsPullback.of_hasPullback q j)

end AlgebraicGeometry
