/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CountableProductBandQuotient
public import MathlibExt.Algebra.Homology.CountableProductPrefixCoherence

/-!
# The original zero-based band and its product prefix

The zero-based band has the same finite coordinates as the prefix,
indexed by the subtype of `Fin N` whose entries are at least zero.
The original epimorphic band projection proves compatibility with
the original differentials. Native product coordinates retain the
upper-cutoff maps as well.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.Limits.Pi

variable {C : Type u} [Category.{v} C] (X : ℕ → C) (N : ℕ)
    [HasProduct (fun k : finiteBandIndex 0 N => X k.1.val)]
    [HasProduct (fun k : Fin N => X k.val)]

/-- Reindex the actual zero-based finite product by its original `Fin N` coordinate. -/
def finiteBandZeroPrefixIso :
    (∏ᶜ fun k : finiteBandIndex 0 N => X k.1.val) ≅ ∏ᶜ (fun k : Fin N => X k.val) := by
  let forward : ∀ k : Fin N, (∏ᶜ fun j : finiteBandIndex 0 N => X j.1.val) ⟶ X k.val :=
    fun k => Pi.π (fun j : finiteBandIndex 0 N => X j.1.val)
      (⟨k, Nat.zero_le k.val⟩ : finiteBandIndex 0 N)
  let backward : ∀ k : finiteBandIndex 0 N, (∏ᶜ fun j : Fin N => X j.val) ⟶ X k.1.val :=
    fun k => Pi.π (fun j : Fin N => X j.val) k.1
  refine
    { hom := Pi.lift (f := fun j : Fin N => X j.val) forward
      inv := Pi.lift (f := fun j : finiteBandIndex 0 N => X j.1.val) backward
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply Pi.hom_ext
    intro k
    simp only [Category.assoc, Pi.lift_comp_π, Category.id_comp, forward, backward]
  · apply Pi.hom_ext
    intro k
    simp only [Category.assoc, Pi.lift_comp_π, Category.id_comp, forward, backward]

/-- The native product comparison retains each original coordinate. -/
@[reassoc (attr := simp)]
theorem finiteBandZeroPrefixIso_hom_π (k : Fin N) :
    (finiteBandZeroPrefixIso X N).hom ≫ Pi.π (fun k : Fin N => X k.val) k =
      Pi.π (fun k : finiteBandIndex 0 N => X k.1.val) ⟨k, Nat.zero_le k.val⟩ := by
  let forward : ∀ j : Fin N, (∏ᶜ fun l : finiteBandIndex 0 N => X l.1.val) ⟶ X j.val :=
    fun j => Pi.π (fun l : finiteBandIndex 0 N => X l.1.val)
      (⟨j, Nat.zero_le j.val⟩ : finiteBandIndex 0 N)
  change Pi.lift (f := fun j : Fin N => X j.val) forward ≫
    Pi.π (fun j : Fin N => X j.val) k = forward k
  exact Pi.lift_comp_π (f := fun j : Fin N => X j.val) forward k

end CategoryTheory.Limits.Pi

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
    {I : Type w} {c : ComplexShape I}
    (K : HomologicalComplex C c) (X : I → ℕ → C)
    [∀ i, HasProduct (X i)] (χ : ∀ i, K.X i ≅ ∏ᶜ X i)
    (b : ∀ i j n, X i n ⟶ X j n)
    (a : ∀ i j n, (k : Fin n) → X i k.val ⟶ X j n)
    (hrow : ∀ i j n, K.d i j ≫ (χ j).hom ≫ Pi.π (X j) n =
      (χ i).hom ≫ (Pi.π (X i) n ≫ b i j n +
        ∑ k : Fin n, Pi.π (X i) k.val ≫ a i j n k))

/-- Original zero-based band projection agrees with the original prefix projection. -/
theorem zeroBandProjectionComponent_prefix (N : ℕ) (i : I) :
    countableProductBandProjectionComponent K X χ 0 N i ≫
        (Pi.finiteBandZeroPrefixIso (X i) N).hom = productPrefixProjection K X χ N i := by
  apply Pi.hom_ext
  intro k
  simp only [Category.assoc, Pi.finiteBandZeroPrefixIso_hom_π,
    countableProductBandProjectionComponent_π, productPrefixProjection,
    Pi.finitePrefixProjection, Pi.map'_comp_π, Category.comp_id]

/-- The original tail-zero projection gives the same original prefix chain-map component. -/
theorem countableProductZeroBandPrefix_projectionComponent (N : ℕ) (i : I) :
    (countableProductBandProjection K X χ b a hrow 0 N).f i ≫
        (Pi.finiteBandZeroPrefixIso (X i) N).hom =
      (kernel.ι (countableProductPrefixProjection K X χ b a hrow 0) ≫
        countableProductPrefixProjection K X χ b a hrow N).f i := by
  let zeroProjection := countableProductPrefixProjection K X χ b a hrow 0
  let inclusion : kernel zeroProjection ⟶ K := kernel.ι zeroProjection
  let bandProjection := countableProductBandProjection K X χ b a hrow 0 N
  let prefixProjection := countableProductPrefixProjection K X χ b a hrow N
  let bandComponent := countableProductBandProjectionComponent K X χ 0 N i
  let chart := (Pi.finiteBandZeroPrefixIso (X i) N).hom
  have bandReadout : bandProjection.f i = inclusion.f i ≫ bandComponent :=
    countableProductBandProjection_f K X χ b a hrow 0 N i
  have prefixReadout : prefixProjection.f i = productPrefixProjection K X χ N i :=
    countableProductPrefixProjection_f K X χ b a hrow N i
  have componentReadout : bandComponent ≫ chart = prefixProjection.f i :=
    (zeroBandProjectionComponent_prefix K X χ N i).trans prefixReadout.symm
  have compositeReadout : (inclusion ≫ prefixProjection).f i =
      inclusion.f i ≫ prefixProjection.f i :=
    HomologicalComplex.comp_f inclusion prefixProjection i
  change bandProjection.f i ≫ chart = (inclusion ≫ prefixProjection).f i
  exact (congrArg (fun f => f ≫ chart) bandReadout).trans
    ((Category.assoc (inclusion.f i) bandComponent chart).trans
      ((congrArg (fun f => inclusion.f i ≫ f) componentReadout).trans compositeReadout.symm))

/-- The actual epimorphic band projection earns the differential comparison. -/
theorem countableProductZeroBandPrefixComponent_comm (N : ℕ) (i j : I) :
    (Pi.finiteBandZeroPrefixIso (X i) N).hom ≫
        (countableProductPrefix K X χ b a hrow N).d i j =
      (countableProductBand K X χ b a hrow 0 N).d i j ≫
        (Pi.finiteBandZeroPrefixIso (X j) N).hom := by
  let zeroTail := kernel (countableProductPrefixProjection K X χ b a hrow 0)
  let bandComplex := countableProductBand K X χ b a hrow 0 N
  let prefixComplex := countableProductPrefix K X χ b a hrow N
  let chart (k : I) : bandComplex.X k ⟶ prefixComplex.X k :=
    (Pi.finiteBandZeroPrefixIso (X k) N).hom
  let bandProjection : zeroTail ⟶ bandComplex :=
    countableProductBandProjection K X χ b a hrow 0 N
  let prefixProjection : zeroTail ⟶ prefixComplex :=
    kernel.ι (countableProductPrefixProjection K X χ b a hrow 0) ≫
      countableProductPrefixProjection K X χ b a hrow N
  have projectionReadout (k : I) : bandProjection.f k ≫ chart k = prefixProjection.f k :=
    countableProductZeroBandPrefix_projectionComponent K X χ b a hrow N k
  have : Epi (bandProjection.f i) := countableProductBandProjection_f_epi K X χ b a hrow 0 N i
  apply (cancel_epi (bandProjection.f i)).mp
  change bandProjection.f i ≫ chart i ≫ prefixComplex.d i j =
    bandProjection.f i ≫ bandComplex.d i j ≫ chart j
  have sourceReadout : (bandProjection.f i ≫ chart i) ≫ prefixComplex.d i j =
      prefixProjection.f i ≫ prefixComplex.d i j :=
    congrArg (fun f : zeroTail.X i ⟶ prefixComplex.X i => f ≫ prefixComplex.d i j)
      (projectionReadout i)
  have prefixNaturality : prefixProjection.f i ≫ prefixComplex.d i j =
      zeroTail.d i j ≫ prefixProjection.f j := prefixProjection.comm i j
  have targetReadout : zeroTail.d i j ≫ prefixProjection.f j =
      zeroTail.d i j ≫ bandProjection.f j ≫ chart j :=
    congrArg (fun f : zeroTail.X j ⟶ prefixComplex.X j => zeroTail.d i j ≫ f)
      (projectionReadout j).symm
  have bandNaturality : zeroTail.d i j ≫ bandProjection.f j ≫ chart j =
      bandProjection.f i ≫ bandComplex.d i j ≫ chart j :=
    (bandProjection.comm_assoc i j (chart j)).symm
  exact (Category.assoc (bandProjection.f i) (chart i) (prefixComplex.d i j)).symm.trans
    (sourceReadout.trans (prefixNaturality.trans (targetReadout.trans bandNaturality)))

/-- The same original zero-based band is canonically its computed prefix complex. -/
def countableProductZeroBandPrefixIso (N : ℕ) :
    countableProductBand K X χ b a hrow 0 N ≅ countableProductPrefix K X χ b a hrow N :=
  HomologicalComplex.Hom.isoOfComponents (fun i => Pi.finiteBandZeroPrefixIso (X i) N)
    (fun i j _ => countableProductZeroBandPrefixComponent_comm K X χ b a hrow N i j)

/-- The complex comparison retains the original tail-zero projection. -/
@[reassoc]
theorem countableProductZeroBandPrefixIso_projection (N : ℕ) :
    countableProductBandProjection K X χ b a hrow 0 N ≫
        (countableProductZeroBandPrefixIso K X χ b a hrow N).hom =
      kernel.ι (countableProductPrefixProjection K X χ b a hrow 0) ≫
        countableProductPrefixProjection K X χ b a hrow N := by
  apply HomologicalComplex.hom_ext
  intro i
  exact countableProductZeroBandPrefix_projectionComponent K X χ b a hrow N i

/-- Native original product coordinates earn the actual upper-cutoff comparison square. -/
@[reassoc]
theorem countableProductZeroBandPrefixIso_restriction (M N : ℕ) (hMN : M ≤ N) :
    countableProductBandRestriction K X χ b a hrow 0 M N hMN ≫
        (countableProductZeroBandPrefixIso K X χ b a hrow M).hom =
      (countableProductZeroBandPrefixIso K X χ b a hrow N).hom ≫
        countableProductPrefixRestriction K X χ b a hrow M N hMN := by
  apply HomologicalComplex.hom_ext
  intro i
  have chartReadout (R : ℕ) :
      (countableProductZeroBandPrefixIso K X χ b a hrow R).hom.f i =
        (Pi.finiteBandZeroPrefixIso (X i) R).hom := rfl
  have bandReadout :
      (countableProductBandRestriction K X χ b a hrow 0 M N hMN).f i =
        productBandRestrictionComponent X 0 M N hMN i := rfl
  have prefixReadout :
      (countableProductPrefixRestriction K X χ b a hrow M N hMN).f i =
        productPrefixRestrictionComponent X M N hMN i := rfl
  simp only [HomologicalComplex.comp_f, chartReadout, bandReadout, prefixReadout]
  apply Pi.hom_ext
  intro k
  let smallIndex : Pi.finiteBandIndex 0 M := ⟨k, Nat.zero_le k.val⟩
  let largeCoordinate : Fin N := ⟨k.val, lt_of_lt_of_le k.isLt hMN⟩
  let largeIndex : Pi.finiteBandIndex 0 N := ⟨largeCoordinate, Nat.zero_le largeCoordinate.val⟩
  let smallPrefixProjection : (∏ᶜ fun j : Fin M => X i j.val) ⟶ X i k.val :=
    Pi.π (fun j : Fin M => X i j.val) k
  let largePrefixProjection : (∏ᶜ fun j : Fin N => X i j.val) ⟶ X i k.val :=
    Pi.π (fun j : Fin N => X i j.val) largeCoordinate
  let smallBandProjection : (∏ᶜ fun j : Pi.finiteBandIndex 0 M => X i j.1.val) ⟶ X i k.val :=
    Pi.π (fun j : Pi.finiteBandIndex 0 M => X i j.1.val) smallIndex
  let largeBandProjection : (∏ᶜ fun j : Pi.finiteBandIndex 0 N => X i j.1.val) ⟶ X i k.val :=
    Pi.π (fun j : Pi.finiteBandIndex 0 N => X i j.1.val) largeIndex
  let restrictBand := productBandRestrictionComponent X 0 M N hMN i
  let restrictPrefix := productPrefixRestrictionComponent X M N hMN i
  let smallChart := (Pi.finiteBandZeroPrefixIso (X i) M).hom
  let largeChart := (Pi.finiteBandZeroPrefixIso (X i) N).hom
  have smallChartProjection : smallChart ≫ smallPrefixProjection = smallBandProjection :=
    Pi.finiteBandZeroPrefixIso_hom_π (X i) M k
  have largeChartProjection : largeChart ≫ largePrefixProjection = largeBandProjection :=
    Pi.finiteBandZeroPrefixIso_hom_π (X i) N largeCoordinate
  have bandRestrictionProjection : restrictBand ≫ smallBandProjection = largeBandProjection :=
    Pi.finiteBandRestriction_π 0 M (X i) N hMN smallIndex
  have prefixRestrictionProjection : restrictPrefix ≫ smallPrefixProjection = largePrefixProjection :=
    productPrefixRestrictionComponent_π X M N hMN i k
  change (restrictBand ≫ smallChart) ≫ smallPrefixProjection =
    (largeChart ≫ restrictPrefix) ≫ smallPrefixProjection
  have leftProjection : (restrictBand ≫ smallChart) ≫ smallPrefixProjection = largeBandProjection :=
    (Category.assoc restrictBand smallChart smallPrefixProjection).trans
      ((congrArg (fun f => restrictBand ≫ f) smallChartProjection).trans bandRestrictionProjection)
  have rightProjection : (largeChart ≫ restrictPrefix) ≫ smallPrefixProjection = largeBandProjection :=
    (Category.assoc largeChart restrictPrefix smallPrefixProjection).trans
      ((congrArg (fun f => largeChart ≫ f) prefixRestrictionProjection).trans largeChartProjection)
  exact leftProjection.trans rightProjection.symm

end HomologicalComplex
