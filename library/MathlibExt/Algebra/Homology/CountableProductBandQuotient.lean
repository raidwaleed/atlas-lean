/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CountableProductBand
public import MathlibExt.Algebra.Homology.CountableProductPrefixCoherence
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Quotients of original product tails and their finite-band readers

For M ≤ N, the tail at N is the kernel of projection from the original
tail at M to the computed finite-band complex. Its cokernel is therefore
canonically that finite-band complex, with the original coordinate readouts.

Changing the upper cutoff preserves these quotient charts and the native
homology connecting morphisms. All cutoffs are finite parameters; no uniform
upper support bound or diagonal isomorphism is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

universe uC vC uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} {c : ComplexShape I}
  (K : HomologicalComplex C c) (X : I → ℕ → C)
  [∀ i, HasProduct (X i)] (χ : ∀ i, K.X i ≅ ∏ᶜ X i)
  (b : ∀ i j n, X i n ⟶ X j n)
  (a : ∀ i j n, (k : Fin n) → X i k.val ⟶ X j n)
  (hrow : ∀ i j n, K.d i j ≫ (χ j).hom ≫ Pi.π (X j) n =
    (χ i).hom ≫ (Pi.π (X i) n ≫ b i j n +
      ∑ k : Fin n, Pi.π (X i) k.val ≫ a i j n k))
  (M N : ℕ) (hMN : M ≤ N)

local notation "pM" => countableProductPrefixProjection K X χ b a hrow M
local notation "pN" => countableProductPrefixProjection K X χ b a hrow N
local notation "ιM" => kernel.ι pM
local notation "ιN" => kernel.ι pN
local notation "t" => countableProductTailMap K X χ b a hrow M N hMN
local notation "πB" => countableProductBandProjection K X χ b a hrow M N
local notation "B" => countableProductBand K X χ b a hrow M N

/-- The original tail at cutoff N has zero projection to the finite band. -/
@[reassoc (attr := simp)]
theorem countableProductTailMap_bandProjection : t ≫ πB = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  let bandProjection := countableProductBandProjectionComponent K X χ M N i
  let restriction := Pi.finitePrefixBandRestriction M N (X i)
  have hι : (t).f i ≫ (ιM).f i = (ιN).f i :=
    congrArg (fun g : kernel pN ⟶ K => g.f i)
      (countableProductTailMap_ι K X χ b a hrow M N hMN)
  have hN : (ιN).f i ≫ (pN).f i = 0 :=
    congrArg (fun g : kernel pN ⟶ countableProductPrefix K X χ b a hrow N => g.f i)
      (kernel.condition pN)
  have hBand : (pN).f i ≫ restriction = bandProjection :=
    countableProductPrefixProjection_band K X χ b a hrow M N i
  change (t).f i ≫ (ιM).f i ≫ bandProjection = 0
  calc
    _ = ((t).f i ≫ (ιM).f i) ≫ bandProjection :=
      (Category.assoc ((t).f i) ((ιM).f i) bandProjection).symm
    _ = (ιN).f i ≫ bandProjection :=
      congrArg (fun g : (kernel pN).X i ⟶ K.X i => g ≫ bandProjection) hι
    _ = (ιN).f i ≫ ((pN).f i ≫ restriction) :=
      congrArg (fun g : K.X i ⟶ ∏ᶜ (fun n : Pi.finiteBandIndex M N => X i n.1.val) =>
        (ιN).f i ≫ g) hBand.symm
    _ = ((ιN).f i ≫ (pN).f i) ≫ restriction :=
      (Category.assoc ((ιN).f i) ((pN).f i) restriction).symm
    _ = 0 :=
      (congrArg (fun g : (kernel pN).X i ⟶ ∏ᶜ (fun n : Fin N => X i n.val) =>
        g ≫ restriction) hN).trans zero_comp

/-- The original inclusion and computed band projection form a short complex. -/
def countableProductBandSequence : ShortComplex (HomologicalComplex C c) :=
  ShortComplex.mk t πB (countableProductTailMap_bandProjection K X χ b a hrow M N hMN)

/-- The original tail at cutoff N is the kernel of projection to the finite band. -/
def countableProductBandSequence_isKernel :
    IsLimit (KernelFork.ofι t
      (countableProductTailMap_bandProjection K X χ b a hrow M N hMN)) := by
  refine KernelFork.IsLimit.ofι' t
    (countableProductTailMap_bandProjection K X χ b a hrow M N hMN) ?_
  intro L f hf
  let g : L ⟶ K := f ≫ ιM
  have hM : g ≫ pM = 0 := by
    simp only [g, Category.assoc, kernel.condition, comp_zero]
  have hN : g ≫ pN = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    have hMi : g.f i ≫ (pM).f i = 0 := by
      simpa only [comp_f, zero_f] using congrArg (fun f => f.f i) hM
    have hBi : g.f i ≫ countableProductBandProjectionComponent K X χ M N i = 0 := by
      simpa only [g, comp_f, zero_f, countableProductBandProjection_f, Category.assoc]
        using congrArg (fun f => f.f i) hf
    simpa only [comp_f, zero_f] using
      countableProductPrefixProjection_zero_of_band K X χ b a hrow M N i (g.f i) hMi hBi
  let l : L ⟶ kernel pN := kernel.lift pN g hN
  refine ⟨l, ?_⟩
  apply (cancel_mono ιM).1
  calc
    (l ≫ t) ≫ ιM = l ≫ ιN := by
      rw [Category.assoc, countableProductTailMap_ι]
    _ = g := kernel.lift_ι pN g hN
    _ = f ≫ ιM := rfl

/-- The original tails at N and M and the finite band form a short exact sequence. -/
theorem countableProductBandSequence_shortExact :
    (countableProductBandSequence K X χ b a hrow M N hMN).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _
    (countableProductBandSequence_isKernel K X χ b a hrow M N hMN)
  mono_f := by
    change Mono t
    infer_instance
  epi_g := by
    change Epi πB
    infer_instance

local notation "hS" => countableProductBandSequence_shortExact K X χ b a hrow M N hMN

/-- The actual cokernel of the original tail inclusion is the computed finite-band complex. -/
def countableProductTailQuotientIso : cokernel t ≅ B :=
  let S := countableProductBandSequence K X χ b a hrow M N hMN
  letI : Epi S.g := (hS).epi_g
  let exactness : S.Exact := (hS).exact
  let projection : S.X₂ ⟶ cokernel t := cokernel.π t
  have projectionZero : S.f ≫ projection = 0 := cokernel.condition t
  have bandZero : t ≫ πB = 0 := countableProductTailMap_bandProjection K X χ b a hrow M N hMN
  let forward : cokernel t ⟶ B := cokernel.desc t πB bandZero
  let inverse : B ⟶ cokernel t := exactness.desc projection projectionZero
  have forwardReadout : cokernel.π t ≫ forward = πB := cokernel.π_desc t πB bandZero
  have inverseReadout : πB ≫ inverse = cokernel.π t := exactness.g_desc projection projectionZero
  { hom := forward
    inv := inverse
    hom_inv_id := by
      apply (cancel_epi (cokernel.π t)).1
      calc
        _ = (cokernel.π t ≫ forward) ≫ inverse :=
          (Category.assoc (cokernel.π t) forward inverse).symm
        _ = πB ≫ inverse :=
          congrArg (fun g : kernel pM ⟶ B => g ≫ inverse) forwardReadout
        _ = cokernel.π t := inverseReadout
        _ = _ := (Category.comp_id (cokernel.π t)).symm
    inv_hom_id := by
      apply (cancel_epi πB).1
      calc
        _ = (πB ≫ inverse) ≫ forward := (Category.assoc πB inverse forward).symm
        _ = cokernel.π t ≫ forward :=
          congrArg (fun g : kernel pM ⟶ cokernel t => g ≫ forward) inverseReadout
        _ = πB := forwardReadout
        _ = _ := (Category.comp_id πB).symm }

/-- The canonical quotient chart retains the original smaller-tail band projection. -/
@[reassoc (attr := simp)]
theorem countableProductTailQuotientIso_π_hom :
    cokernel.π t ≫ (countableProductTailQuotientIso K X χ b a hrow M N hMN).hom = πB :=
  cokernel.π_desc t πB (countableProductTailMap_bandProjection K X χ b a hrow M N hMN)

/-- The inverse quotient chart recovers the original cokernel projection. -/
@[reassoc (attr := simp)]
theorem countableProductTailQuotientIso_projection_inv :
    πB ≫ (countableProductTailQuotientIso K X χ b a hrow M N hMN).inv =
      cokernel.π t := by
  rw [← countableProductTailQuotientIso_π_hom K X χ b a hrow M N hMN,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Every original quotient degree is the finite product of its original band factors. -/
def countableProductTailQuotientXIso (i : I) :
    (cokernel t).X i ≅ ∏ᶜ (fun n : Pi.finiteBandIndex M N => X i n.1.val) :=
  (eval C c i).mapIso (countableProductTailQuotientIso K X χ b a hrow M N hMN)

/-- The original quotient coordinate chart agrees with the original tail inclusion and
product projection, before any homology readout. -/
theorem countableProductTailQuotientXIso_π (i : I) (n : Pi.finiteBandIndex M N) :
    (cokernel.π t).f i ≫ (countableProductTailQuotientXIso K X χ b a hrow M N hMN i).hom ≫
        Pi.π _ n =
      (ιM).f i ≫ (χ i).hom ≫ Pi.π (X i) n.1.val := by
  have h := congrArg (fun f => f.f i)
    (countableProductTailQuotientIso_π_hom K X χ b a hrow M N hMN)
  have hπ := congrArg (fun f => f ≫ Pi.π
    (fun k : Pi.finiteBandIndex M N => X i k.1.val) n) h
  simpa only [countableProductTailQuotientXIso, Functor.mapIso_hom, eval_map,
    comp_f, countableProductBandProjection_f, countableProductBandProjectionComponent,
    Category.assoc, Pi.finiteBandProjection_π] using hπ

section Restriction

variable (P : ℕ) (hNP : N ≤ P)

/-- Retain the original band coordinates below the smaller upper cutoff in one degree. -/
def productBandRestrictionComponent (i : I) :
    (∏ᶜ (fun n : Pi.finiteBandIndex M P => X i n.1.val)) ⟶
      ∏ᶜ (fun n : Pi.finiteBandIndex M N => X i n.1.val) :=
  Pi.finiteBandRestriction M N (X i) P hNP

private theorem productBandProjection_restriction_component (i : I) :
    (countableProductBandProjection K X χ b a hrow M P).f i ≫
        productBandRestrictionComponent X M N P hNP i = (πB).f i := by
  simp only [countableProductBandProjection_f, countableProductBandProjectionComponent,
    productBandRestrictionComponent, Category.assoc, Pi.finiteBandProjection_restriction]

/-- Forgetting the upper part of the original band is a morphism of the computed complexes. -/
def countableProductBandRestriction :
    countableProductBand K X χ b a hrow M P ⟶ B where
  f i := productBandRestrictionComponent X M N P hNP i
  comm' i j _ := by
    let largeProjection := countableProductBandProjection K X χ b a hrow M P
    let smallProjection := countableProductBandProjection K X χ b a hrow M N
    let ρi := productBandRestrictionComponent X M N P hNP i
    let ρj := productBandRestrictionComponent X M N P hNP j
    have smallI : largeProjection.f i ≫ ρi = smallProjection.f i :=
      productBandProjection_restriction_component K X χ b a hrow M N P hNP i
    have smallJ : largeProjection.f j ≫ ρj = smallProjection.f j :=
      productBandProjection_restriction_component K X χ b a hrow M N P hNP j
    apply (cancel_epi (largeProjection.f i)).1
    change largeProjection.f i ≫ ρi ≫ (B).d i j =
      largeProjection.f i ≫ (countableProductBand K X χ b a hrow M P).d i j ≫ ρj
    calc
      _ = (largeProjection.f i ≫ ρi) ≫ (B).d i j :=
        (Category.assoc (largeProjection.f i) ρi ((B).d i j)).symm
      _ = smallProjection.f i ≫ (B).d i j :=
        congrArg (fun g : (kernel pM).X i ⟶ (B).X i => g ≫ (B).d i j) smallI
      _ = (kernel pM).d i j ≫ smallProjection.f j := smallProjection.comm i j
      _ = (kernel pM).d i j ≫ largeProjection.f j ≫ ρj :=
        congrArg (fun g : (kernel pM).X j ⟶ (B).X j => (kernel pM).d i j ≫ g) smallJ.symm
      _ = _ := (largeProjection.comm_assoc i j ρj).symm

/-- Upper-cutoff restriction commutes with the same original smaller-tail projection. -/
@[reassoc (attr := simp)]
theorem countableProductBandProjection_restriction :
    countableProductBandProjection K X χ b a hrow M P ≫
        countableProductBandRestriction K X χ b a hrow M N P hNP = πB := by
  apply HomologicalComplex.hom_ext
  intro i
  exact productBandProjection_restriction_component K X χ b a hrow M N P hNP i

/-- Upper-cutoff restriction gives the actual morphism of the original band short sequences. -/
def countableProductBandSequenceRestriction :
    countableProductBandSequence K X χ b a hrow M P (le_trans hMN hNP) ⟶
      countableProductBandSequence K X χ b a hrow M N hMN where
  τ₁ := countableProductTailMap K X χ b a hrow N P hNP
  τ₂ := 𝟙 _
  τ₃ := countableProductBandRestriction K X χ b a hrow M N P hNP
  comm₁₂ := by
    let upperTail := countableProductTailMap K X χ b a hrow M P (le_trans hMN hNP)
    change countableProductTailMap K X χ b a hrow N P hNP ≫ t = upperTail ≫ 𝟙 (kernel pM)
    exact (countableProductTailMap_comp K X χ b a hrow M N P hMN hNP).trans
      (Category.comp_id upperTail).symm
  comm₂₃ := by
    change 𝟙 (kernel pM) ≫ πB =
      countableProductBandProjection K X χ b a hrow M P ≫
        countableProductBandRestriction K X χ b a hrow M N P hNP
    exact (Category.id_comp πB).trans
      (countableProductBandProjection_restriction K X χ b a hrow M N P hNP).symm

/-- The native quotient map under an upper-cutoff change commutes with the computed band charts. -/
theorem countableProductTailQuotientIso_restriction :
    cokernel.map
        (countableProductTailMap K X χ b a hrow M P (le_trans hMN hNP)) t
        (countableProductTailMap K X χ b a hrow N P hNP) (𝟙 _)
        (by simpa only [Category.comp_id] using
          (countableProductTailMap_comp K X χ b a hrow M N P hMN hNP).symm) ≫
      (countableProductTailQuotientIso K X χ b a hrow M N hMN).hom =
    (countableProductTailQuotientIso K X χ b a hrow M P (le_trans hMN hNP)).hom ≫
      countableProductBandRestriction K X χ b a hrow M N P hNP := by
  apply (cancel_epi (cokernel.π
    (countableProductTailMap K X χ b a hrow M P (le_trans hMN hNP)))).1
  simp only [Category.assoc, cokernel.map, cokernel.π_desc_assoc, Category.id_comp,
    countableProductTailQuotientIso_π_hom,
    countableProductTailQuotientIso_π_hom_assoc, countableProductBandProjection_restriction]

/-- The original homology connecting maps commute with the actual upper-cutoff restriction. -/
theorem countableProductBand_δ_restriction (i j : I) (hij : c.Rel i j) :
    (countableProductBandSequence_shortExact K X χ b a hrow M P
      (le_trans hMN hNP)).δ i j hij ≫
        homologyMap (countableProductTailMap K X χ b a hrow N P hNP) j =
      homologyMap (countableProductBandRestriction K X χ b a hrow M N P hNP) i ≫
        (countableProductBandSequence_shortExact K X χ b a hrow M N hMN).δ i j hij := by
  let φ := countableProductBandSequenceRestriction K X χ b a hrow M N hMN P hNP
  let sourceExact := countableProductBandSequence_shortExact K X χ b a hrow M P
    (le_trans hMN hNP)
  let targetExact := countableProductBandSequence_shortExact K X χ b a hrow M N hMN
  change sourceExact.δ i j hij ≫ homologyMap φ.τ₁ j =
    homologyMap φ.τ₃ i ≫ targetExact.δ i j hij
  exact HomologySequence.δ_naturality φ sourceExact targetExact i j hij

end Restriction

end HomologicalComplex
