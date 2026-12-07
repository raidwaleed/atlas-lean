/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ZeroDifferential
public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesComplex
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# The native connecting map of the cycles-complex sequence

The connecting morphism of the canonical cycles--complex--outgoing-image
sequence is the original boundary inclusion after identifying the homology
of its zero-differential end complexes with their actual terms. Its sign
comes from the native connecting-map representative rule.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex

section ZeroDifferential

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {I : Type w} {c : ComplexShape I}
  {G : HomologicalComplex C c} {A : C}

/-- A lifted cycle in a zero-differential complex retains its original degree morphism. -/
@[reassoc]
theorem ZeroDifferential.liftCycles_homologyIso_hom
    (hG : ZeroDifferential G) {i j : I} (hj : c.next i = j) [G.HasHomology i]
    (x : A ⟶ G.X i) (hx : x ≫ G.d i j = 0) :
    G.liftCycles x j hj hx ≫ G.homologyπ i ≫
        (G.zeroDifferentialHomologyIso i hG).hom = x := by
  rw [ZeroDifferential.projection_homologyIso hG i, G.liftCycles_i]

/-- The original degree morphism followed by the canonical inverse represents its homology class. -/
theorem ZeroDifferential.liftCycles_homologyIso_inv
    (hG : ZeroDifferential G) {i j : I} (hj : c.next i = j) [G.HasHomology i]
    (x : A ⟶ G.X i) (hx : x ≫ G.d i j = 0) :
    G.liftCycles x j hj hx ≫ G.homologyπ i =
      x ≫ (G.zeroDifferentialHomologyIso i hG).inv := by
  apply (cancel_mono (G.zeroDifferentialHomologyIso i hG).hom).mp
  simp only [Category.assoc, ZeroDifferential.liftCycles_homologyIso_hom,
    Iso.inv_hom_id, Category.comp_id]

end ZeroDifferential

section CyclesSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : ChainComplex C ℕ)

private theorem factorThruImage_comp_eqToHom (i : ℕ) {j j' : ℕ} (h : j = j') :
    Abelian.factorThruImage (K.d i j) ≫
        eqToHom (congrArg (fun k => Abelian.image (K.d i k)) h) =
      Abelian.factorThruImage (K.d i j') := by
  subst j'
  simp

/-- The native connecting map is the actual incoming image-to-cycle map with its native sign. -/
theorem cyclesComplexSequence_δ_homologyIso (n : ℕ) :
    ((outgoingImageZeroComplex K).zeroDifferentialHomologyIso (n + 1)
        (fun _ _ => rfl)).inv ≫
      (cyclesComplexSequence_shortExact K).δ (n + 1) n rfl ≫
        ((cyclesZeroComplex K).zeroDifferentialHomologyIso n
          (fun _ _ => rfl)).hom =
      eqToHom (congrArg (fun j => Abelian.image (K.d (n + 1) j))
        ((ComplexShape.down ℕ).next_eq'
          (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl))) ≫
        boundaryCyclesMap K (n + 1) n := by
  let S := cyclesComplexSequence K
  let Z := cyclesZeroComplex K
  let O := outgoingImageZeroComplex K
  have hZ : ZeroDifferential Z := fun _ _ => rfl
  have hO : ZeroDifferential O := fun _ _ => rfl
  let eZ := Z.zeroDifferentialHomologyIso n hZ
  let eO := O.zeroDifferentialHomologyIso (n + 1) hO
  have hnext : (ComplexShape.down ℕ).next (n + 1) = n :=
    (ComplexShape.down ℕ).next_eq' (by simp [ComplexShape.down_Rel])
  let b : K.X (n + 1) ⟶ O.X (n + 1) := S.g.f (n + 1)
  let : Epi b := by
    change Epi (Abelian.factorThruImage (K.d (n + 1) ((ComplexShape.down ℕ).next (n + 1))))
    infer_instance
  have hb : b ≫ O.d (n + 1) n = 0 := CategoryTheory.Limits.comp_zero
  have hx₂ : (𝟙 (K.X (n + 1))) ≫ S.g.f (n + 1) = b := Category.id_comp _
  have hx₁ : K.toCycles (n + 1) n ≫ S.f.f n =
      (𝟙 (K.X (n + 1))) ≫ K.d (n + 1) n := by
    exact (K.toCycles_i (n + 1) n).trans (Category.id_comp _).symm
  have hij : (ComplexShape.down ℕ).Rel (n + 1) n := by
    simp [ComplexShape.down_Rel]
  let δ : O.homology (n + 1) ⟶ Z.homology n :=
    (cyclesComplexSequence_shortExact K).δ (n + 1) n hij
  have hcycle : K.toCycles (n + 1) n ≫ Z.d n ((ComplexShape.down ℕ).next n) = 0 :=
    CategoryTheory.Limits.comp_zero
  have hδ :
      O.liftCycles b n hnext hb ≫ O.homologyπ (n + 1) ≫ δ =
        Z.liftCycles (K.toCycles (n + 1) n) ((ComplexShape.down ℕ).next n) rfl hcycle ≫
          Z.homologyπ n :=
    (cyclesComplexSequence_shortExact K).δ_eq (n + 1) n hij b hb
      (𝟙 (K.X (n + 1))) hx₂ (K.toCycles (n + 1) n) hx₁
      ((ComplexShape.down ℕ).next n) rfl
  have hsource : O.liftCycles b n hnext hb ≫ O.homologyπ (n + 1) = b ≫ eO.inv :=
    ZeroDifferential.liftCycles_homologyIso_inv hO hnext b hb
  have hconnecting : (b ≫ eO.inv) ≫ δ = K.toCycles (n + 1) n ≫ eZ.inv := by
    calc
      (b ≫ eO.inv) ≫ δ =
          (O.liftCycles b n hnext hb ≫ O.homologyπ (n + 1)) ≫ δ :=
        congrArg (fun f => f ≫ δ) hsource.symm
      _ = O.liftCycles b n hnext hb ≫ O.homologyπ (n + 1) ≫ δ := Category.assoc _ _ _
      _ = Z.liftCycles (K.toCycles (n + 1) n) ((ComplexShape.down ℕ).next n) rfl hcycle ≫
          Z.homologyπ n := hδ
      _ = K.toCycles (n + 1) n ≫ eZ.inv :=
        ZeroDifferential.liftCycles_homologyIso_inv hZ rfl (K.toCycles (n + 1) n) hcycle
  let imageComparison : O.X (n + 1) ⟶ Abelian.image (K.d (n + 1) n) :=
    eqToHom (congrArg (fun j => Abelian.image (K.d (n + 1) j)) hnext)
  have hfactor : b ≫ imageComparison = Abelian.factorThruImage (K.d (n + 1) n) :=
    factorThruImage_comp_eqToHom K (n + 1) hnext
  let cycleRepresentative : K.X (n + 1) ⟶ Z.X n := K.toCycles (n + 1) n
  let boundaryInclusion : Abelian.image (K.d (n + 1) n) ⟶ Z.X n :=
    boundaryCyclesMap K (n + 1) n
  have hassoc : b ≫ eO.inv ≫ δ ≫ eZ.hom = ((b ≫ eO.inv) ≫ δ) ≫ eZ.hom := by
    simp only [Category.assoc]
  have hrepresentative :
      ((b ≫ eO.inv) ≫ δ) ≫ eZ.hom = (cycleRepresentative ≫ eZ.inv) ≫ eZ.hom :=
    congrArg (fun f => f ≫ eZ.hom) hconnecting
  have hcancel : (cycleRepresentative ≫ eZ.inv) ≫ eZ.hom = cycleRepresentative := by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hleft : b ≫ eO.inv ≫ δ ≫ eZ.hom = cycleRepresentative :=
    hassoc.trans (hrepresentative.trans hcancel)
  have hboundary :
      Abelian.factorThruImage (K.d (n + 1) n) ≫ boundaryInclusion = cycleRepresentative :=
    factorThruImage_boundaryCyclesMap K (n + 1) n
  have hright : b ≫ imageComparison ≫ boundaryInclusion = cycleRepresentative :=
    (Category.assoc b imageComparison boundaryInclusion).symm.trans
      ((congrArg (fun f => f ≫ boundaryInclusion) hfactor).trans hboundary)
  change eO.inv ≫ δ ≫ eZ.hom = imageComparison ≫ boundaryInclusion
  apply (cancel_epi b).mp
  exact hleft.trans hright.symm

end CyclesSequence

end HomologicalComplex
