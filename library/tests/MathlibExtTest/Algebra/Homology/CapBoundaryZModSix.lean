/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Homology.LinearHomCochainChainPairingUnit
public import MathlibExt.Algebra.Homology.TensorUnitor
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# An odd cap boundary over a ring with zero divisors

The chain complex over ZMod 6 has one regular module in every nonnegative degree and
alternating differentials ×3 and ×2. Their consecutive composites are zero. The tensor
unit supplies the actual degree-zero action, and the identity of the tensor total is the
chain diagonal used by the Hom cochain–chain pairing.

A degree-one identity cochain acts on the nonzero (1,2) tensor cell. Its cap value is one,
and its boundary is two. The tensor differential independently gives the remaining term four.
On the (2,1) cell, both the chain-differential cap term and the cochain-differential cap term
are nonzero, with value two, and their difference is zero. These two inputs test both terms
and the odd sign without deriving either value from the boundary identity under test.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HomologicalComplex
open scoped TensorProduct

namespace CapBoundaryZModSix

private abbrev R := ZMod 6
private abbrev M : ModuleCat.{0} R := ModuleCat.of R R

local instance : MonoidalCategory (ChainComplex (ModuleCat.{0} (ZMod 6)) ℕ) :=
  HomologicalComplex.monoidalCategory (ModuleCat.{0} (ZMod 6)) (ComplexShape.down ℕ)

private def scalar (r : R) : M ⟶ M := ModuleCat.ofHom (LinearMap.lsmul R R r)
private def stepScalar (n : ℕ) : R := if n % 2 = 0 then 3 else 2
private def step (n : ℕ) : M ⟶ M := scalar (stepScalar n)

private theorem step_square (n : ℕ) : step (n + 1) ≫ step n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change stepScalar n * (stepScalar (n + 1) * x) = 0
  have hs : stepScalar n * stepScalar (n + 1) = 0 := by
    have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hn with hn | hn <;> norm_num [R, stepScalar, Nat.add_mod, hn] <;>
      exact (by decide : (6 : ZMod 6) = 0)
  rw [← mul_assoc, hs, zero_mul]

private abbrev K : ChainComplex (ModuleCat.{0} R) ℕ :=
  ChainComplex.of (fun _ : ℕ => M) step step_square
private abbrev T : ChainComplex (ModuleCat.{0} R) ℕ := HomologicalComplex.tensorObj K K
private abbrev C : CochainComplex (ModuleCat.{0} R) ℕ :=
  (linearHomCochainComplexFunctor R (ModuleCat.{0} R) M).obj (Opposite.op K)
private def unitAction :
    ChainGradedPairing ((ChainComplex.single₀ (ModuleCat.{0} R)).obj M) K K :=
  (HomologicalComplex.leftUnitor K).hom

private theorem action_eq (q : ℕ) :
    chainGradedPairingDegreeZeroAction R unitAction q = (λ_ (K.X q)).hom := by
  have hu :
      ιTensorObj ((ChainComplex.single₀ (ModuleCat.{0} R)).obj M) K
          0 q q (Nat.zero_add q) ≫ (HomologicalComplex.leftUnitor K).hom.f q =
        ((singleObjXSelf (ComplexShape.down ℕ) 0 M).hom ▷ K.X q) ≫
          (λ_ (K.X q)).hom := by
    simpa only using! (ιTensorObj_leftUnitor_hom K q)
  dsimp only [unitAction, chainGradedPairingDegreeZeroAction]
  rw [hu]
  simp [Category.assoc]

private def P : CochainChainGradedPairing C T K :=
  linearHomCochainChainGradedPairing (K₁ := K) (K₂ := K) (K₃ := T) (L := K)
    (A := M) R (𝟙 T) unitAction
private def cell (p q : ℕ) (x y : R) : T.X (p + q) :=
  (ιTensorObj K K p q (p + q) rfl).hom (x ⊗ₜ[R] y)

private theorem pair_cell (p q : ℕ) (φ : K.X p ⟶ M) (x y : R) :
    (P.pair p q).hom (φ ⊗ₜ[R] cell p q x y) = φ.hom x * y := by
  have hr : @Eq R
      ((linearHomCochainChainPair R (𝟙 T)
          (chainGradedPairingDegreeZeroAction R unitAction) p q).hom
        (φ ⊗ₜ[R] cell p q x y))
      ((linearHomCochainChainPairDesc R
          (chainGradedPairingDegreeZeroAction R unitAction) p q φ).hom
        (cell p q x y)) := by
    simpa only [HomologicalComplex.id_f, Category.id_comp] using!
      (linearHomCochainChainPair_tmul R (𝟙 T)
        (chainGradedPairingDegreeZeroAction R unitAction) p q φ (cell p q x y))
  have h := ιTensorObj_comp_linearHomCochainChainPairDesc R
    (chainGradedPairingDegreeZeroAction R unitAction) p q p q rfl φ
  have hv := congrArg
    (fun f : MonoidalCategory.tensorObj (K.X p) (K.X q) ⟶ K.X q => f.hom (x ⊗ₜ[R] y)) h
  simp only [dite_eq_left rfl, ModuleCat.hom_comp, LinearMap.comp_apply, action_eq] at hv
  change (linearHomCochainChainPairDesc R
      (chainGradedPairingDegreeZeroAction R unitAction) p q φ).hom (cell p q x y) =
    (TensorProduct.lid R R)
      (TensorProduct.map φ.hom LinearMap.id (x ⊗ₜ[R] y)) at hv
  have hd : @Eq R
      ((linearHomCochainChainPairDesc R
          (chainGradedPairingDegreeZeroAction R unitAction) p q φ).hom (cell p q x y))
      (φ.hom x * y) := by
    simpa only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul] using! hv
  simpa only [P, linearHomCochainChainGradedPairing_pair] using! hr.trans hd

private theorem pair_wrong_cell (p q i j : ℕ) (hij : i + j = p + q) (hi : i ≠ p)
    (φ : K.X p ⟶ M) (x y : R) :
    (P.pair p q).hom
      (φ ⊗ₜ[R] (ιTensorObj K K i j (p + q) hij).hom (x ⊗ₜ[R] y)) = 0 := by
  let w : T.X (p + q) := (ιTensorObj K K i j (p + q) hij).hom (x ⊗ₜ[R] y)
  have hr : @Eq R
      ((linearHomCochainChainPair R (𝟙 T)
          (chainGradedPairingDegreeZeroAction R unitAction) p q).hom (φ ⊗ₜ[R] w))
      ((linearHomCochainChainPairDesc R
          (chainGradedPairingDegreeZeroAction R unitAction) p q φ).hom w) := by
    simpa only [HomologicalComplex.id_f, Category.id_comp] using!
      (linearHomCochainChainPair_tmul R (𝟙 T)
        (chainGradedPairingDegreeZeroAction R unitAction) p q φ w)
  have h := ιTensorObj_comp_linearHomCochainChainPairDesc R
    (chainGradedPairingDegreeZeroAction R unitAction) p q i j hij φ
  have hv := congrArg
    (fun f : MonoidalCategory.tensorObj (K.X i) (K.X j) ⟶ K.X q => f.hom (x ⊗ₜ[R] y)) h
  have hd : @Eq R
      ((linearHomCochainChainPairDesc R
          (chainGradedPairingDegreeZeroAction R unitAction) p q φ).hom w) 0 := by
    simpa only [w, dite_eq_right hi, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply] using! hv
  simpa only [P, linearHomCochainChainGradedPairing_pair, w] using! hr.trans hd

private theorem wrong_cell (φ : K.X 2 ⟶ M) :
    (P.pair 2 1).hom (φ ⊗ₜ[R] cell 1 2 1 1) = 0 := by
  simpa only [cell] using! (pair_wrong_cell 2 1 1 2 rfl (by decide) φ 1 1)

private def phi : K.X 1 ⟶ M := 𝟙 M
private def z : T.X 3 := cell 1 2 1 1
private def input : (C.X 1) ⊗[R] (T.X 3) := phi ⊗ₜ[R] z
private def leftMap : MonoidalCategory.tensorObj (C.X 1) (T.X 3) ⟶ K.X 1 := P.pair 1 2 ≫ K.d 2 1
private def firstMap : MonoidalCategory.tensorObj (C.X 1) (T.X 3) ⟶ K.X 1 :=
  (𝟙 (C.X 1) ⊗ₘ T.d 3 2) ≫ P.pair 1 1
private def secondMap : MonoidalCategory.tensorObj (C.X 1) (T.X 3) ⟶ K.X 1 :=
  (C.d 1 2 ⊗ₘ (T.XIsoOfEq (by decide : (1 + 1) + 1 = 1 + (1 + 1))).inv) ≫
    P.pair 2 1

private theorem left_value : leftMap.hom input = (2 : R) := by
  change (K.d 2 1).hom ((P.pair 1 2).hom (phi ⊗ₜ[R] cell 1 2 1 1)) = 2
  rw [pair_cell]
  change (2 : R) * (1 * 1) = 2
  norm_num

private theorem second_value : secondMap.hom input = (0 : R) := by
  change (P.pair 2 1).hom (((C.d 1 2).hom phi) ⊗ₜ[R] cell 1 2 1 1) = 0
  exact wrong_cell ((C.d 1 2).hom phi)

private theorem d_apply_one (n : ℕ) :
    (K.d (n + 1) n).hom (1 : R) = stepScalar n := by
  have h := congrArg (fun f : M ⟶ M => f.hom (1 : R))
    (ChainComplex.of_d (fun _ : ℕ => M) step n)
  change (K.d (n + 1) n).hom (1 : R) = stepScalar n * 1 at h
  exact h.trans (mul_one _)

private theorem d_whiskerRight_one (n q : ℕ) :
    (K.d (n + 1) n ▷ K.X q).hom ((1 : R) ⊗ₜ[R] (1 : R)) =
      stepScalar n ⊗ₜ[R] (1 : R) := by
  rw [ModuleCat.hom_whiskerRight]
  exact (LinearMap.rTensor_tmul (R := R) R (K.d (n + 1) n).hom 1 1).trans
    (congrArg (fun x : R => x ⊗ₜ[R] (1 : R)) (d_apply_one n))

private theorem d_whiskerLeft_one (q n : ℕ) :
    (K.X q ◁ K.d (n + 1) n).hom ((1 : R) ⊗ₜ[R] (1 : R)) =
      (1 : R) ⊗ₜ[R] stepScalar n := by
  rw [ModuleCat.hom_whiskerLeft]
  exact (LinearMap.lTensor_tmul (R := R) R (K.d (n + 1) n).hom 1 1).trans
    (congrArg (fun x : R => (1 : R) ⊗ₜ[R] x) (d_apply_one n))

private theorem first_value : firstMap.hom input = (4 : R) := by
  have hd := congrArg
    (fun f : MonoidalCategory.tensorObj (K.X 1) (K.X 2) ⟶ T.X 2 =>
      f.hom ((1 : R) ⊗ₜ[R] (1 : R)))
    (ιTensorObj_comp_d_down_nat K K 1 2 2 (by decide))
  have hcell : (T.d 3 2).hom z = cell 0 2 3 1 - cell 1 1 1 2 := by
    have hleft : (K.d 1 0 ▷ K.X 2).hom ((1 : R) ⊗ₜ[R] (1 : R)) =
        (3 : R) ⊗ₜ[R] (1 : R) := d_whiskerRight_one 0 2
    have hright : (K.X 1 ◁ K.d 2 1).hom ((1 : R) ⊗ₜ[R] (1 : R)) =
        (1 : R) ⊗ₜ[R] (2 : R) := d_whiskerLeft_one 1 1
    simpa [dite_eq_right (by decide : (1 : ℕ) ≠ 0),
      dite_eq_right (by decide : (2 : ℕ) ≠ 0), Nat.add_one_sub_one,
      ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add, LinearMap.add_apply,
      ModuleCat.hom_zsmul, LinearMap.smul_apply, neg_one_zsmul, sub_eq_add_neg,
      z, cell, hleft, hright] using! hd
  let v : C.X 1 := phi
  let a : T.X 2 := cell 0 2 3 1
  let b : T.X 2 := cell 1 1 1 2
  let f : (C.X 1) ⊗[R] (T.X 2) →ₗ[R] R := (P.pair 1 1).hom
  have ha : f (v ⊗ₜ[R] a) = 0 :=
    pair_wrong_cell 1 1 0 2 rfl (by decide) phi 3 1
  have hb : f (v ⊗ₜ[R] b) = (1 : R) * 2 := pair_cell 1 1 phi 1 2
  change f (v ⊗ₜ[R] (T.d 3 2).hom z) = (4 : R)
  calc
    _ = f (v ⊗ₜ[R] (a - b)) :=
      congrArg (fun x : T.X 2 => f (v ⊗ₜ[R] x)) hcell
    _ = f (v ⊗ₜ[R] a) - f (v ⊗ₜ[R] b) :=
      (congrArg (fun t : (C.X 1) ⊗[R] (T.X 2) => f t)
        (TensorProduct.tmul_sub (R := R) v a b)).trans (f.map_sub _ _)
    _ = (0 : R) - 1 * 2 := congrArg₂ (· - ·) ha hb
    _ = 4 := by decide

private def otherInput : (C.X 1) ⊗[R] (T.X 3) :=
  phi ⊗ₜ[R] cell 2 1 1 1

private theorem other_second_value : secondMap.hom otherInput = (2 : R) := by
  let dphi : C.X 2 := (C.d 1 2).hom (phi : C.X 1)
  change (P.pair 2 1).hom (dphi ⊗ₜ[R] cell 2 1 1 1) = (2 : R)
  refine (pair_cell 2 1 dphi 1 1).trans ?_
  change ((2 : R) * 1) * 1 = 2
  norm_num

private theorem other_first_value : firstMap.hom otherInput = (2 : R) := by
  have hd := congrArg
    (fun f : MonoidalCategory.tensorObj (K.X 2) (K.X 1) ⟶ T.X 2 =>
      f.hom ((1 : R) ⊗ₜ[R] (1 : R)))
    (ιTensorObj_comp_d_down_nat K K 2 1 2 (by decide))
  have hcell : (T.d 3 2).hom (cell 2 1 1 1) = cell 1 1 2 1 + cell 2 0 1 3 := by
    have hleft : (K.d 2 1 ▷ K.X 1).hom ((1 : R) ⊗ₜ[R] (1 : R)) =
        (2 : R) ⊗ₜ[R] (1 : R) := d_whiskerRight_one 1 1
    have hright : (K.X 2 ◁ K.d 1 0).hom ((1 : R) ⊗ₜ[R] (1 : R)) =
        (1 : R) ⊗ₜ[R] (3 : R) := d_whiskerLeft_one 2 0
    simpa [dite_eq_right (by decide : (1 : ℕ) ≠ 0),
      dite_eq_right (by decide : (2 : ℕ) ≠ 0), Nat.add_one_sub_one,
      ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add, LinearMap.add_apply,
      ModuleCat.hom_zsmul, LinearMap.smul_apply, cell, hleft, hright] using! hd
  let v : C.X 1 := phi
  let a : T.X 2 := cell 1 1 2 1
  let b : T.X 2 := cell 2 0 1 3
  let f : (C.X 1) ⊗[R] (T.X 2) →ₗ[R] R := (P.pair 1 1).hom
  have ha : f (v ⊗ₜ[R] a) = (2 : R) * 1 := pair_cell 1 1 phi 2 1
  have hb : f (v ⊗ₜ[R] b) = 0 :=
    pair_wrong_cell 1 1 2 0 rfl (by decide) phi 1 3
  change f (v ⊗ₜ[R] (T.d 3 2).hom (cell 2 1 1 1)) = (2 : R)
  calc
    _ = f (v ⊗ₜ[R] (a + b)) :=
      congrArg (fun x : T.X 2 => f (v ⊗ₜ[R] x)) hcell
    _ = f (v ⊗ₜ[R] a) + f (v ⊗ₜ[R] b) :=
      (congrArg (fun t : (C.X 1) ⊗[R] (T.X 2) => f t)
        (TensorProduct.tmul_add (R := R) v a b)).trans (f.map_add _ _)
    _ = (2 : R) * 1 + 0 := congrArg₂ (· + ·) ha hb
    _ = 2 := by norm_num

example : (P.pair 1 2).hom input = (1 : R) := by
  change (P.pair 1 2).hom (phi ⊗ₜ[R] cell 1 2 1 1) = 1
  rw [pair_cell]
  change (1 : R) * 1 = 1
  norm_num

example : (P.pair 1 2).hom input ≠ (0 : R) := by
  have h : (P.pair 1 2).hom input = (1 : R) := by
    change (P.pair 1 2).hom (phi ⊗ₜ[R] cell 1 2 1 1) = 1
    rw [pair_cell]
    change (1 : R) * 1 = 1
    norm_num
  rw [h]
  decide

example : leftMap.hom input ≠ firstMap.hom input - secondMap.hom input := by
  rw [left_value, first_value, second_value]
  decide

example : (-1 : ℤ) • (firstMap.hom input - secondMap.hom input) = (2 : R) := by
  rw [first_value, second_value]
  decide

example : ((C.d 1 2).hom phi).hom (1 : R) = (2 : R) := by
  change (2 : R) * 1 = 2
  norm_num

example : firstMap.hom otherInput = (2 : R) := other_first_value

example : secondMap.hom otherInput = (2 : R) := other_second_value

example : secondMap.hom otherInput ≠ (0 : R) := by
  rw [other_second_value]
  decide

example : (-1 : ℤ) • (firstMap.hom otherInput - secondMap.hom otherInput) = (0 : R) := by
  rw [other_first_value, other_second_value, sub_self, smul_zero]

end CapBoundaryZModSix
