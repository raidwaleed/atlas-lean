/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.JointCycles
public import MathlibExt.Algebra.Homology.MixedComplex.RescaleB

/-!
# Joint cycles after integer rescaling of B

Rescaling B by an integer keeps b unchanged and enlarges its joint kernel
when torsion is present. Every joint cycle has a canonical image in the
rescaled joint kernel. These maps are natural and compose according to the
existing rescaling functor. An integer unit gives an isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

universe u v

namespace MixedComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The paired operator square for rescaling B. -/
lemma weightedJointCycles_square (a : ℤ) (M : MixedComplex C) (n : ℕ) :
    jointCyclesArrow M n ≫
        prod.map (𝟙 (M.underlying.X ((ComplexShape.down ℕ).next n)))
          (a • (𝟙 (M.underlying.X (n + 1)))) =
      (𝟙 (M.underlying.X n)) ≫
        jointCyclesArrow ((rescaleBFunctor a).obj M) n := by
  apply prod.hom_ext
  · simp only [jointCyclesArrow, rescaleBFunctor_obj_underlying, Category.assoc,
      prod.map_fst, prod.lift_fst,
      Category.comp_id, Category.id_comp]
  · simp only [jointCyclesArrow, rescaleBFunctor_obj_underlying,
      rescaleBFunctor_obj_B, Category.assoc, prod.map_snd,
      prod.lift_snd, comp_zsmul,
      Category.comp_id, Category.id_comp]

/-- Joint cycles map to the joint kernel after rescaling the mixed operator. -/
def weightedJointCyclesComparison (a : ℤ) (M : MixedComplex C) (n : ℕ) :
    jointCycles M n ⟶ jointCycles ((rescaleBFunctor a).obj M) n :=
  kernel.map (jointCyclesArrow M n)
    (jointCyclesArrow ((rescaleBFunctor a).obj M) n) (𝟙 _)
    (prod.map (𝟙 _) (a • (𝟙 _))) (weightedJointCycles_square a M n)

/-- Rescaling comparison preserves the underlying joint-cycle inclusion. -/
@[reassoc (attr := simp)]
lemma weightedJointCyclesComparison_ι (a : ℤ) (M : MixedComplex C) (n : ℕ) :
    weightedJointCyclesComparison a M n ≫
        kernel.ι (jointCyclesArrow ((rescaleBFunctor a).obj M) n) =
      kernel.ι (jointCyclesArrow M n) := by
  simp only [weightedJointCyclesComparison, kernel.map,
    kernel.lift_ι, Category.comp_id]

/-- The rescaling comparison is natural in mixed-complex morphisms. -/
lemma weightedJointCyclesComparison_naturality (a : ℤ)
    {M N : MixedComplex C} (f : M ⟶ N) (n : ℕ) :
    jointCyclesMap f n ≫ weightedJointCyclesComparison a N n =
      weightedJointCyclesComparison a M n ≫
        jointCyclesMap ((rescaleBFunctor a).map f) n := by
  apply (cancel_mono
    (kernel.ι (jointCyclesArrow ((rescaleBFunctor a).obj N) n))).1
  rw [Category.assoc, weightedJointCyclesComparison_ι, jointCyclesMap_ι,
    Category.assoc, jointCyclesMap_ι, ← Category.assoc,
    weightedJointCyclesComparison_ι]
  have hComponent : ((rescaleBFunctor a).map f).underlying.f n = f.underlying.f n :=
    congrArg (fun k : M.underlying ⟶ N.underlying => k.f n)
      (rescaleBFunctor_map_underlying a f)
  exact congrArg (fun k : M.underlying.X n ⟶ N.underlying.X n =>
    kernel.ι (jointCyclesArrow M n) ≫ k) hComponent.symm

/-- Joint-cycle rescaling is a natural transformation. -/
def weightedJointCyclesNatTrans (a : ℤ) (n : ℕ) :
    jointCyclesFunctor C n ⟶
      rescaleBFunctor a ⋙ jointCyclesFunctor C n where
  app M := weightedJointCyclesComparison a M n
  naturality {_M _N} f := weightedJointCyclesComparison_naturality a f n

/-- Rescaling comparisons compose through the canonical comparison of rescaling functors. -/
lemma weightedJointCyclesComparison_comp (a b : ℤ)
    (M : MixedComplex C) (n : ℕ) :
    (weightedJointCyclesComparison a M n ≫
        weightedJointCyclesComparison b ((rescaleBFunctor a).obj M) n) ≫
      jointCyclesMap ((rescaleBFunctorCompIso a b).hom.app M) n =
      weightedJointCyclesComparison (b * a) M n := by
  let M₁ := (rescaleBFunctor a).obj M
  let M₂ := (rescaleBFunctor b).obj M₁
  let M₃ := (rescaleBFunctor (b * a)).obj M
  let p : jointCycles M n ⟶ jointCycles M₁ n := weightedJointCyclesComparison a M n
  let q : jointCycles M₁ n ⟶ jointCycles M₂ n := weightedJointCyclesComparison b M₁ n
  let φ : M₂ ⟶ M₃ := (rescaleBFunctorCompIso a b).hom.app M
  let ι := kernel.ι (jointCyclesArrow M n)
  let ι₂ := kernel.ι (jointCyclesArrow M₂ n)
  let ι₃ := kernel.ι (jointCyclesArrow M₃ n)
  apply (cancel_mono ι₃).1
  have hIso : jointCyclesMap φ n ≫ ι₃ = ι₂ :=
    Eq.trans (jointCyclesMap_ι φ n) (by
      change ι₂ ≫ 𝟙 (M.underlying.X n) = ι₂
      exact Category.comp_id ι₂)
  have hIterated : (p ≫ q) ≫ ι₂ = ι :=
    Eq.trans (Category.assoc p q ι₂)
      (Eq.trans (congrArg (fun k : jointCycles M₁ n ⟶ M.underlying.X n => p ≫ k)
        (weightedJointCyclesComparison_ι b M₁ n)) (weightedJointCyclesComparison_ι a M n))
  exact Eq.trans (Category.assoc (p ≫ q) (jointCyclesMap φ n) ι₃)
    (Eq.trans (congrArg (fun k : jointCycles M₂ n ⟶ M.underlying.X n => (p ≫ q) ≫ k) hIso)
      (Eq.trans hIterated (weightedJointCyclesComparison_ι (b * a) M n).symm))

/-- Unit rescaling is the identity through its canonical mixed-complex comparison. -/
lemma weightedJointCyclesComparison_one (M : MixedComplex C) (n : ℕ) :
    weightedJointCyclesComparison 1 M n ≫
        jointCyclesMap (rescaleBFunctorOneIso.hom.app M) n =
      𝟙 (jointCycles M n) := by
  let N := (rescaleBFunctor 1).obj M
  let φ : N ⟶ M := rescaleBFunctorOneIso.hom.app M
  let p : jointCycles M n ⟶ jointCycles N n := weightedJointCyclesComparison 1 M n
  let ι := kernel.ι (jointCyclesArrow M n)
  let ι' := kernel.ι (jointCyclesArrow N n)
  apply (cancel_mono ι).1
  have hIso : jointCyclesMap φ n ≫ ι = ι' :=
    Eq.trans (jointCyclesMap_ι φ n) (by
      change ι' ≫ 𝟙 (M.underlying.X n) = ι'
      exact Category.comp_id ι')
  exact Eq.trans (Category.assoc p (jointCyclesMap φ n) ι)
    (Eq.trans (congrArg (fun k : jointCycles N n ⟶ M.underlying.X n => p ≫ k) hIso)
      (Eq.trans (weightedJointCyclesComparison_ι 1 M n) (Category.id_comp ι).symm))

/-- An integer unit acts invertibly on each object through scalar multiplication. -/
def integerUnitSelfIso (u : ℤˣ) (X : C) : X ≅ X where
  hom := (u : ℤ) • (𝟙 X)
  inv := ((u⁻¹ : ℤˣ) : ℤ) • (𝟙 X)
  hom_inv_id := by
    have hu : ((u⁻¹ : ℤˣ) : ℤ) * (u : ℤ) = 1 := u.inv_val
    simp only [zsmul_comp, comp_zsmul, Category.id_comp, smul_smul, hu, one_smul]
  inv_hom_id := by
    have hu : (u : ℤ) * ((u⁻¹ : ℤˣ) : ℤ) = 1 := u.val_inv
    simp only [zsmul_comp, comp_zsmul, Category.id_comp, smul_smul, hu, one_smul]

/-- Rescaling B by an integer unit preserves the joint-cycle object. -/
def weightedJointCyclesUnitIso (u : ℤˣ) (M : MixedComplex C) (n : ℕ) :
    jointCycles M n ≅ jointCycles ((rescaleBFunctor (u : ℤ)).obj M) n := by
  let e := integerUnitSelfIso u (M.underlying.X (n + 1))
  letI : IsIso ((u : ℤ) • (𝟙 (M.underlying.X (n + 1)))) := by
    change IsIso e.hom
    infer_instance
  letI : IsIso (weightedJointCyclesComparison (u : ℤ) M n) := by
    dsimp only [weightedJointCyclesComparison]
    infer_instance
  exact asIso (weightedJointCyclesComparison (u : ℤ) M n)

end MixedComplex
