/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Comonad.BarResolution
public import MathlibExt.CategoryTheory.Adjunction.ComonadSquare
public import MathlibExt.CategoryTheory.Comonad.BarFunctorSquare
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.Abel
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Homology.ShortComplex.Homology
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive

/-!
# Nonflat polynomial evaluation in an actual adjunction square

Evaluation F₃[X]→F₃ defines the coefficient functor. The residue module has X-torsion,
evaluation has no module section, and the target is neither projective nor flat.
The source adjunction is native polynomial extension/restriction; the target adjunction
is native extension/restriction along the identity. Their left square is the canonical
scalar-extension composition isomorphism.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped TensorProduct ChangeOfRings Simplicial

namespace NormalizedBarScalarSquareTests

public abbrev k := ZMod 3
public scoped instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
open scoped NormalizedBarScalarSquareTests
public abbrev R := Polynomial k
public abbrev evaluation : R →+* k := Polynomial.evalRingHom 0
@[expose] public scoped instance evaluationModule : Module R k := Module.compHom k evaluation
public abbrev C := ModuleCat.{0} R
public abbrev D := ModuleCat.{0} k
public abbrev M : C := ModuleCat.of R k
public abbrev Z : C := ModuleCat.of R R
public abbrev L : D ⥤ C := ModuleCat.extendScalars (Polynomial.C : k →+* R)
public abbrev U : C ⥤ D := ModuleCat.restrictScalars (Polynomial.C : k →+* R)
public abbrev F : C ⥤ D := ModuleCat.extendScalars evaluation
public abbrev L' : D ⥤ D := ModuleCat.extendScalars (RingHom.id k)
public abbrev U' : D ⥤ D := ModuleCat.restrictScalars (RingHom.id k)
public abbrev a : L ⊣ U := ModuleCat.extendRestrictScalarsAdj (Polynomial.C : k →+* R)
public abbrev b : L' ⊣ U' := ModuleCat.extendRestrictScalarsAdj (RingHom.id k)
public abbrev G := a.toComonad
public abbrev H := b.toComonad
public abbrev P := Comonad.resolutionAugmented G M
public abbrev cEval : F ⊣ ModuleCat.restrictScalars evaluation :=
  ModuleCat.extendRestrictScalarsAdj evaluation
public scoped instance polynomialExtensionAdditive : L.Additive := a.left_adjoint_additive
public scoped instance identityExtensionAdditive : L'.Additive := b.left_adjoint_additive
public scoped instance evaluationExtensionAdditive : F.Additive := cEval.left_adjoint_additive
public scoped instance sourceComonadAdditive : G.toFunctor.Additive := inferInstanceAs (U ⋙ L).Additive
public scoped instance targetComonadAdditive : H.toFunctor.Additive := inferInstanceAs (U' ⋙ L').Additive
public abbrev V₀ : C := G.obj M
public abbrev V₁ : C := G.obj V₀
public abbrev V₂ : C := G.obj V₁

@[expose] public def residue : Z ⟶ M := ModuleCat.ofHom {
  toFun := evaluation
  map_add' := evaluation.map_add
  map_smul' := evaluation.map_mul }

private theorem residue_epi : Epi residue := (ModuleCat.epi_iff_surjective residue).2 (by
  intro x
  exact ⟨Polynomial.C x, Polynomial.eval_C⟩)

public theorem X_torsion : (Polynomial.X : R) • (1 : M) = 0 := by
  change evaluation Polynomial.X * (1 : k) = 0
  simp [evaluation]

public theorem residue_nonsplit : ¬ ∃ s : M ⟶ Z, s ≫ residue = 𝟙 M := by
  rintro ⟨s, hs⟩
  have h := s.hom.map_smul (Polynomial.X : R) (1 : M)
  rw [X_torsion, map_zero] at h
  have hz : (Polynomial.X : R) * s.hom (1 : M) = 0 := h.symm
  have h₀ : s.hom (1 : M) = 0 := (mul_eq_zero.1 hz).resolve_left Polynomial.X_ne_zero
  have hv := ConcreteCategory.congr_hom hs (1 : M)
  change evaluation (s.hom (1 : M)) = (1 : k) at hv
  rw [h₀, map_zero] at hv
  exact zero_ne_one hv

public theorem target_not_projective : ¬ Projective M := by
  intro h
  letI : Projective M := h
  letI : Epi residue := residue_epi
  exact residue_nonsplit ⟨Projective.factorThru (𝟙 M) residue,
    Projective.factorThru_comp (𝟙 M) residue⟩

public theorem residue_not_flat : ¬ Module.Flat R k := by
  intro h
  letI : Module.Flat R k := h
  have hi : IsSMulRegular k (Polynomial.X : R) :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero' Polynomial.X_ne_zero)
  have hsmul : (Polynomial.X : R) • (1 : k) = (Polynomial.X : R) • (0 : k) := by
    rw [X_torsion, smul_zero]
  exact one_ne_zero (hi hsmul)

public theorem evaluation_C : evaluation.comp (Polynomial.C : k →+* R) = RingHom.id k := by
  ext x
  exact Polynomial.eval_C

@[expose] public def leftSquare : (𝟭 D) ⋙ L' ≅ L ⋙ F :=
  Functor.leftUnitor L' ≪≫
    eqToIso (congrArg ModuleCat.extendScalars evaluation_C.symm) ≪≫
      ModuleCat.extendScalarsComp (Polynomial.C : k →+* R) evaluation

/-- The four raw points are formed by the actual adjunction units before any comparison. -/
@[expose] public def sourceUnit₀ : V₀ :=
  (a.unit.app (U.obj M)).hom (show U.obj M from (1 : M))

@[expose] public def innerX : V₀ := (Polynomial.X : R) • sourceUnit₀

@[expose] public def sourceX₁ : V₁ :=
  (a.unit.app (U.obj V₀)).hom (show U.obj V₀ from innerX)

@[expose] public def rawUnit₀ : F.obj V₀ := (cEval.unit.app V₀).hom sourceUnit₀

@[expose] public def rawX₁ : F.obj V₁ := (cEval.unit.app V₁).hom sourceX₁

private theorem sourceUnit₀_tensor :
    sourceUnit₀ = (1 : R) ⊗ₜ[k, Polynomial.C] (show U.obj M from (1 : M)) :=
  ModuleCat.extendRestrictScalarsAdj_unit_app_apply _ _ _

private theorem sourceX₁_tensor :
    sourceX₁ = (1 : R) ⊗ₜ[k, Polynomial.C] (show U.obj V₀ from innerX) :=
  ModuleCat.extendRestrictScalarsAdj_unit_app_apply _ _ _

private theorem rawX₁_tensor :
    rawX₁ = (1 : k) ⊗ₜ[R, evaluation] sourceX₁ :=
  ModuleCat.extendRestrictScalarsAdj_unit_app_apply _ _ _

public theorem counit_sourceUnit₀ : (a.counit.app M).hom sourceUnit₀ = (1 : M) := by
  rw [sourceUnit₀_tensor]
  exact ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul
    (Polynomial.C : k →+* R) M (1 : M)

private theorem counit_innerX : (a.counit.app M).hom innerX = 0 := by
  let ε : V₀ ⟶ M := a.counit.app M
  change ε.hom ((Polynomial.X : R) • sourceUnit₀) = 0
  have h : ε.hom sourceUnit₀ = (1 : M) := counit_sourceUnit₀
  exact (ε.hom.map_smul (Polynomial.X : R) sourceUnit₀).trans
    ((congrArg (fun m : M => (Polynomial.X : R) • m) h).trans X_torsion)

private theorem counit_sourceX₁ : (a.counit.app V₀).hom sourceX₁ = innerX := by
  rw [sourceX₁_tensor]
  exact ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul
    (Polynomial.C : k →+* R) V₀ innerX

private theorem outerUnit_innerX : (cEval.unit.app V₀).hom innerX = 0 := by
  let η : V₀ ⟶ (ModuleCat.restrictScalars evaluation).obj (F.obj V₀) :=
    cEval.unit.app V₀
  letI : Module k (F.obj V₀) := (F.obj V₀).isModule
  let z : F.obj V₀ := η.hom sourceUnit₀
  have hz : (Polynomial.X : R) • η.hom sourceUnit₀ = 0 := by
    change evaluation Polynomial.X • z = 0
    have hx : evaluation Polynomial.X = 0 := by simp [evaluation]
    rw [hx, zero_smul]
  change η.hom ((Polynomial.X : R) • sourceUnit₀) = 0
  exact (η.hom.map_smul (Polynomial.X : R) sourceUnit₀).trans hz

private theorem source_face₁_X : (G.map (a.counit.app M)).hom sourceX₁ = 0 := by
  let u : U.obj V₀ ⟶ U.obj M := U.map (a.counit.app M)
  let x : U.obj V₀ := innerX
  rw [sourceX₁_tensor]
  change (L.map u).hom ((1 : R) ⊗ₜ[k, Polynomial.C] x) = 0
  have h : u.hom x = 0 := counit_innerX
  have he : (L.map u).hom ((1 : R) ⊗ₜ[k, Polynomial.C] x) =
      (1 : R) ⊗ₜ[k, Polynomial.C] (u.hom x) :=
    ModuleCat.ExtendScalars.map_tmul (Polynomial.C : k →+* R) u (1 : R) x
  exact he.trans (by rw [h, TensorProduct.tmul_zero] <;> rfl)

public theorem mapped_face₀_X : (F.map (a.counit.app V₀)).hom rawX₁ = 0 := by
  have h := ConcreteCategory.congr_hom
    (cEval.unit_naturality (a.counit.app V₀)) sourceX₁
  change (cEval.unit.app V₀).hom ((a.counit.app V₀).hom sourceX₁) =
    (F.map (a.counit.app V₀)).hom rawX₁ at h
  rw [counit_sourceX₁, outerUnit_innerX] at h
  exact h.symm

public theorem mapped_face₁_X : (F.map (G.map (a.counit.app M))).hom rawX₁ = 0 := by
  have h := ConcreteCategory.congr_hom
    (cEval.unit_naturality (G.map (a.counit.app M))) sourceX₁
  change (cEval.unit.app V₀).hom ((G.map (a.counit.app M)).hom sourceX₁) =
    (F.map (G.map (a.counit.app M))).hom rawX₁ at h
  rw [source_face₁_X, map_zero] at h
  exact h.symm

public theorem evaluation_apply_C (c : k) : evaluation (Polynomial.C c) = c :=
  DFunLike.congr_fun evaluation_C c

/-- The coefficient coordinate uses the actual restricted field action. -/
@[expose] public def coefficientValue : U.obj M →ₗ[k] k where
  toFun m := m
  map_add' _ _ := rfl
  map_smul' c m := by
    let x : k := m
    change evaluation (Polynomial.C c) * x = c * x
    rw [evaluation_apply_C]

@[expose] public def innerBilinear : U.obj Z →ₗ[k] U.obj M →ₗ[k] k where
  toFun p := p.coeff 1 • coefficientValue
  map_add' p q := by
    ext m
    let p' : R := p
    let q' : R := q
    let x : k := coefficientValue m
    change (p' + q').coeff 1 * x = p'.coeff 1 * x + q'.coeff 1 * x
    rw [Polynomial.coeff_add, add_mul]
  map_smul' c p := by
    ext m
    let p' : R := p
    let x : k := coefficientValue m
    change (Polynomial.C c * p').coeff 1 * x = c * (p'.coeff 1 * x)
    rw [Polynomial.coeff_C_mul, mul_assoc]

public theorem innerLift_tmul (p : R) (m : U.obj M) :
    (TensorProduct.lift innerBilinear) (p ⊗ₜ[k, Polynomial.C] m) =
      p.coeff 1 * coefficientValue m :=
  (TensorProduct.lift.tmul (f' := innerBilinear) p m).trans (by rfl)

/-- Differentiation at zero on the polynomial tensor factor. -/
@[expose] public def innerDecoder : U.obj V₀ ⟶ ModuleCat.of k k := by
  letI : Module k (U.obj V₀) := (U.obj V₀).isModule
  let f : U.obj V₀ →+ k := (TensorProduct.lift innerBilinear).toAddMonoidHom
  let l : U.obj V₀ →ₗ[k] k :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun c x => by
        induction x using TensorProduct.inductionOn with
        | tmul p m =>
          let p' : R := p
          change (TensorProduct.lift innerBilinear)
            ((Polynomial.C c * p') ⊗ₜ[k, Polynomial.C] m) =
              c * (TensorProduct.lift innerBilinear) (p' ⊗ₜ[k, Polynomial.C] m)
          calc
            _ = (Polynomial.C c * p').coeff 1 * coefficientValue m :=
              innerLift_tmul (Polynomial.C c * p') m
            _ = c * (p'.coeff 1 * coefficientValue m) := by rw [Polynomial.coeff_C_mul, mul_assoc]
            _ = _ := congrArg (fun x : k => c * x) (innerLift_tmul p' m).symm
        | add x y hx hy =>
          let x' : U.obj V₀ := x
          let y' : U.obj V₀ := y
          change f (c • (x' + y')) = c • f (x' + y')
          have h₁ : f (c • x') = c • f x' := hx
          have h₂ : f (c • y') = c • f y' := hy
          calc
            _ = f (c • x' + c • y') := congrArg f (smul_add c x' y')
            _ = f (c • x') + f (c • y') := f.map_add _ _
            _ = c • f x' + c • f y' := congrArg₂ (fun a b : k => a + b) h₁ h₂
            _ = c • (f x' + f y') := (smul_add c _ _).symm
            _ = _ := congrArg (fun a : k => c • a) (f.map_add x' y').symm }
  exact ConcreteCategory.ofHom (C := D) (X := U.obj V₀) (Y := ModuleCat.of k k) l

private theorem innerDecoder_tmul (p : R) (m : U.obj M) :
    innerDecoder.hom (p ⊗ₜ[k, Polynomial.C] m) = p.coeff 1 * coefficientValue m := by
  exact innerLift_tmul p m

private theorem innerDecoder_X : innerDecoder.hom (show U.obj V₀ from innerX) = 1 := by
  let m : U.obj M := (1 : M)
  let t : V₀ := (1 : R) ⊗ₜ[k, Polynomial.C] m
  have ht : sourceUnit₀ = t := sourceUnit₀_tensor
  have hs : (Polynomial.X : R) • t =
      ((Polynomial.X : R) ⊗ₜ[k, Polynomial.C] m : V₀) := by
    have h : (Polynomial.X : R) • t =
        (((Polynomial.X : R) * 1) ⊗ₜ[k, Polynomial.C] m : V₀) :=
      ModuleCat.ExtendScalars.smul_tmul
        (f := (Polynomial.C : k →+* R)) (Polynomial.X : R) (1 : R) m
    exact h.trans (congrArg (fun p : R => (p ⊗ₜ[k, Polynomial.C] m : V₀)) (mul_one _))
  have h : innerX = ((Polynomial.X : R) ⊗ₜ[k, Polynomial.C] m : V₀) :=
    (congrArg (fun y : V₀ => (Polynomial.X : R) • y) ht).trans hs
  have hu : (show U.obj V₀ from innerX) =
      ((Polynomial.X : R) ⊗ₜ[k, Polynomial.C] m : U.obj V₀) := h
  exact (congrArg innerDecoder.hom hu).trans
    ((innerDecoder_tmul Polynomial.X m).trans (by
      have hm : coefficientValue m = (1 : k) := rfl
      rw [Polynomial.coeff_X_one, hm, mul_one]))

private theorem evaluation_coeff_zero (p : R) : evaluation p = p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, Polynomial.coeff_add]
  | monomial n c =>
    cases n <;> simp [evaluation, Polynomial.eval_monomial, Polynomial.coeff_monomial]

/-- This is the actual three-face degree-two bar relation detected by the derivative. -/
private theorem derivative_boundary (p q : R) (m : k) :
    evaluation p * q.coeff 1 * m - (p * q).coeff 1 * m +
      p.coeff 1 * evaluation q * m = 0 := by
  rw [evaluation_coeff_zero, evaluation_coeff_zero, Polynomial.mul_coeff_one, add_mul]
  abel

@[expose] public def outerBilinear : U.obj Z →ₗ[k] U.obj V₀ →ₗ[k] k where
  toFun p := evaluation p • innerDecoder.hom
  map_add' p q := by
    ext m
    let p' : R := p
    let q' : R := q
    let x : k := innerDecoder.hom m
    change evaluation (p' + q') * x = evaluation p' * x + evaluation q' * x
    rw [map_add, add_mul]
  map_smul' c p := by
    ext m
    let p' : R := p
    let x : k := innerDecoder.hom m
    change evaluation (Polynomial.C c * p') * x = c * (evaluation p' * x)
    rw [map_mul, evaluation_apply_C, mul_assoc]

public theorem outerLift_tmul (p : R) (m : U.obj V₀) :
    (TensorProduct.lift outerBilinear) (p ⊗ₜ[k, Polynomial.C] m) =
      evaluation p * innerDecoder.hom m :=
  (TensorProduct.lift.tmul (f' := outerBilinear) p m).trans (by rfl)

/-- The functional is R-linear into the actual evaluation-restricted coefficient module. -/
@[expose] public def outerFunctional :
    V₁ ⟶ (ModuleCat.restrictScalars evaluation).obj (ModuleCat.of k k) := by
  let Y := (ModuleCat.restrictScalars evaluation).obj (ModuleCat.of k k)
  letI : Module R V₁ := V₁.isModule
  letI : Module R Y := Y.isModule
  let f : V₁ →+ Y := (TensorProduct.lift outerBilinear).toAddMonoidHom
  let l : V₁ →ₗ[R] Y :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun p x => by
        induction x using TensorProduct.inductionOn with
        | tmul q m =>
          let q' : R := q
          change (TensorProduct.lift outerBilinear)
            ((p * q') ⊗ₜ[k, Polynomial.C] m) =
              evaluation p * (TensorProduct.lift outerBilinear) (q' ⊗ₜ[k, Polynomial.C] m)
          calc
            _ = evaluation (p * q') * innerDecoder.hom m := outerLift_tmul (p * q') m
            _ = evaluation p * (evaluation q' * innerDecoder.hom m) := by rw [map_mul, mul_assoc]
            _ = _ := congrArg (fun x : k => evaluation p * x) (outerLift_tmul q' m).symm
        | add x y hx hy =>
          let x' : V₁ := x
          let y' : V₁ := y
          change f (p • (x' + y')) = p • f (x' + y')
          have h₁ : f (p • x') = p • f x' := hx
          have h₂ : f (p • y') = p • f y' := hy
          calc
            _ = f (p • x' + p • y') := congrArg f (smul_add p x' y')
            _ = f (p • x') + f (p • y') := f.map_add _ _
            _ = p • f x' + p • f y' := congrArg₂ (fun a b : Y => a + b) h₁ h₂
            _ = p • (f x' + f y') := (smul_add p _ _).symm
            _ = _ := congrArg (fun a : Y => p • a) (f.map_add x' y').symm }
  exact ConcreteCategory.ofHom (C := C) (X := V₁) (Y := Y) l

private theorem outerFunctional_tmul (p : R) (m : U.obj V₀) :
    outerFunctional.hom (p ⊗ₜ[k, Polynomial.C] m) =
      evaluation p * innerDecoder.hom m := by
  exact outerLift_tmul p m

/-- The detector on the original scalar-extension tensor is obtained by native adjunction. -/
@[expose] public def rawDecoder : F.obj V₁ ⟶ ModuleCat.of k k :=
  (cEval.homEquiv V₁ (ModuleCat.of k k)).symm outerFunctional

public theorem adjoint_evaluation_readout {X : C}
    (c : X ⟶ (ModuleCat.restrictScalars evaluation).obj (ModuleCat.of k k)) (x : X) :
    ((cEval.homEquiv X (ModuleCat.of k k)).symm c).hom ((cEval.unit.app X).hom x) =
      (show k from c.hom x) := by
  let d : F.obj X ⟶ ModuleCat.of k k := (cEval.homEquiv X (ModuleCat.of k k)).symm c
  let u : X ⟶ (ModuleCat.restrictScalars evaluation).obj (F.obj X) := cEval.unit.app X
  let e : (ModuleCat.restrictScalars evaluation).obj (F.obj X) ⟶
      (ModuleCat.restrictScalars evaluation).obj (ModuleCat.of k k) :=
    (ModuleCat.restrictScalars evaluation).map d
  have he : u ≫ e = c :=
    (cEval.homEquiv_apply_eq d c).2 rfl
  have hv := congrArg (fun f : X ⟶
    (ModuleCat.restrictScalars evaluation).obj (ModuleCat.of k k) => f.hom x) he
  change d.hom (u.hom x) = (show k from c.hom x) at hv
  exact hv

public theorem rawDecoder_outerUnit (x : V₁) :
    rawDecoder.hom ((cEval.unit.app V₁).hom x) = outerFunctional.hom x :=
  adjoint_evaluation_readout outerFunctional x

public theorem rawDecoder_X : rawDecoder.hom rawX₁ = 1 := by
  let m : U.obj V₀ := innerX
  have hy : sourceX₁ = ((1 : R) ⊗ₜ[k, Polynomial.C] m : V₁) := sourceX₁_tensor
  change rawDecoder.hom ((cEval.unit.app V₁).hom sourceX₁) = 1
  have h := (rawDecoder_outerUnit sourceX₁).trans (congrArg outerFunctional.hom hy)
  have hm : innerDecoder.hom m = 1 := innerDecoder_X
  exact h.trans ((outerFunctional_tmul (1 : R) m).trans (by rw [map_one, one_mul, hm]))

public theorem rawX₁_nonzero : rawX₁ ≠ 0 := by
  intro h
  have hd := rawDecoder_X
  rw [h, map_zero] at hd
  exact zero_ne_one hd

private theorem counit_tmul (N : C) (p : R) (m : U.obj N) :
    (a.counit.app N).hom (p ⊗ₜ[k, Polynomial.C] m) = p • (show N from m) := by
  let t : G.obj N := (1 : R) ⊗ₜ[k, Polynomial.C] m
  let ε : G.obj N ⟶ N := a.counit.app N
  have ht : p • t = (p ⊗ₜ[k, Polynomial.C] m : G.obj N) := by
    have h : p • t = ((p * 1) ⊗ₜ[k, Polynomial.C] m : G.obj N) :=
      ModuleCat.ExtendScalars.smul_tmul (f := (Polynomial.C : k →+* R)) p (1 : R) m
    exact h.trans (congrArg (fun q : R => (q ⊗ₜ[k, Polynomial.C] m : G.obj N)) (mul_one p))
  have he : ε.hom t = (show N from m) :=
    ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul
      (Polynomial.C : k →+* R) N (show N from m)
  change ε.hom (p ⊗ₜ[k, Polynomial.C] m) = p • (show N from m)
  exact (congrArg ε.hom ht.symm).trans ((ε.hom.map_smul p t).trans
    (congrArg (fun z : N => p • z) he))

private theorem G_map_tmul {N N' : C} (f : N ⟶ N') (p : R) (m : U.obj N) :
    (G.map f).hom (p ⊗ₜ[k, Polynomial.C] m) =
      p ⊗ₜ[k, Polynomial.C] (show U.obj N' from f.hom (show N from m)) :=
  ModuleCat.ExtendScalars.map_tmul _ (U.map f) p m

@[expose] public def tripleBoundary : V₂ ⟶ V₁ := by
  let f₀ : V₂ ⟶ V₁ := a.counit.app V₁
  let f₁ : V₂ ⟶ V₁ := G.map (a.counit.app V₀)
  let f₂ : V₂ ⟶ V₁ := G.map (G.map (a.counit.app M))
  exact f₀ - f₁ + f₂

public theorem tripleBoundary_functional : tripleBoundary ≫ outerFunctional = 0 := by
  let K := (ModuleCat.restrictScalars evaluation).obj (ModuleCat.of k k)
  let f : V₂ ⟶ K := tripleBoundary ≫ outerFunctional
  let u : V₂ →+ K := f.hom.toAddMonoidHom
  have vanish : ∀ x : V₂, u x = 0 := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul p x =>
      let p' : R := p
      induction x using TensorProduct.inductionOn with
      | tmul q y =>
        let q' : R := q
        induction y using TensorProduct.inductionOn with
        | tmul r m =>
          let r' : R := r
          let inner : U.obj V₀ := r' ⊗ₜ[k, Polynomial.C] m
          let mid : U.obj V₁ := q' ⊗ₜ[k, Polynomial.C] inner
          let x₀ : V₂ := p' ⊗ₜ[k, Polynomial.C] mid
          let e₀ : V₂ ⟶ V₁ := a.counit.app V₁
          let ε₁ : V₁ ⟶ V₀ := a.counit.app V₀
          let ε₀ : V₀ ⟶ M := a.counit.app M
          let e₁ : V₂ ⟶ V₁ := G.map ε₁
          let e₂ : V₂ ⟶ V₁ := G.map (G.map ε₀)
          let yz : U.obj V₀ := (q' * r') ⊗ₜ[k, Polynomial.C] m
          let m' : U.obj M := r' • (show M from m)
          let ym : U.obj V₀ := q' ⊗ₜ[k, Polynomial.C] m'
          change u x₀ = 0
          have h₀ : e₀.hom x₀ = ((p' * q') ⊗ₜ[k, Polynomial.C] inner : V₁) :=
            (counit_tmul V₁ p' mid).trans
              (ModuleCat.ExtendScalars.smul_tmul (f := (Polynomial.C : k →+* R)) p' q' inner)
          have hε₁ : ε₁.hom (show V₁ from mid) = (show V₀ from yz) :=
            (counit_tmul V₀ q' inner).trans
              (ModuleCat.ExtendScalars.smul_tmul (f := (Polynomial.C : k →+* R)) q' r' m)
          have h₁ : e₁.hom x₀ = (p' ⊗ₜ[k, Polynomial.C] yz : V₁) :=
            (G_map_tmul ε₁ p' mid).trans
              (congrArg (fun t : U.obj V₀ => (p' ⊗ₜ[k, Polynomial.C] t : V₁)) hε₁)
          have hε₀ : ε₀.hom (show V₀ from inner) = (show M from m') := counit_tmul M r' m
          have hm : (G.map ε₀).hom (show V₁ from mid) = (show V₀ from ym) :=
            (G_map_tmul ε₀ q' inner).trans
              (congrArg (fun t : U.obj M => (q' ⊗ₜ[k, Polynomial.C] t : V₀)) hε₀)
          have h₂ : e₂.hom x₀ = (p' ⊗ₜ[k, Polynomial.C] ym : V₁) :=
            (G_map_tmul (G.map ε₀) p' mid).trans
              (congrArg (fun t : U.obj V₀ => (p' ⊗ₜ[k, Polynomial.C] t : V₁)) hm)
          have hsum : tripleBoundary.hom x₀ =
              e₀.hom x₀ - e₁.hom x₀ + e₂.hom x₀ := by
            change ModuleCat.Hom.hom (e₀ - e₁ + e₂) x₀ = _
            simp only [ModuleCat.hom_add, ModuleCat.hom_sub, LinearMap.add_apply,
              LinearMap.sub_apply]
          have hcomp : u x₀ = outerFunctional.hom (tripleBoundary.hom x₀) :=
            ModuleCat.comp_apply tripleBoundary outerFunctional x₀
          have hv₀ : outerFunctional.hom (e₀.hom x₀) =
              (show K from evaluation (p' * q') * (r'.coeff 1 * coefficientValue m)) :=
            (congrArg outerFunctional.hom h₀).trans
              ((outerFunctional_tmul (p' * q') inner).trans
                (congrArg (fun v : k => evaluation (p' * q') * v) (innerDecoder_tmul r' m)))
          have hv₁ : outerFunctional.hom (e₁.hom x₀) =
              (show K from evaluation p' * ((q' * r').coeff 1 * coefficientValue m)) :=
            (congrArg outerFunctional.hom h₁).trans
              ((outerFunctional_tmul p' yz).trans
                (congrArg (fun v : k => evaluation p' * v) (innerDecoder_tmul (q' * r') m)))
          have hv₂ : outerFunctional.hom (e₂.hom x₀) =
              (show K from evaluation p' * (q'.coeff 1 * (evaluation r' * coefficientValue m))) :=
            (congrArg outerFunctional.hom h₂).trans
              ((outerFunctional_tmul p' ym).trans
                (congrArg (fun v : k => evaluation p' * v) (innerDecoder_tmul q' m')))
          refine hcomp.trans ((congrArg outerFunctional.hom hsum).trans ?_)
          rw [map_add, map_sub, hv₀, hv₁, hv₂]
          change evaluation (p' * q') * (r'.coeff 1 * coefficientValue m) -
              evaluation p' * ((q' * r').coeff 1 * coefficientValue m) +
              evaluation p' * (q'.coeff 1 * (evaluation r' * coefficientValue m)) = 0
          rw [map_mul, Polynomial.mul_coeff_one, ← evaluation_coeff_zero q',
            ← evaluation_coeff_zero r']
          ring
        | add y z hy hz =>
          let y' : U.obj V₀ := y
          let z' : U.obj V₀ := z
          let q₀ : U.obj Z := q'
          let p₀ : U.obj Z := p'
          let y₁ : U.obj V₁ := q' ⊗ₜ[k, Polynomial.C] y'
          let z₁ : U.obj V₁ := q' ⊗ₜ[k, Polynomial.C] z'
          let a₁ : V₂ := p' ⊗ₜ[k, Polynomial.C] y₁
          let b₁ : V₂ := p' ⊗ₜ[k, Polynomial.C] z₁
          have hq : (q' ⊗ₜ[k, Polynomial.C] (y' + z') : U.obj V₁) = y₁ + z₁ :=
            TensorProduct.tmul_add q₀ y' z'
          have hp : (p' ⊗ₜ[k, Polynomial.C] (y₁ + z₁) : V₂) = a₁ + b₁ :=
            TensorProduct.tmul_add p₀ y₁ z₁
          have h := (congrArg (fun t : U.obj V₁ => (p' ⊗ₜ[k, Polynomial.C] t : V₂)) hq).trans hp
          have hy' : u a₁ = 0 := hy
          have hz' : u b₁ = 0 := hz
          change u (p' ⊗ₜ[k, Polynomial.C] (q' ⊗ₜ[k, Polynomial.C] (y' + z'))) = 0
          exact (congrArg u h).trans ((u.map_add a₁ b₁).trans
            ((congrArg₂ (fun x y : K => x + y) hy' hz').trans (zero_add 0)))
      | add y z hy hz =>
        let y' : U.obj V₁ := y
        let z' : U.obj V₁ := z
        let p₀ : U.obj Z := p'
        let a₁ : V₂ := p' ⊗ₜ[k, Polynomial.C] y'
        let b₁ : V₂ := p' ⊗ₜ[k, Polynomial.C] z'
        have hp : (p' ⊗ₜ[k, Polynomial.C] (y' + z') : V₂) = a₁ + b₁ :=
          TensorProduct.tmul_add p₀ y' z'
        have hy' : u a₁ = 0 := hy
        have hz' : u b₁ = 0 := hz
        change u (p' ⊗ₜ[k, Polynomial.C] (y' + z')) = 0
        exact (congrArg u hp).trans ((u.map_add a₁ b₁).trans
          ((congrArg₂ (fun x y : K => x + y) hy' hz').trans (zero_add 0)))
    | add y z hy hz =>
      let y' : V₂ := y
      let z' : V₂ := z
      change u (y' + z') = 0
      have hy' : u y' = 0 := hy
      have hz' : u z' = 0 := hz
      exact (u.map_add y' z').trans
        ((congrArg₂ (fun x y : K => x + y) hy' hz').trans (zero_add 0))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hz : f.hom x = 0 := vanish x
  exact hz.trans (by simp only [ModuleCat.hom_zero, LinearMap.zero_apply])

end NormalizedBarScalarSquareTests

end
