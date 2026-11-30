/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.NormalizedBarScalarSquareCoefficients

/-!
# Degree-one homology of the scalar-extension bar complex

The signed tensor boundary and its decoder give the raw cycle, its class and its doubled value.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped TensorProduct ChangeOfRings Simplicial

namespace NormalizedBarScalarSquareTests

open scoped NormalizedBarScalarSquareTests

private theorem mapped_tripleBoundary_detector : F.map tripleBoundary ≫ rawDecoder = 0 := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  have hn := ConcreteCategory.congr_hom (cEval.unit_naturality tripleBoundary) x
  change (cEval.unit.app V₁).hom (tripleBoundary.hom x) =
    (F.map tripleBoundary).hom ((1 : k) ⊗ₜ[R, evaluation] x) at hn
  change rawDecoder.hom ((F.map tripleBoundary).hom ((1 : k) ⊗ₜ[R, evaluation] x)) = 0
  rw [← hn, rawDecoder_outerUnit]
  exact ConcreteCategory.congr_hom tripleBoundary_functional x

public abbrev sourceSimplicial : SimplicialObject D := P.left ⋙ F
public abbrev A : ChainComplex D ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex D).obj sourceSimplicial

public theorem bar_d₁ :
    A.d 1 0 = (F.map (a.counit.app V₀) : A.X 1 ⟶ A.X 0) -
      (F.map (G.map (a.counit.app M)) : A.X 1 ⟶ A.X 0) := by
  change (AlternatingFaceMapComplex.obj sourceSimplicial).d (0 + 1) 0 = _
  rw [AlternatingFaceMapComplex.obj_d_eq]
  have h₀ : sourceSimplicial.δ (0 : Fin 2) = F.map (a.counit.app V₀) := by
    change F.map ((Comonad.resolutionBar G M).map (SimplexCategory.δ (0 : Fin 2)).op) = _
    rw [Comonad.resolutionBar_map_δ_op]
    rfl
  have h₁ : sourceSimplicial.δ (1 : Fin 2) = F.map (G.map (a.counit.app M)) := by
    change F.map ((Comonad.resolutionBar G M).map (SimplexCategory.δ (1 : Fin 2)).op) = _
    rw [Comonad.resolutionBar_map_δ_op]
    rfl
  rw [Fin.sum_univ_two, h₀, h₁]
  let f₀ : A.X 1 ⟶ A.X 0 := F.map (a.counit.app V₀)
  let f₁ : A.X 1 ⟶ A.X 0 := F.map (G.map (a.counit.app M))
  change (1 : ℤ) • f₀ + (-1 : ℤ) • f₁ = f₀ - f₁
  simp only [one_zsmul, neg_one_zsmul, sub_eq_add_neg]

private theorem bar_d₂ : A.d 2 1 = F.map tripleBoundary := by
  change (AlternatingFaceMapComplex.obj sourceSimplicial).d (1 + 1) 1 = _
  rw [AlternatingFaceMapComplex.obj_d_eq]
  have h₀ : sourceSimplicial.δ (0 : Fin 3) = F.map (a.counit.app V₁) := by
    change F.map ((Comonad.resolutionBar G M).map (SimplexCategory.δ (0 : Fin 3)).op) = _
    rw [Comonad.resolutionBar_map_δ_op]
    rfl
  have h₁ : sourceSimplicial.δ (1 : Fin 3) = F.map (G.map (a.counit.app V₀)) := by
    change F.map ((Comonad.resolutionBar G M).map (SimplexCategory.δ (1 : Fin 3)).op) = _
    rw [Comonad.resolutionBar_map_δ_op]
    rfl
  have h₂ : sourceSimplicial.δ (2 : Fin 3) = F.map (G.map (G.map (a.counit.app M))) := by
    change F.map ((Comonad.resolutionBar G M).map (SimplexCategory.δ (2 : Fin 3)).op) = _
    rw [Comonad.resolutionBar_map_δ_op]
    rfl
  rw [Fin.sum_univ_three, h₀, h₁, h₂]
  let f₀ : V₂ ⟶ V₁ := a.counit.app V₁
  let f₁ : V₂ ⟶ V₁ := G.map (a.counit.app V₀)
  let f₂ : V₂ ⟶ V₁ := G.map (G.map (a.counit.app M))
  let d₀ : F.obj V₂ ⟶ F.obj V₁ := F.map f₀
  let d₁ : F.obj V₂ ⟶ F.obj V₁ := F.map f₁
  let d₂ : F.obj V₂ ⟶ F.obj V₁ := F.map f₂
  change (1 : ℤ) • d₀ + (-1 : ℤ) • d₁ + ((-1 : ℤ) ^ 2) • d₂ =
    F.map (f₀ - f₁ + f₂)
  have hsign : (-1 : ℤ) ^ 2 = 1 := by decide
  have hadd : F.map (f₀ - f₁ + f₂) = F.map (f₀ - f₁) + d₂ := by
    change F.map ((f₀ - f₁) + f₂) = F.map (f₀ - f₁) + F.map f₂
    rw [Functor.map_add]
  have hsub : F.map (f₀ - f₁) = d₀ - d₁ := F.map_sub
  have h : F.map (f₀ - f₁ + f₂) = d₀ - d₁ + d₂ :=
    hadd.trans (congrArg (fun f : F.obj V₂ ⟶ F.obj V₁ => f + d₂) hsub)
  exact (by simp only [hsign, one_zsmul, neg_one_zsmul, sub_eq_add_neg] :
      (1 : ℤ) • d₀ + (-1 : ℤ) • d₁ + ((-1 : ℤ) ^ 2) • d₂ = d₀ - d₁ + d₂).trans h.symm

private theorem rawX₁_cycle : (A.d 1 0).hom rawX₁ = 0 := by
  let f : A.X 1 ⟶ A.X 0 := F.map (a.counit.app V₀)
  let g : A.X 1 ⟶ A.X 0 := F.map (G.map (a.counit.app M))
  let x : A.X 1 := rawX₁
  have hd : A.d 1 0 = f - g := bar_d₁
  have hf : f.hom x = 0 := mapped_face₀_X
  have hg : g.hom x = 0 := mapped_face₁_X
  change (A.d 1 0).hom x = 0
  exact (congrArg (fun h : A.X 1 ⟶ A.X 0 => h.hom x) hd).trans
    (by simp only [ModuleCat.hom_sub, LinearMap.sub_apply, hf, hg, sub_self])

public theorem bar_boundary_decoder : A.d 2 1 ≫ rawDecoder = 0 := by
  rw [bar_d₂]
  exact mapped_tripleBoundary_detector

@[expose] public def rawCyclePoint : ModuleCat.of k k ⟶ A.X 1 := by
  letI : Module k (A.X 1) := (A.X 1).isModule
  let x : A.X 1 := rawX₁
  let f : k →ₗ[k] A.X 1 :=
    { toFun c := c • x
      map_add' c d := add_smul c d x
      map_smul' c d := mul_smul c d x }
  exact ConcreteCategory.ofHom (C := D) (X := ModuleCat.of k k) (Y := A.X 1) f

public theorem rawCyclePoint_d : rawCyclePoint ≫ A.d 1 0 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  let x : A.X 1 := rawX₁
  let r : k := c
  let d : A.X 1 ⟶ A.X 0 := A.d 1 0
  have hcomp : ModuleCat.Hom.hom (rawCyclePoint ≫ d) c = d.hom (rawCyclePoint.hom c) :=
    ModuleCat.comp_apply rawCyclePoint d c
  have hpoint : rawCyclePoint.hom c = r • x := rfl
  have hx : d.hom x = 0 := rawX₁_cycle
  have hzero : (0 : ModuleCat.of k k ⟶ A.X 0).hom c = 0 := by
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
  have h := (d.hom.map_smul r x).trans
    ((congrArg (fun y : A.X 0 => r • y) hx).trans (smul_zero _))
  exact hcomp.trans ((congrArg d.hom hpoint).trans (h.trans hzero.symm))

@[expose] public def classPoint : ModuleCat.of k k ⟶ A.homology 1 :=
  A.liftCycles rawCyclePoint 0 (by norm_num) rawCyclePoint_d ≫ A.homologyπ 1

@[expose] public def classX : A.homology 1 := classPoint.hom (1 : k)

@[expose] public def classTwoX : A.homology 1 := classPoint.hom (2 : k)

public theorem cycles_boundary_detector :
    (A.sc 1).toCycles ≫ (A.sc 1).iCycles ≫ rawDecoder = 0 := by
  let S := A.sc 1
  let d : S.X₂ ⟶ ModuleCat.of k k := rawDecoder
  change S.toCycles ≫ (S.iCycles ≫ d) = 0
  have hi : S.toCycles ≫ S.iCycles = S.f := ShortComplex.toCycles_i (S := S)
  have h : S.f ≫ d = 0 := by
    have hp : (ComplexShape.down ℕ).prev 1 = (2 : ℕ) :=
      ComplexShape.prev_eq' (ComplexShape.down ℕ) (show (ComplexShape.down ℕ).Rel 2 1 from by decide)
    change A.d ((ComplexShape.down ℕ).prev 1) 1 ≫ rawDecoder = 0
    rw [hp]
    exact bar_boundary_decoder
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f : S.X₁ ⟶ S.X₂ => f ≫ d) hi).trans h)

@[expose] public def homologyDecoder : A.homology 1 ⟶ ModuleCat.of k k :=
  (A.sc 1).descHomology ((A.sc 1).iCycles ≫ rawDecoder) cycles_boundary_detector

private theorem classPoint_decoder : classPoint ≫ homologyDecoder = rawCyclePoint ≫ rawDecoder := by
  let S := A.sc 1
  let d : S.X₂ ⟶ ModuleCat.of k k := rawDecoder
  let w : S.cycles ⟶ ModuleCat.of k k := S.iCycles ≫ d
  let x : ModuleCat.of k k ⟶ S.cycles := A.liftCycles rawCyclePoint 0 (by norm_num) rawCyclePoint_d
  have hw : S.toCycles ≫ w = 0 := cycles_boundary_detector
  have hπ : S.homologyπ ≫ S.descHomology w hw = w :=
    ShortComplex.π_descHomology (S := S) w hw
  have hi : x ≫ S.iCycles = rawCyclePoint :=
    HomologicalComplex.liftCycles_i (K := A) rawCyclePoint 0 (by norm_num) rawCyclePoint_d
  change (x ≫ S.homologyπ) ≫ S.descHomology w hw = rawCyclePoint ≫ d
  calc
    _ = x ≫ (S.homologyπ ≫ S.descHomology w hw) := Category.assoc _ _ _
    _ = x ≫ w := congrArg (fun f : S.cycles ⟶ ModuleCat.of k k => x ≫ f) hπ
    _ = (x ≫ S.iCycles) ≫ d := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun f : ModuleCat.of k k ⟶ S.X₂ => f ≫ d) hi

private theorem classPoint_evaluation (c : k) :
    homologyDecoder.hom (classPoint.hom c) = c := by
  let d : A.X 1 ⟶ ModuleCat.of k k := rawDecoder
  let x : A.X 1 := rawX₁
  have h₀ : ModuleCat.Hom.hom (classPoint ≫ homologyDecoder) c =
      homologyDecoder.hom (classPoint.hom c) := ModuleCat.comp_apply classPoint homologyDecoder c
  have h : classPoint ≫ homologyDecoder = rawCyclePoint ≫ d := classPoint_decoder
  have h₁ := congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k => f.hom c) h
  have h₂ : ModuleCat.Hom.hom (rawCyclePoint ≫ d) c = d.hom (rawCyclePoint.hom c) :=
    ModuleCat.comp_apply rawCyclePoint d c
  have h₃ : rawCyclePoint.hom c = c • x := rfl
  have hx : d.hom x = (1 : k) := rawDecoder_X
  calc
    _ = ModuleCat.Hom.hom (classPoint ≫ homologyDecoder) c := h₀.symm
    _ = ModuleCat.Hom.hom (rawCyclePoint ≫ d) c := h₁
    _ = d.hom (rawCyclePoint.hom c) := h₂
    _ = d.hom (c • x) := congrArg d.hom h₃
    _ = c • d.hom x := d.hom.map_smul c x
    _ = c := (congrArg (fun z : k => c • z) hx).trans (by rw [smul_eq_mul, mul_one])

public theorem classX_value : homologyDecoder.hom classX = 1 :=
  classPoint_evaluation (1 : k)

public theorem classTwoX_value : homologyDecoder.hom classTwoX = 2 :=
  classPoint_evaluation (2 : k)

public theorem classX_nonzero : classX ≠ 0 := by
  intro h
  have hd := classX_value
  rw [h, map_zero] at hd
  exact zero_ne_one hd

@[expose] public def twiceM : M ⟶ M := 𝟙 M + 𝟙 M

@[expose] public def twiceBar : sourceSimplicial ⟶ sourceSimplicial :=
  Functor.whiskerRight (Comonad.resolutionHom G twiceM).left F

@[expose] public def twiceA : A ⟶ A := (alternatingFaceMapComplex D).map twiceBar

private theorem power_additive (n : ℕ) : (Comonad.comonadPow G n).Additive := by
  induction n with
  | zero => infer_instance
  | succ n ih =>
    letI : (Comonad.comonadPow G n).Additive := ih
    infer_instance

public theorem twiceA_f (n : ℕ) : twiceA.f n = 𝟙 (A.X n) + 𝟙 (A.X n) := by
  change F.map ((Comonad.resolutionHom G twiceM).left.app (op ⦋n⦌)) = _
  rw [Comonad.resolutionHom_left_app]
  let Pn : C ⥤ C := Comonad.comonadPow G (n + 1)
  have hPn : Pn.Additive := power_additive (n + 1)
  let i : Pn.obj M ⟶ Pn.obj M := 𝟙 (Pn.obj M)
  have h₀ : Pn.map twiceM = Pn.map (𝟙 M) + Pn.map (𝟙 M) := by
    change Pn.map ((𝟙 M : M ⟶ M) + 𝟙 M) = Pn.map (𝟙 M) + Pn.map (𝟙 M)
    exact @Functor.Additive.map_add C C _ _ _ _ Pn hPn M M (𝟙 M) (𝟙 M)
  have hi : Pn.map (𝟙 M) = i := Pn.map_id M
  have h₁ : Pn.map twiceM = i + i :=
    h₀.trans (congrArg₂ (fun f g : Pn.obj M ⟶ Pn.obj M => f + g) hi hi)
  have h₂ : F.map (i + i) = F.map i + F.map i := F.map_add
  have hf : F.map i = 𝟙 (A.X n) := F.map_id (Pn.obj M)
  change F.map (Pn.map twiceM) = _
  exact (congrArg F.map h₁).trans (h₂.trans
    (congrArg₂ (fun f g : A.X n ⟶ A.X n => f + g) hf hf))

private theorem twiceA_X : (twiceA.f 1).hom rawX₁ = (2 : k) • rawX₁ := by
  rw [twiceA_f]
  change rawX₁ + rawX₁ = (2 : k) • rawX₁
  exact (two_smul k rawX₁).symm

private theorem classPoint_twice :
    classPoint ≫ HomologicalComplex.homologyMap twiceA 1 =
      classPoint + classPoint := by
  unfold classPoint
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap]
  have hp : rawCyclePoint ≫ twiceA.f 1 = rawCyclePoint + rawCyclePoint := by
    rw [twiceA_f, Preadditive.comp_add, Category.comp_id]
  let z : ModuleCat.of k k ⟶ A.cycles 1 :=
    A.liftCycles rawCyclePoint 0 (by norm_num) rawCyclePoint_d
  have hz : (rawCyclePoint ≫ twiceA.f 1) ≫ A.d 1 0 = 0 := by
    rw [hp, Preadditive.add_comp, rawCyclePoint_d, zero_add]
  let t : ModuleCat.of k k ⟶ A.cycles 1 :=
    A.liftCycles (rawCyclePoint ≫ twiceA.f 1) 0 (by norm_num) hz
  have h₀ : t ≫ A.iCycles 1 = rawCyclePoint ≫ twiceA.f 1 :=
    HomologicalComplex.liftCycles_i (K := A) (rawCyclePoint ≫ twiceA.f 1) 0 (by norm_num) hz
  have h₁ : z ≫ A.iCycles 1 = rawCyclePoint :=
    HomologicalComplex.liftCycles_i (K := A) rawCyclePoint 0 (by norm_num) rawCyclePoint_d
  let i : A.cycles 1 ⟶ A.X 1 := A.iCycles 1
  have hadd : (z + z) ≫ i = z ≫ i + z ≫ i := by rw [Preadditive.add_comp]
  have hsum : t = z + z := by
    apply (cancel_mono (A.iCycles 1)).1
    change t ≫ i = (z + z) ≫ i
    exact h₀.trans (hp.trans
      ((congrArg₂ (fun f g : ModuleCat.of k k ⟶ A.X 1 => f + g) h₁.symm h₁.symm).trans hadd.symm))
  let π : A.cycles 1 ⟶ A.homology 1 := A.homologyπ 1
  have hπ : (z + z) ≫ π = z ≫ π + z ≫ π := by rw [Preadditive.add_comp]
  change t ≫ π = z ≫ π + z ≫ π
  exact (congrArg (fun f : ModuleCat.of k k ⟶ A.cycles 1 => f ≫ π) hsum).trans hπ

public theorem twice_classX_value :
    homologyDecoder.hom ((HomologicalComplex.homologyMap twiceA 1).hom classX) = 2 := by
  have h := ConcreteCategory.congr_hom classPoint_twice (1 : k)
  change (HomologicalComplex.homologyMap twiceA 1).hom classX = classX + classX at h
  rw [h, map_add, classX_value]
  rfl

end NormalizedBarScalarSquareTests

end
