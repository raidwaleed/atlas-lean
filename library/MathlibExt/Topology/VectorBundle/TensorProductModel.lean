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

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Continuous tensor actions in finite dimensional model coordinates

The algebraic tensor product has no norm assumption.  Its fixed finite
normed coordinate model carries the continuous tensor action of the two
operator spaces, obtained from the proved bilinear tensor-map action.
-/

@[expose] public section

noncomputable section

open Set Topology
open scoped TensorProduct

namespace Bundle.TensorBundle

section ModelMap

variable {𝕜 F₁ F₂ F₁' F₂' G G' : Type*}
  [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [NormedAddCommGroup F₁'] [NormedSpace 𝕜 F₁']
  [NormedAddCommGroup F₂'] [NormedSpace 𝕜 F₂']
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  [NormedAddCommGroup G'] [NormedSpace 𝕜 G']
  (q : F₁ ⊗[𝕜] F₂ ≃ₗ[𝕜] G) (q' : F₁' ⊗[𝕜] F₂' ≃ₗ[𝕜] G')

/-- Tensoring two operators, in fixed finite dimensional coordinates. -/
def modelMap (f : F₁ →L[𝕜] F₁') (g : F₂ →L[𝕜] F₂') : G →L[𝕜] G' :=
  (q'.toLinearMap.comp
    ((TensorProduct.map f.toLinearMap g.toLinearMap).comp q.symm.toLinearMap)).toContinuousLinearMap

/-- The model map evaluates by changing to tensor coordinates, applying the tensor map,
and changing back. -/
@[simp]
theorem modelMap_apply (f : F₁ →L[𝕜] F₁') (g : F₂ →L[𝕜] F₂') (v : G) :
    modelMap q q' f g v =
      q' (TensorProduct.map f.toLinearMap g.toLinearMap (q.symm v)) := rfl

/-- The model map takes a simple tensor to the simple tensor of the two images. -/
theorem modelMap_tmul (f : F₁ →L[𝕜] F₁') (g : F₂ →L[𝕜] F₂') (v : F₁) (w : F₂) :
    modelMap q q' f g (q (v ⊗ₜ[𝕜] w)) = q' (f v ⊗ₜ[𝕜] g w) := by
  rw [modelMap_apply, q.symm_apply_apply, TensorProduct.map_tmul]
  rfl

/-- The coordinate tensor action is bilinear in the two input operators. -/
def modelMapBilinear :
    (F₁ →L[𝕜] F₁') →ₗ[𝕜] (F₂ →L[𝕜] F₂') →ₗ[𝕜] G →L[𝕜] G' where
  toFun f :=
    { toFun := modelMap q q' f
      map_add' := fun g h => by
        ext v
        change q' (TensorProduct.map f.toLinearMap (g.toLinearMap + h.toLinearMap)
          (q.symm v)) = _
        rw [TensorProduct.map_add_right, LinearMap.add_apply, map_add]
        rfl
      map_smul' := fun c g => by
        ext v
        change q' (TensorProduct.map f.toLinearMap (c • g.toLinearMap)
          (q.symm v)) = _
        rw [TensorProduct.map_smul_right, LinearMap.smul_apply, map_smul]
        rfl }
  map_add' := fun f h => by
    ext g v
    change q' (TensorProduct.map (f.toLinearMap + h.toLinearMap) g.toLinearMap
      (q.symm v)) = _
    rw [TensorProduct.map_add_left, LinearMap.add_apply, map_add]
    rfl
  map_smul' := fun c f => by
    ext g v
    change q' (TensorProduct.map (c • f.toLinearMap) g.toLinearMap
      (q.symm v)) = _
    rw [TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul]
    rfl

variable [FiniteDimensional 𝕜 F₁] [FiniteDimensional 𝕜 F₂]
  [FiniteDimensional 𝕜 F₁'] [FiniteDimensional 𝕜 F₂']

/-- The bilinear coordinate tensor action is continuous in both operators. -/
def modelMapL :
    (F₁ →L[𝕜] F₁') →L[𝕜] (F₂ →L[𝕜] F₂') →L[𝕜] G →L[𝕜] G' :=
  let lift : ((F₂ →L[𝕜] F₂') →ₗ[𝕜] G →L[𝕜] G') →ₗ[𝕜]
      ((F₂ →L[𝕜] F₂') →L[𝕜] G →L[𝕜] G') :=
    LinearMap.toContinuousLinearMap.toLinearMap
  (lift.comp (modelMapBilinear q q')).toContinuousLinearMap

/-- Evaluating the continuous bilinear model map gives the coordinate tensor action. -/
@[simp]
theorem modelMapL_apply (f : F₁ →L[𝕜] F₁') (g : F₂ →L[𝕜] F₂') :
    modelMapL q q' f g = modelMap q q' f g := rfl

/-- On a set where both operator families are continuous, their tensor action in
fixed finite-dimensional coordinates is continuous. -/
theorem continuousOn_modelMap {M : Type*} [TopologicalSpace M] {s : Set M}
    {f : M → F₁ →L[𝕜] F₁'} {g : M → F₂ →L[𝕜] F₂'}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun b => modelMap q q' (f b) (g b)) s := by
  let J : ((F₁ →L[𝕜] F₁') × (F₂ →L[𝕜] F₂')) → (G →L[𝕜] G') :=
    fun p => modelMapL q q' p.1 p.2
  let P : M → ((F₁ →L[𝕜] F₁') × (F₂ →L[𝕜] F₂')) := fun b => (f b, g b)
  have hJoint : Continuous J :=
    ((modelMapL q q').continuous.comp continuous_fst).clm_apply continuous_snd
  have hPair : ContinuousOn P s := hf.prodMk hg
  have hComp : ContinuousOn (J ∘ P) s := hJoint.comp_continuousOn hPair
  have hEq : (fun b => modelMap q q' (f b) (g b)) = J ∘ P := by
    funext b
    exact (modelMapL_apply q q' (f b) (g b)).symm
  exact hComp.congr (fun b _ => congrFun hEq b)

end ModelMap

end Bundle.TensorBundle
