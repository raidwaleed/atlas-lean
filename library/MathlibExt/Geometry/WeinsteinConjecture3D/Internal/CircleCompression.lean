/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleMinMaxDirection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-!
# Compression of parameter sets

An equivariant vector without zeros gives a bounded number of coordinates recording the
circle action without identifying points of the original parameter set.
-/

@[expose] public section

open Metric Set Module

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {k K N : ℕ} {P : Set (U × EuclideanSpace ℂ (Fin K))}

omit [FiniteDimensional ℝ U] in
private lemma coordDiff (j : Fin K) :
    Differentiable ℝ (fun q : U × EuclideanSpace ℂ (Fin K) => q.2 j) := by
  let A : EuclideanSpace ℂ (Fin K) →L[ℂ] ℂ := EuclideanSpace.proj j
  change Differentiable ℝ ((A.restrictScalars ℝ) ∘ Prod.snd :
    U × EuclideanSpace ℂ (Fin K) → ℂ)
  exact (A.restrictScalars ℝ).differentiable.comp differentiable_snd

omit [FiniteDimensional ℝ U] in
/- A parameter set of Hausdorff dimension less than `2 N` whose second component never
vanishes admits a differentiable equivariant map to the unit sphere in `ℂᴺ`. -/
private theorem exists_unit_tag (hd : dimH P < ((2 * N : ℕ) : ENNReal))
    (hs : ∀ q ∈ P, q.2 ≠ 0) :
    ∃ A : U × EuclideanSpace ℂ (Fin K) → EuclideanSpace ℂ (Fin N), DifferentiableOn ℝ A P ∧
      (∀ q ∈ P, ‖A q‖ = 1) ∧ ∀ q, ∀ z : ℂ, ‖z‖ = 1 → A (phaseMul z q) = z • A q := by
  have aux (J : Finset (Fin K)) :
      ∃ A : U × EuclideanSpace ℂ (Fin K) → EuclideanSpace ℂ (Fin N), Differentiable ℝ A ∧
        (∀ q, ∀ z : ℂ, ‖z‖ = 1 → A (phaseMul z q) = z • A q) ∧
        ∀ q ∈ P, A q = 0 → ∀ i ∈ J, q.2 i = 0 := by
    induction J using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, differentiable_const _, by simp, by simp⟩
    | @insert i J _ ih =>
      obtain ⟨A, hA, he, hzero⟩ := ih
      let S := {q ∈ P | q.2 i ≠ 0}
      let F := fun q : U × EuclideanSpace ℂ (Fin K) => (q.2 i)⁻¹ • A q
      have hn : ∀ q ∈ S, q.2 i ≠ 0 := fun _ h => h.2
      have hc : DifferentiableOn ℝ (fun q : U × EuclideanSpace ℂ (Fin K) => q.2 i) S :=
        (coordDiff i).differentiableOn
      have hf : DifferentiableOn ℝ F S := (hc.inv hn).smul hA.differentiableOn
      have hs' : dimH S < finrank ℝ (EuclideanSpace ℂ (Fin N)) := by
        rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
        exact (dimH_mono (show S ⊆ P from fun _ h => h.1)).trans_lt hd
      obtain ⟨b, hb⟩ := (hf.dense_compl_image_of_dimH_lt_finrank hs').nonempty
      have ht : Differentiable ℝ (fun q : U × EuclideanSpace ℂ (Fin K) => q.2 i • b) :=
        (coordDiff (U := U) i).smul (differentiable_const b)
      refine ⟨fun q => A q - (q.2 i) • b, hA.sub ht, ?_, ?_⟩
      · intro q z hz
        simp only [he q z hz, show (phaseMul z q).2 i = z * q.2 i from rfl,
          mul_smul, smul_sub]
      · intro q hq h
        have ha : A q = (q.2 i) • b := sub_eq_zero.mp h
        have hi : q.2 i = 0 := by
          by_contra hn
          exact hb ⟨q, ⟨hq, hn⟩, by unfold F; rw [ha, inv_smul_smul₀ hn]⟩
        rw [hi, zero_smul] at ha
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi
        · exact hzero q hq ha j hj
  obtain ⟨A, hA, he, hz⟩ := aux Finset.univ
  have hn (q) (hq : q ∈ P) : A q ≠ 0 := by
    intro h
    exact hs q hq (PiLp.ext fun i => hz _ hq h i (Finset.mem_univ _))
  refine ⟨fun q => ‖A q‖⁻¹ • A q, ?_, fun q hq => norm_smul_inv_norm (𝕜 := ℝ) (hn q hq), ?_⟩
  · have hm : ∀ q ∈ P, ‖A q‖ ≠ 0 := fun q hq => norm_ne_zero_iff.mpr (hn q hq)
    exact ((hA.differentiableOn.norm ℂ hn).inv hm).smul hA.differentiableOn
  · intro q z hz
    simp only [he q z hz, norm_smul, hz, one_mul]
    exact smul_comm _ _ _

omit [FiniteDimensional ℝ U] in
/- Add an equivariant unit vector of `N` coordinates to a parameter set of Hausdorff dimension less
than `2 N` whose second component never vanishes. The map is differentiable on the set, retains the
original coordinates and has a continuous left inverse. Only the new coordinates must have total
squared norm one. -/
theorem exists_tagged_graph (hd : dimH P < ((2 * N : ℕ) : ENNReal))
    (hs : ∀ q ∈ P, q.2 ≠ 0) :
    ∃ (A : U × EuclideanSpace ℂ (Fin K) → U × EuclideanSpace ℂ (Fin (N + K)))
      (B : U × EuclideanSpace ℂ (Fin (N + K)) → U × EuclideanSpace ℂ (Fin K)),
      DifferentiableOn ℝ A P ∧ Continuous B ∧ (∀ q, B (A q) = q) ∧ (∀ q, (A q).1 = q.1) ∧
      (∀ q, ∀ z : ℂ, ‖z‖ = 1 → A (phaseMul z q) = phaseMul z (A q)) ∧
      ∀ q ∈ P, ‖(WithLp.toLp 2 fun i : Fin N => (A q).2 (Fin.castAdd K i) :
        EuclideanSpace ℂ (Fin N))‖ = 1 := by
  obtain ⟨L, hL, hu, he⟩ := exists_unit_tag hd hs
  let join : (EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin K)) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin (N + K)) :=
    { toFun := fun p => WithLp.toLp 2 (Fin.append p.1.ofLp p.2.ofLp)
      map_add' := by
        intro x y
        apply PiLp.ext
        intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
      map_smul' := by
        intro z x
        apply PiLp.ext
        intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp }
  let A := fun q : U × EuclideanSpace ℂ (Fin K) => (q.1, join (L q, q.2))
  let B := fun p : U × EuclideanSpace ℂ (Fin (N + K)) =>
    (p.1, (WithLp.toLp 2 fun j : Fin K => p.2 (Fin.natAdd N j) : EuclideanSpace ℂ (Fin K)))
  have hD : DifferentiableOn ℝ A P := by
    have hj := (join.toContinuousLinearMap.restrictScalars ℝ).differentiable
    exact differentiableOn_fst.prodMk (hj.comp_differentiableOn (hL.prodMk differentiableOn_snd))
  refine ⟨A, B, hD, by unfold B; fun_prop, ?_, fun q => rfl, ?_, ?_⟩
  · intro q
    exact Prod.ext rfl (PiLp.ext fun i => by simp [A, B, join])
  · intro q z hz
    refine Prod.ext rfl ?_
    change join (L (phaseMul z q), z • q.2) = z • join (L q, q.2)
    rw [he _ _ hz]
    exact map_smul join z (L q, q.2)
  · intro q hq
    convert hu q hq using 1
    congr 1
    exact PiLp.ext fun i => by simp [A, join]

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
