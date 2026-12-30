/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith

/-!
# Euler's identity on the positive orthant

A function positively homogeneous of real degree `r` on the open positive orthant satisfies
Euler's identity `∑ i, x i * ∂ᵢ f x = r * f x` at every point of the closed orthant (all
coordinates nonnegative) where it is differentiable.

## i. Overview

`IsHomogeneousOnPosOrthant r f` asks `f (t • x) = t ^ r * f x` only for `x` with positive
coordinates and `t > 0`, the domain of Cobb–Douglas and CES functions. At a point `x` with
nonnegative coordinates, the path `s ↦ (1 + s) • (x + s • 1)` lies in the open orthant for
`s > 0`, so `f` along it equals `(1 + s) ^ r * f (x + s • 1)` on `[0, ∞)`; comparing the two
one-sided derivatives at `s = 0` gives `L x = r * f x`. `MetaMathlibExt.IsHomogeneousDegreeOne` in
`MathlibExt.Analysis.Calculus.HomogeneousEuler` is the degree-one case on the whole space.

## ii. Main results

* `MetaMathlibExt.IsHomogeneousOnPosOrthant.hasFDerivAt_apply_self`: `L x = r * f x`.
* `MetaMathlibExt.IsHomogeneousOnPosOrthant.sum_mul_fderiv_single`: the coordinate form.

## iii. References

* C. P. Simon and L. Blume, *Mathematics for Economists*, Theorem 20.4. Their statement, at
  points of the open positive orthant, is the special case of all coordinates positive.
-/

@[expose] public section

namespace MetaMathlibExt

/-- `f` is positively homogeneous of degree `r` on the open positive orthant: for every `x` with
all coordinates positive and every `t > 0`, `f (t • x) = t ^ r * f x` (real power). Nothing is
assumed outside the orthant. -/
def IsHomogeneousOnPosOrthant {ι : Type*} (r : ℝ) (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ x : ι → ℝ, (∀ i, 0 < x i) → ∀ t : ℝ, 0 < t → f (t • x) = t ^ r * f x

/-- **Euler's identity, coordinate-free.** If `f` is homogeneous of degree `r` on the positive
orthant and has derivative `L` at a point `x` of the closed orthant (every `x i ≥ 0`), then
`L x = r * f x`. -/
theorem IsHomogeneousOnPosOrthant.hasFDerivAt_apply_self {ι : Type*} [Fintype ι] {r : ℝ}
    {f : (ι → ℝ) → ℝ} (hf : IsHomogeneousOnPosOrthant r f) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {L : (ι → ℝ) →L[ℝ] ℝ} (hL : HasFDerivAt f L x) : L x = r * f x := by
  set c : ι → ℝ := fun _ => 1
  have h2 : HasDerivAt (fun s : ℝ => x + s • c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const c).const_add x
  have hγ : HasDerivAt (fun s : ℝ => (1 + s) • (x + s • c)) (x + c) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 0 := (hasDerivAt_id 0).const_add 1
    convert h1.smul h2 using 1
    simp [add_comm]
  have hLHS : HasDerivAt (fun s : ℝ => f ((1 + s) • (x + s • c))) (L (x + c)) 0 :=
    hL.comp_hasDerivAt_of_eq 0 hγ (by simp)
  have hw : HasDerivAt (fun t : ℝ => t ^ r) r 1 := by
    have h := Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := r) (Or.inl one_ne_zero)
    rwa [Real.one_rpow, mul_one] at h
  have hw' : HasDerivAt (fun s : ℝ => (1 + s) ^ r) r 0 := by
    have h := hw.comp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add 1) (by simp)
    rw [mul_one] at h
    exact h
  have hseg : HasDerivAt (fun s : ℝ => f (x + s • c)) (L c) 0 :=
    hL.comp_hasDerivAt_of_eq 0 h2 (by simp)
  have hRHS : HasDerivAt (fun s : ℝ => (1 + s) ^ r * f (x + s • c)) (r * f x + L c) 0 := by
    convert hw'.mul hseg using 1
    simp
  have heq : ∀ s ∈ Set.Ici (0 : ℝ),
      f ((1 + s) • (x + s • c)) = (1 + s) ^ r * f (x + s • c) := by
    intro s hs
    rcases (Set.mem_Ici.mp hs).eq_or_lt with h | h
    · subst h; simp
    · exact hf _ (fun i => by change 0 < x i + s * 1; linarith [hx i]) _ (by linarith)
  have hA := hLHS.hasDerivWithinAt (s := Set.Ici 0)
  have hB := (hRHS.hasDerivWithinAt (s := Set.Ici 0)).congr heq (heq 0 Set.self_mem_Ici)
  have huniq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hA hB
  rw [map_add] at huniq
  linarith

/-- **Euler's identity in coordinates.** If `f` is homogeneous of degree `r` on the positive
orthant and differentiable at a point `x` of the closed orthant (every `x i ≥ 0`), then
`∑ i, x i * ∂ᵢ f x = r * f x`, where `∂ᵢ f x = fderiv ℝ f x (Pi.single i 1)` is the `i`-th
partial derivative. -/
theorem IsHomogeneousOnPosOrthant.sum_mul_fderiv_single {ι : Type*} [Fintype ι]
    [DecidableEq ι] {r : ℝ} {f : (ι → ℝ) → ℝ} (hf : IsHomogeneousOnPosOrthant r f)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hd : DifferentiableAt ℝ f x) :
    ∑ i, x i * fderiv ℝ f x (Pi.single i 1) = r * f x := by
  calc ∑ i, x i * fderiv ℝ f x (Pi.single i 1)
      = fderiv ℝ f x (∑ i, x i • Pi.single i (1 : ℝ)) := by
        simp only [map_sum, map_smul, smul_eq_mul]
    _ = r * f x := by rw [← pi_eq_sum_univ' x, hf.hasFDerivAt_apply_self hx hd.hasFDerivAt]

end MetaMathlibExt
