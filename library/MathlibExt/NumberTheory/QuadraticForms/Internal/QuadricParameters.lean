/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Rational parameters on a ternary quadric

Two successive reflections give a single parameter space even if the point minus the
chosen base point is isotropic in some of the completions.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Quadric

variable {K : Type*} [Field K] (T : Matrix (Fin 3) (Fin 3) ℤ)

/- Polar product after extending scalars. -/
def product (x y : Fin 3 → K) : K := x ⬝ᵥ (T.map fun z => (z : K)) *ᵥ y

/- Reflection in the orthogonal complement of a direction; the identity for a null direction. -/
def reflect (x u : Fin 3 → K) : Fin 3 → K :=
  x - (2 * product T u x / product T u u) • u

/- Apply two successive reflections to the given base point. -/
def param (x : Fin 3 → K) (r : Bool → Fin 3 → K) : Fin 3 → K :=
  reflect T (reflect T x (r false)) (r true)

variable {T}

private theorem symm (hs : T.IsSymm) (x y : Fin 3 → K) :
    product T x y = product T y x := by
  exact (hs.map (fun z => (z : K))).dotProduct_mulVec_comm

private theorem difference (hs : T.IsSymm) (x y : Fin 3 → K) :
    product T (x - y) (x - y) = product T x x - 2 * product T y x + product T y y := by
  have h := symm hs x y
  unfold product at h ⊢
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h]
  ring

private theorem reflect_value (hs : T.IsSymm) (x u : Fin 3 → K) :
    product T (reflect T x u) (reflect T x u) = product T x x := by
  by_cases hu : product T u u = 0
  · simp [reflect, hu]
  rw [reflect, difference hs]
  simp only [product, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
  unfold product at hu
  field_simp
  ring

/- The two-reflection parametrisation preserves the quadratic value. -/
theorem param_value (hs : T.IsSymm) (x : Fin 3 → K) (r : Bool → Fin 3 → K) :
    product T (param T x r) (param T x r) = product T x x := by
  rw [param, reflect_value hs, reflect_value hs]

private theorem reflect_diff (hs : T.IsSymm) {x y : Fin 3 → K}
    (h : product T y y = product T x x) (hu : product T (x - y) (x - y) ≠ 0) :
    reflect T x (x - y) = y := by
  have h1 : product T (x - y) x = product T x x - product T y x := sub_dotProduct ..
  have h2 : 2 * product T (x - y) x = product T (x - y) (x - y) := by
    rw [h1, difference hs, h]; ring
  rw [reflect, h2, div_self hu, one_smul, sub_sub_cancel]

/- Let `T` be symmetric over a field in which `2` is not zero. Suppose that the base point `x` has
nonzero value and is perpendicular to a vector of nonzero value. Then every point with the value of
`x` has parameters with nonzero denominators. -/
theorem exists_param (hs : T.IsSymm) (htwo : (2 : K) ≠ 0) {x c y : Fin 3 → K}
    (hx : product T x x ≠ 0) (hc : product T c c ≠ 0) (ho : product T c x = 0)
    (hy : product T y y = product T x x) :
    ∃ r : Bool → Fin 3 → K, (∀ b, product T (r b) (r b) ≠ 0) ∧ param T x r = y := by
  by_cases hn : product T (x - y) (x - y) = 0
  · have hnx : product T (-x) (-x) = product T x x := by
      simp only [product, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    have hny : product T y (-x) = - product T y x := by
      simp only [product, mulVec_neg, dotProduct_neg]
    have hu : product T (-x - y) (-x - y) ≠ 0 := by
      intro h
      rw [difference hs, hnx, hny, hy] at h
      rw [difference hs, hy] at hn
      apply mul_ne_zero htwo (mul_ne_zero htwo hx)
      linear_combination h + hn
    have hx' : reflect T x x = -x := by
      rw [reflect, mul_div_cancel_right₀ _ hx, two_smul, sub_add_eq_sub_sub, sub_self, zero_sub]
    refine ⟨fun b => if b then -x - y else x, ?_, ?_⟩
    · intro b; cases b
      · exact hx
      · exact hu
    · change reflect T (reflect T x x) (-x - y) = y
      rw [hx', reflect_diff hs (hy.trans hnx.symm) hu]
  · have hc' : reflect T x c = x := by simp [reflect, ho]
    refine ⟨fun b => if b then x - y else c, ?_, ?_⟩
    · intro b; cases b
      · exact hc
      · exact hn
    · change reflect T (reflect T x c) (x - y) = y
      rw [hc', reflect_diff hs hy hn]

variable {L : Type*} [Field L]

/- The polar product commutes with a field embedding. -/
theorem map_product (f : K →+* L) (x y : Fin 3 → K) :
    f (product T x y) = product T (f ∘ x) (f ∘ y) := by
  simp only [product, dotProduct, mulVec, map_sum, map_mul, Matrix.map_apply,
    Function.comp_apply, map_intCast]

private theorem map_reflect (f : K →+* L) (x u : Fin 3 → K) :
    f ∘ reflect T x u = reflect T (f ∘ x) (f ∘ u) := by
  ext i
  simp only [reflect, Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub,
    map_mul, map_div₀, map_ofNat, map_product]

/- The rational parameters commute with a field embedding. -/
theorem map_param (f : K →+* L) (x : Fin 3 → K) (r : Bool → Fin 3 → K) :
    f ∘ param T x r = param T (f ∘ x) (fun b => f ∘ r b) := by
  rw [param, param, map_reflect, map_reflect]

section Topology

variable {E : Type*} [NormedField E]

private theorem continuous_product {X : Type*} [TopologicalSpace X]
    {x y : X → Fin 3 → E} {a : X} (hx : ContinuousAt x a) (hy : ContinuousAt y a) :
    ContinuousAt (fun t => product T (x t) (y t)) a := by
  have h : Continuous (fun z : (Fin 3 → E) × (Fin 3 → E) => product T z.1 z.2) :=
    continuous_fst.dotProduct (continuous_const.matrix_mulVec continuous_snd)
  exact h.continuousAt.comp (hx.prodMk hy)

private theorem continuous_reflect {X : Type*} [TopologicalSpace X]
    {x u : X → Fin 3 → E} {a : X} (hx : ContinuousAt x a) (hu : ContinuousAt u a)
    (hne : product T (u a) (u a) ≠ 0) : ContinuousAt (fun t => reflect T (x t) (u t)) a := by
  have h := (continuousAt_const.mul (continuous_product (T := T) hu hx) :
    ContinuousAt (fun t => 2 * product T (u t) (x t)) a)
  exact hx.sub ((h.div (continuous_product hu hu) hne).smul hu)

/- The parametrisation is continuous whenever both directions have nonzero norm. -/
theorem continuousAt_param (x : Fin 3 → E) (r : Bool → Fin 3 → E)
    (hr : ∀ b, product T (r b) (r b) ≠ 0) : ContinuousAt (param T x) r := by
  have hc (b : Bool) : ContinuousAt (fun u : Bool → Fin 3 → E => u b) r :=
    (continuous_apply b).continuousAt
  exact continuous_reflect (continuous_reflect continuousAt_const (hc false) (hr false))
    (hc true) (hr true)

end Topology

end NumberTheory.QuadraticForms.Internal.Quadric
