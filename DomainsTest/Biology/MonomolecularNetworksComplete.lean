/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.MonomolecularNetworksComplete
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.NormNum

/-! # Tests for `Domains.Biology.MonomolecularNetworksComplete` -/

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.MonomolecularNetworksWanted

namespace DomainsTest.Biology.MonomolecularNetworksComplete

/-- Nonzero positive test for `eq_of_pos_nondegenerate_steadyState`: on the 1-species
monomolecular birth-death network `∅ → X` (rate `6`), `X → ∅` (rate `2`), the unique positive
nondegenerate steady state is `x () = 3`; any two positive steady states in the stoichiometric
subspace are equal. -/
example :
    let N : ReactionNetwork Unit (Fin 2) :=
      { src := ![fun _ => 0, fun _ => 1]
        prod := ![fun _ => 1, fun _ => 0] }
    let k : Fin 2 → ℝ := ![6, 2]
    let x : Unit → ℝ := fun _ => 3
    N.massActionField k x = 0 ∧
      ∀ y : Unit → ℝ, (∀ s, 0 < y s) → N.massActionField k y = 0 →
        N.stoichiometricSubspace.map (fderiv ℝ (N.massActionField k) y).toLinearMap =
          N.stoichiometricSubspace →
        x = y := by
  intro N k x
  have hfield : ∀ z : Unit → ℝ, N.massActionField k z = fun _ => 6 - 2 * z () := by
    intro z
    ext u
    cases u
    simp only [ReactionNetwork.massActionField, Fin.sum_univ_two, Fintype.univ_punit,
      Finset.prod_singleton, N, k, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
    ring
  have hsub : N.stoichiometricSubspace = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have h0 : (fun _ : Unit => (1 : ℝ)) ∈ N.stoichiometricSubspace := by
      refine Submodule.subset_span ⟨(0 : Fin 2), ?_⟩
      ext u; cases u; norm_num [N]
    have hv : v = v () • (fun _ : Unit => (1 : ℝ)) := by ext u; cases u; simp
    rw [hv]
    exact Submodule.smul_mem _ _ h0
  have hderiv : ∀ z : Unit → ℝ,
      fderiv ℝ (N.massActionField k) z = (-2 : ℝ) • ContinuousLinearMap.id ℝ (Unit → ℝ) := by
    intro z
    have hfun : N.massActionField k =
        fun w => ((-2 : ℝ) • ContinuousLinearMap.id ℝ (Unit → ℝ)) w + fun _ => 6 := by
      ext w u; cases u; rw [hfield w]; simp; ring
    rw [hfun]
    exact (((-2 : ℝ) • ContinuousLinearMap.id ℝ (Unit → ℝ)).hasFDerivAt.add_const _).fderiv
  have hxnd : N.stoichiometricSubspace.map (fderiv ℝ (N.massActionField k) x).toLinearMap =
      N.stoichiometricSubspace := by
    rw [hsub, hderiv x, eq_top_iff]
    intro v _
    refine Submodule.mem_map.mpr ⟨(-(1 / 2) : ℝ) • v, trivial, ?_⟩
    ext u; simp
  have hxe : N.massActionField k x = 0 := by
    rw [hfield x]; ext u; cases u; norm_num [x]
  refine ⟨hxe, fun y hy hye hynd => ?_⟩
  refine eq_of_pos_nondegenerate_steadyState N ?_ (fun r => by fin_cases r <;> norm_num [k])
    (fun _ => by norm_num [x]) hy (by rw [hsub]; trivial) hxe hye hxnd hynd
  intro r
  fin_cases r
  · exact Or.inl fun _ => rfl
  · exact Or.inr ⟨(), rfl, fun t ht => (ht (Subsingleton.elim t ())).elim⟩

/-- Genuine negative boundary test (dropping the monomolecular hypothesis `hreactant`):
the Schlögl bistable network `∅ ⇌ X`, `2X ⇌ 3X` with rates `![6, 11, 6, 1]` has vector field
`f(z) = -z³ + 6z² - 11z + 6 = -(z - 1)(z - 2)(z - 3)`. All other hypotheses hold (`k > 0`,
`x = 1 > 0`, `y = 3 > 0`, `x - y ∈ stoichiometricSubspace = ⊤`, `f(1) = f(3) = 0`, and
`f'(1) = f'(3) = -2 ≠ 0` so both are nondegenerate), yet `x ≠ y`. -/
example :
    let N : ReactionNetwork Unit (Fin 4) :=
      { src := ![fun _ => 0, fun _ => 1, fun _ => 2, fun _ => 3]
        prod := ![fun _ => 1, fun _ => 0, fun _ => 3, fun _ => 2] }
    let k : Fin 4 → ℝ := ![6, 11, 6, 1]
    let x : Unit → ℝ := fun _ => 1
    let y : Unit → ℝ := fun _ => 3
    (∀ r, 0 < k r) ∧ (∀ s, 0 < x s) ∧ (∀ s, 0 < y s) ∧
    (x - y ∈ N.stoichiometricSubspace) ∧
    N.massActionField k x = 0 ∧ N.massActionField k y = 0 ∧
    N.stoichiometricSubspace.map (fderiv ℝ (N.massActionField k) x).toLinearMap =
      N.stoichiometricSubspace ∧
    N.stoichiometricSubspace.map (fderiv ℝ (N.massActionField k) y).toLinearMap =
      N.stoichiometricSubspace ∧
    x ≠ y := by
  intro N k x y
  have hfield : ∀ z : Unit → ℝ,
      N.massActionField k z = fun _ => -(z ()) ^ 3 + 6 * (z ()) ^ 2 - 11 * z () + 6 := by
    intro z
    ext u
    cases u
    simp only [ReactionNetwork.massActionField, Fin.sum_univ_four, Fintype.univ_punit,
      Finset.prod_singleton, N, k, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
    ring
  have hsub : N.stoichiometricSubspace = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have h0 : (fun _ : Unit => (1 : ℝ)) ∈ N.stoichiometricSubspace := by
      refine Submodule.subset_span ⟨(0 : Fin 4), ?_⟩
      ext u; cases u; norm_num [N]
    have hv : v = v () • (fun _ : Unit => (1 : ℝ)) := by ext u; cases u; simp
    rw [hv]
    exact Submodule.smul_mem _ _ h0
  have hderiv : ∀ z : Unit → ℝ,
      fderiv ℝ (N.massActionField k) z =
        (-3 * (z ()) ^ 2 + 12 * z () - 11 : ℝ) • ContinuousLinearMap.id ℝ (Unit → ℝ) := by
    intro z
    let ev : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
    have hfun : N.massActionField k =
        fun w u => -(ev w) ^ 3 + 6 * (ev w) ^ 2 - 11 * ev w + 6 := by
      ext w u; cases u; rw [hfield w]; rfl
    rw [hfun]
    have hd_coord : HasFDerivAt
        (fun w : Unit → ℝ => -(ev w) ^ 3 + 6 * (ev w) ^ 2 - 11 * ev w + 6)
        ((-3 * (z ()) ^ 2 + 12 * z () - 11 : ℝ) • ev) z := by
      have h1 : HasFDerivAt (fun w => -(ev w) ^ 3)
          (-((((3 : ℕ) : ℝ) * (ev z) ^ 2) • ev)) z := by
        simpa [Nat.succ_sub_one] using (ev.hasFDerivAt.pow 3).fun_neg
      have h2 : HasFDerivAt (fun w => 6 * (ev w) ^ 2)
          ((6 : ℝ) • ((((2 : ℕ) : ℝ) * (ev z) ^ 1) • ev)) z := by
        simpa [Nat.succ_sub_one] using (ev.hasFDerivAt.pow 2).const_mul 6
      have h3 : HasFDerivAt (fun w => 11 * ev w) ((11 : ℝ) • ev) z :=
        ev.hasFDerivAt.const_mul 11
      have hsum := ((h1.add h2).sub h3).add_const (6 : ℝ)
      convert hsum using 1
      ext w
      simp [ev]
      ring
    have hpi : (-3 * (z ()) ^ 2 + 12 * z () - 11 : ℝ) • ContinuousLinearMap.id ℝ (Unit → ℝ) =
        ContinuousLinearMap.pi fun _ : Unit =>
          (-3 * (z ()) ^ 2 + 12 * z () - 11 : ℝ) • ev := by
      ext w u; cases u; simp [ev]
    have hfd : HasFDerivAt (fun w (_ : Unit) => -(ev w) ^ 3 + 6 * (ev w) ^ 2 - 11 * ev w + 6)
        ((-3 * (z ()) ^ 2 + 12 * z () - 11 : ℝ) • ContinuousLinearMap.id ℝ (Unit → ℝ)) z := by
      rw [hpi, hasFDerivAt_pi]
      intro u
      cases u
      exact hd_coord
    exact hfd.fderiv
  have hnd : ∀ z : Unit → ℝ, -3 * (z ()) ^ 2 + 12 * z () - 11 ≠ 0 →
      N.stoichiometricSubspace.map (fderiv ℝ (N.massActionField k) z).toLinearMap =
        N.stoichiometricSubspace := by
    intro z hne
    rw [hsub, hderiv z, eq_top_iff]
    intro v _
    refine Submodule.mem_map.mpr ⟨((-3 * (z ()) ^ 2 + 12 * z () - 11)⁻¹ : ℝ) • v, trivial, ?_⟩
    ext u
    simp only [ContinuousLinearMap.coe_coe, FunLike.coe_smul,
      ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  refine ⟨fun r => by fin_cases r <;> norm_num [k],
    fun _ => by norm_num [x], fun _ => by norm_num [y],
    by rw [hsub]; trivial,
    by rw [hfield x]; ext u; cases u; norm_num [x],
    by rw [hfield y]; ext u; cases u; norm_num [y],
    hnd x (by norm_num [x]), hnd y (by norm_num [y]),
    fun h => by have := congrFun h (); norm_num [x, y] at this⟩

end DomainsTest.Biology.MonomolecularNetworksComplete
