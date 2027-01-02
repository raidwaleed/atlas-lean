/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import MathlibExt.RingTheory.MvPowerSeries.IteratedPDeriv

/-!
# Generalized Wronskians of formal power series

Each row specifies how often to differentiate in each variable. The choice of order within
one row does not affect the determinant.
-/

namespace MvPowerSeries

private theorem iteratedPDeriv_of_perm {σ R : Type*} [CommRing R] {L M : List σ} (h : L.Perm M) :
    iteratedPDeriv (R := R) L = iteratedPDeriv M := by
  let step := fun i (D : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R) =>
    D.comp (pderiv i).toLinearMap
  have : LeftCommutative step := by
    constructor
    intro i j D
    apply LinearMap.ext
    intro F
    exact congrArg D (pderiv_pderiv j i F)
  exact h.foldr_eq (f := step) LinearMap.id

variable {K : Type*} [Field K] {m n : ℕ}
    (α : (s : Fin (n + 1)) → {a : Fin (m + 1) → ℕ // ∑ i, a i ≤ s.val})
    (f : Fin (n + 1) → MvPowerSeries (Fin (m + 1)) K)

/-- For a nonempty family `f` of formal power series in one or more variables over a field,
the generalized Wronskian is the determinant whose entry in row `s` and column `j` is the
ordinary mixed partial of `f j` with multiplicities `α s`. The total order is at most `s`,
so row zero consists of the input series. -/
@[expose] public noncomputable def generalizedWronskian : MvPowerSeries (Fin (m + 1)) K :=
  (Matrix.of fun s j => iteratedPDeriv
    ((List.finRange (m + 1)).flatMap fun i => List.replicate ((α s).val i) i) (f j)).det

/-- For a generalized Wronskian over a field, one may use the original series in row zero
and differentiate in any order in each later row, provided the lists have the prescribed
multiplicities of total order at most the row index. -/
public theorem generalizedWronskian_eq_det (L : Fin n → List (Fin (m + 1)))
    (hL : ∀ s i, (L s).count i = (α s.succ).val i) :
    generalizedWronskian α f =
      (Matrix.of fun s j => Fin.cases (f j) (fun t => iteratedPDeriv (L t) (f j)) s).det := by
  let word := fun s => (List.finRange (m + 1)).flatMap fun i => List.replicate ((α s).val i) i
  have hcount (s i) : (word s).count i = (α s).val i := by
    simp only [word, List.count_flatMap, List.finRange, List.map_ofFn, List.sum_ofFn,
      Function.comp_def, List.count_replicate]
    simp
  apply congrArg Matrix.det
  apply Matrix.ext
  intro s j
  change iteratedPDeriv (word s) (f j) = Fin.cases (f j) _ s
  cases s using Fin.cases with
  | zero =>
    have hsum : ∑ i, (α 0).val i = 0 := Nat.eq_zero_of_le_zero (α 0).property
    have hnil : word 0 = [] := by
      apply List.Perm.eq_nil
      apply List.perm_iff_count.mpr
      intro i
      exact (hcount 0 i).trans (Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ _))
    rw [hnil]
    rfl
  | succ s =>
    have hp : (word s.succ).Perm (L s) :=
      List.perm_iff_count.mpr fun i => (hcount _ i).trans (hL s i).symm
    rw [iteratedPDeriv_of_perm hp]
    rfl

end MvPowerSeries
