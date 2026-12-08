/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Entrywise exponential of a PSD matrix is PSD

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.LinearAlgebra.EntrywiseExpPSD` —
posSemidef_map_exp (manifest `manifests/problems/posSemidef_map_exp.toml`, rev 1, submitter
Kim Morrison, status archived) — distributed under the Apache License, Version 2.0.
Source: I.J. Schoenberg, Positive definite functions on spheres, 1942.
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace MathlibExt.LinearAlgebra.EntrywiseExpPSDComplete
namespace LinearAlgebra

open scoped MatrixOrder Matrix

/-!
The entrywise exponential of a positive semidefinite matrix is positive semidefinite.

This is a consequence of the Schur product theorem (Schur 1911) and the Taylor expansion
of the exponential function. The key idea is that `exp_⊙(A)_{ij} = exp(a_{ij})` can be
written as the convergent series `∑ₖ (1/k!) A^{⊙k}`, where `A^{⊙k}` denotes the k-fold
Hadamard product. Each `A^{⊙k}` is positive semidefinite by iterated application of the
Schur product theorem, and a convergent nonnegative combination of PSD matrices is PSD.

This result is part of the Schur–Pólya–Loewner theory of entrywise functions preserving
positive semidefiniteness, with applications in statistics (correlation matrices) and
quantum information theory (density matrices).
-/

private lemma posSemidef_map_pow
    {n : Type*} [Finite n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    ∀ k : ℕ, (A.map (· ^ k)).PosSemidef
  | 0 => by
    have := Fintype.ofFinite n
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp, fun x => ?_⟩
    have hsum : star x ⬝ᵥ (A.map (· ^ 0)) *ᵥ x = (∑ i : n, x i) * (∑ j : n, x j) := by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm]
    rw [hsum]
    exact mul_self_nonneg _
  | k + 1 => by
    have hmul : A.map (· ^ (k + 1)) = A.map (· ^ k) ⊙ A := by
      ext i j
      simp [Matrix.hadamard, pow_succ]
    rw [hmul]
    exact (posSemidef_map_pow hA k).hadamard hA

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun N => ∑ i ∈ s, f i N) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
set_option linter.dupNamespace false in
public theorem posSemidef_map_exp
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    (A.map Real.exp).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    have hij := hA.isHermitian.apply j i
    simp_all
  · let S : ℕ → ℝ := fun N =>
      ∑ k ∈ Finset.range N,
        (k.factorial : ℝ)⁻¹ * (star x ⬝ᵥ (A.map (· ^ k)) *ᵥ x)
    have hS_nonneg : ∀ N : ℕ, 0 ≤ S N := by
      intro N
      refine Finset.sum_nonneg fun k _ => ?_
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (posSemidef_map_pow hA k)).2 x)
    have hS_eq : ∀ N : ℕ,
        S N = ∑ i : n, ∑ j : n,
          x i * ((∑ k ∈ Finset.range N, (A i j) ^ k / (k.factorial : ℝ)) * x j) := by
      intro N
      simp only [S, dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply,
        star_trivial, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hLim : Filter.Tendsto S Filter.atTop
        (nhds (∑ i : n, ∑ j : n, x i * (Real.exp (A i j) * x j))) := by
      have hS_fun : S = fun N => ∑ i : n, ∑ j : n,
          x i * ((∑ k ∈ Finset.range N, (A i j) ^ k / (k.factorial : ℝ)) * x j) :=
        funext hS_eq
      rw [hS_fun]
      refine tendsto_sum_finset _ fun i _ => tendsto_sum_finset _ fun j _ => ?_
      have hexp : Filter.Tendsto
          (fun N => ∑ k ∈ Finset.range N, (A i j) ^ k / (k.factorial : ℝ))
          Filter.atTop (nhds (Real.exp (A i j))) := by
        rw [Real.exp_eq_exp_ℝ]
        exact (NormedSpace.expSeries_div_hasSum_exp (A i j)).tendsto_sum_nat
      exact (hexp.mul_const (x j)).const_mul (x i)
    have hTarget :
        (∑ i : n, ∑ j : n, x i * (Real.exp (A i j) * x j)) =
          star x ⬝ᵥ (A.map Real.exp) *ᵥ x := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply,
        star_trivial, Finset.mul_sum]
    rw [← hTarget]
    exact ge_of_tendsto' hLim hS_nonneg

end LinearAlgebra

end MathlibExt.LinearAlgebra.EntrywiseExpPSDComplete
