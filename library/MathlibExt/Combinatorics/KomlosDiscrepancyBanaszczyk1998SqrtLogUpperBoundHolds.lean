/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.KomlosSublogUpperBound
public import MathlibExt.Combinatorics.KuniskyKomlosLowerBound
public import MathlibExt.Combinatorics.NikolovVectorColoring
public import MathlibExt.Combinatorics.VectorDiscrepancy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Combinatorics.SmoothedKomlos

/-!
# Banaszczyk's square-root logarithmic Komlós bound

The proof of `KomlosDiscrepancyWanted.banaszczyk1998SqrtLogUpperBound_holds` uses `c = 3`
and `N = 3`. The Gram–Schmidt walk provides signing weights, and averaging a sum of
coordinate exponentials gives a signing that meets the bound in every row.
-/

@[expose] public section

open scoped BigOperators ENNReal InnerProductSpace
open MatrixDiscrepancy

namespace KomlosDiscrepancyWanted

/-- **Statement of Banaszczyk's Komlós bound.** The proposition that there are a real constant
$c > 0$ and a natural number $N \ge 3$ such that for every natural number $n \ge N$, the Komlós
constant in dimension $n$ is at most $c \sqrt{\log n}$, where $\log$ is the natural logarithm.

Source: optimization catalogue C24a, line 36, Banaszczyk (1998), also reported
in retained BJ2025 introduction and BDG2019 Theorem `komlos`. -/
def banaszczyk1998SqrtLogUpperBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    dimensionConstant n ≤ ENNReal.ofReal (c * Real.sqrt (Real.log n))

private theorem exists_signing_norm_le_three_sqrt_log {n : ℕ} (hn : 3 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ColumnAdmissible A) :
    ∃ x : Fin n → Fin 2, ‖A.mulVec (fun j => signValue (x j))‖ ≤
      3 * Real.sqrt (Real.log n) := by
  classical
  have hnReal : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let s := Real.sqrt (Real.log n)
  have hs : 0 < s := Real.sqrt_pos_of_pos (Real.log_pos (by linarith))
  have hsExp : Real.exp (s ^ 2) = (n : ℝ) := by
    change Real.exp (Real.sqrt (Real.log n) ^ 2) = (n : ℝ)
    rw [Real.sq_sqrt (Real.log_nonneg (by linarith)), Real.exp_log (by linarith)]
  let v (j : Fin n) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => A i j)
  obtain ⟨w, hw, hwSum, hwExp⟩ :=
    exists_subgaussian_coloring_weights v ((columnAdmissible_iff_euclidean A).mp hA)
  let x (b : Fin n → Bool) (j : Fin n) : Fin 2 := if b j then 1 else 0
  let z (b : Fin n → Bool) := A.mulVec (fun j => signValue (x b j))
  have hrow (i : Fin n) (a : ℝ) :
      ∑ b, w b * Real.exp (a * z b i) ≤ Real.exp (a ^ 2) := by
    have hinner (b : Fin n → Bool) :
        ⟪EuclideanSpace.single i a, ∑ j, (if b j then (1 : ℝ) else -1) • v j⟫_ℝ =
          a * z b i := by
      rw [inner_sum]
      simp only [EuclideanSpace.inner_single_left, conj_trivial, z, Matrix.mulVec,
        dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change a * ((if b j then 1 else -1) * A i j) = a * (A i j * signValue (x b j))
      cases hb : b j <;> simp [x, signValue, hb]
    have hnorm : ‖EuclideanSpace.single i a‖ ^ 2 = a ^ 2 := by
      rw [PiLp.norm_single, Real.norm_eq_abs, sq_abs]
    simpa only [hinner, hnorm] using hwExp (EuclideanSpace.single i a)
  let score (b : Fin n → Bool) := ∑ i, Real.exp (s * |z b i|)
  obtain ⟨b, _, hb⟩ := Finset.univ.exists_min_image score Finset.univ_nonempty
  have hscore : score b ≤ (n : ℝ) * ((n : ℝ) + n) := by
    calc
      score b = ∑ c, w c * score b := by rw [← Finset.sum_mul, hwSum, one_mul]
      _ ≤ ∑ c, w c * score c :=
        Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hb c hc) (hw c)
      _ = ∑ i, ∑ c, w c * Real.exp (s * |z c i|) := by
        simp only [score, Finset.mul_sum]
        exact Finset.sum_comm
      _ ≤ ∑ _i : Fin n, ((n : ℝ) + n) := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc
          _ ≤ ∑ c, (w c * Real.exp (s * z c i) + w c * Real.exp ((-s) * z c i)) := by
            refine Finset.sum_le_sum fun c _ => ?_
            rw [← mul_add]
            apply mul_le_mul_of_nonneg_left _ (hw c)
            rcases le_total 0 (z c i) with hc | hc
            · rw [abs_of_nonneg hc]
              exact le_add_of_nonneg_right (Real.exp_pos _).le
            · rw [abs_of_nonpos hc, mul_neg, ← neg_mul]
              exact le_add_of_nonneg_left (Real.exp_pos _).le
          _ ≤ _ := by
            rw [Finset.sum_add_distrib]
            simpa only [neg_sq, hsExp] using add_le_add (hrow i s) (hrow i (-s))
      _ = _ := by simp [mul_add]
  refine ⟨x b, (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_⟩
  change ‖z b i‖ ≤ 3 * s
  rw [Real.norm_eq_abs]
  apply le_of_mul_le_mul_left _ hs
  apply Real.exp_le_exp.mp
  calc
    Real.exp (s * |z b i|) ≤ score b :=
      Finset.single_le_sum (f := fun j => Real.exp (s * |z b j|))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)
    _ ≤ (n : ℝ) * ((n : ℝ) + n) := hscore
    _ ≤ (n : ℝ) * ((n : ℝ) * n) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      have hnTwo : 0 ≤ (n : ℝ) - 2 := by linarith
      nlinarith [mul_nonneg hnTwo (Nat.cast_nonneg (α := ℝ) n)]
    _ = Real.exp (s * (3 * s)) := by
      rw [show s * (3 * s) = s ^ 2 + (s ^ 2 + s ^ 2) by ring,
        Real.exp_add, Real.exp_add, hsExp]

/-- **Banaszczyk's bound for the Komlós problem.** There are a real constant $c > 0$ and a
natural number $N \ge 3$ such that for every natural number $n \ge N$, the Komlós constant in
dimension $n$ is at most $c \sqrt{\log n}$, where $\log$ is the natural logarithm.

Source: optimization catalogue C24a, line 36, Banaszczyk (1998). -/
public theorem banaszczyk1998SqrtLogUpperBound_holds : banaszczyk1998SqrtLogUpperBound := by
  refine ⟨3, by norm_num, 3, le_rfl, fun n hn => (dimensionConstant_le_iff n _).mpr ?_⟩
  intro A hA
  obtain ⟨x, hx⟩ := exists_signing_norm_le_three_sqrt_log hn A hA
  exact (discrepancy_le_signing A x).trans (ENNReal.ofReal_le_ofReal hx)

end KomlosDiscrepancyWanted
