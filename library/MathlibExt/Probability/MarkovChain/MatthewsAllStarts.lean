/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.MatthewsCoverTime
import MathlibExt.Probability.Statistics.WaldInequalities
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Matthews bounds from arbitrary starting states

The lower bound for a nonempty target set also holds when the walk starts outside it.
The mean time to cover the targets attains its minimum inside the set, by the first-step
equations. Finite path probabilities give the same bounds without numbering the states.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace MathlibExt

open Classical in
/-- Sum over deadlines `n` of the weights of length-`n` walks from `x` that have not
visited every member of `A` by time `n`. For a stochastic matrix this is the mean cover
time, counting `x` as visited at time zero. A singleton gives the mean hitting time.
The expression is defined for any real matrix by taking nonnegative transition weights. -/
@[expose] public def coverTailSum {S : Type*} [Fintype S] (P : Matrix S S ℝ) (A : Finset S)
    (x : S) : ℝ≥0∞ :=
  ∑' n : ℕ, ∑ w : Fin (n + 1) → S,
    if w 0 = x ∧ (∃ y ∈ A, ∀ j, w j ≠ y) then
      ∏ j : Fin n, ENNReal.ofReal (P (w j.castSucc) (w j.succ)) else 0

namespace Probability.FiniteMarkovChain.Matthews

open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)
open MathlibExt.Probability.MarkovChainPath (shiftPath)

variable {M : ℕ}
local notation "V" => Fin (M + 1)
local notation "law[" P ", " x "]" => markovChainMeasure (finiteChainKernel P) (Measure.dirac x)

private def pathPrefix (n : ℕ) (ω : ℕ → V) (i : Fin (n + 1)) := ω i.val

private theorem measurable_pathPrefix (n : ℕ) : Measurable (pathPrefix (M := M) n) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply i.val

-- Peel off the first step. Only the start given by the second letter can give
-- positive mass to the remaining word.
private theorem pathPrefix_mass (P : StochasticMatrix M) (x : V) {n : ℕ} (w : Fin (n + 1) → V) :
    law[P, x] (pathPrefix n ⁻¹' {w}) = if w 0 = x then
      ∏ i : Fin n, ENNReal.ofReal (P.prob (w i.castSucc) (w i.succ)) else 0 := by
  induction n generalizing x with
  | zero =>
    have eq : pathPrefix 0 ⁻¹' {w} = {ω : ℕ → V | ω 0 = w 0} := by
      ext ω
      simp [funext_iff, pathPrefix, Fin.forall_fin_one]
    rw [eq]
    split
    · rename_i h
      rw [h, measure_eval_zero_eq, Fin.prod_univ_zero]
    · rename_i h
      exact measure_eq_zero_of_eval_zero P x fun _ he ↦ he.symm ▸ h
  | succ n ih =>
    by_cases h : w 0 = x
    · subst x
      let v : Fin (n + 1) → V := fun i ↦ w i.succ
      have eq : law[P, w 0] (pathPrefix (n + 1) ⁻¹' {w}) =
          law[P, w 0] (shiftPath 1 ⁻¹' (pathPrefix n ⁻¹' {v})) := by
        apply measure_congr_of_eval_zero
        intro ω hω
        simp [pathPrefix, funext_iff, Fin.forall_fin_succ, v, shiftPath, hω, Nat.add_comm 1]
      have e := measureReal_preimage_shiftPath_one P (w 0)
        ((measurable_pathPrefix n) (measurableSet_singleton v))
      rw [sum_eq_single_of_mem (v 0) (mem_univ _) (fun y _ hy ↦ by simp [ih y v, hy.symm])] at e
      have prob := congrArg ENNReal.ofReal e
      rw [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_mul (P.nonneg _ _),
        ENNReal.ofReal_toReal (measure_ne_top _ _), ih (v 0) v, ite_eq_left rfl] at prob
      rw [eq, prob, ite_eq_left rfl, Fin.prod_univ_succ]
      rfl
    · rw [ite_eq_right h]
      apply measure_eq_zero_of_eval_zero
      intro ω hω
      exact (show ω 0 = w 0 from congrFun (show pathPrefix (n + 1) ω = w from hω) 0) ▸ h

/-- For any stochastic matrix on `Fin (M + 1)`, target set, and initial state, the
path-law expectation of the cover time equals the sum over missing-target prefixes.
The identity also holds for infinite expectations, without irreducibility. -/
public theorem meanCover_eq_coverTailSum (P : StochasticMatrix M) (A : Finset V) (x : V) :
    meanCover P A x = coverTailSum P.toMatrix A x := by
  classical
  let bad (n : ℕ) := univ.filter fun w : Fin (n + 1) → V ↦ ∃ y ∈ A, ∀ j, w j ≠ y
  have eq (n : ℕ) : {ω : ℕ → V | (n : ℕ∞) < coverTime A ω} = pathPrefix n ⁻¹' ↑(bad n) := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← not_le, coverTime_le_iff, Set.mem_preimage, mem_coe, bad,
      mem_filter, mem_univ, true_and, not_forall, not_exists, not_and, exists_prop]
    apply exists_congr
    intro y
    apply and_congr_right
    intro _
    exact ⟨fun h j ↦ h j.val (Nat.le_of_lt_succ j.isLt), fun h j hj ↦ h ⟨j, Nat.lt_succ_of_le hj⟩⟩
  have hm (n : ℕ) : MeasurableSet {ω : ℕ → V | (n : ℕ∞) < coverTime A ω} := by
    rw [eq]
    exact measurable_pathPrefix n (bad n).measurableSet
  rw [meanCover, lintegral_enat_eq_tsum _ hm, coverTailSum]
  apply tsum_congr
  intro n
  refine (congrArg (law[P, x]) (eq n)).trans ?_
  rw [← sum_measure_preimage_singleton (bad n)
    (fun _ _ ↦ measurable_pathPrefix n (measurableSet_singleton _))]
  unfold bad
  rw [sum_filter]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [pathPrefix_mass]
  by_cases h : ∃ y ∈ A, ∀ j, w j ≠ y <;> simp [h, StochasticMatrix.toMatrix]

-- At an outside minimum the first-step equation would give a value strictly
-- larger than that minimum.
private theorem min_mem (P : StochasticMatrix M)
    (irr : ∀ i j, ∃ n : ℕ, 0 < (P.toMatrix ^ n) i j) {A : Finset V} (hA : A.Nonempty) :
    ∃ y ∈ A, ∀ x, (meanCover P A y).toReal ≤ (meanCover P A x).toReal := by
  let f := fun x ↦ (meanCover P A x).toReal
  obtain ⟨y, hy⟩ := Finite.exists_min f
  refine ⟨y, ?_, hy⟩
  by_contra hout
  have step := (cover_equations P irr A y).2.2
  rw [erase_eq_of_notMem hout, ite_eq_right hA.ne_empty] at step
  have bound : f y ≤ ∑ z, P.prob y z * f z := calc
    f y = ∑ z, P.prob y z * f y := by rw [← sum_mul, P.row_sum, one_mul]
    _ ≤ _ := sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hy z) (P.nonneg y z)
  exact step.not_lt (lt_add_of_pos_of_le zero_lt_one bound)

/-- Matthews' bounds for a finite irreducible chain from every starting state `x`.
The upper bound uses the maximum mean hitting time over all ordered pairs and `H_M`
for `M + 1` states. The lower bound for `A` uses the minimum over distinct ordered
pairs in `A` and `H_(|A|−1)`, even when `x` is outside `A`. Singleton means are hitting
times by `meanCover_singleton`. For fewer than two targets the empty infimum times
`H_0` is zero. The upper bound also holds for one state. -/
public theorem matthews_bounds_all_starts (P : StochasticMatrix M)
    (irr : ∀ i j, ∃ n : ℕ, 0 < (P.toMatrix ^ n) i j) (x : V) :
    meanCover P univ x ≤ (⨆ i, ⨆ j, meanCover P {j} i) * ENNReal.ofReal (harmonic M) ∧
    ∀ A : Finset V, (⨅ i ∈ A, ⨅ j ∈ A, ⨅ (_ : i ≠ j), meanCover P {j} i) *
      ENNReal.ofReal (harmonic (A.card - 1)) ≤ meanCover P univ x := by
  let hi := ⨆ i, ⨆ j, meanCover P {j} i
  have fin (A : Finset V) (i : V) := (cover_equations P irr A i).1.ne
  have hi_fin : hi ≠ ⊤ := iSup_ne_top fun i ↦ iSup_ne_top fun j ↦ fin {j} i
  have upper (i j : V) : (meanCover P {j} i).toReal ≤ hi.toReal :=
    ENNReal.toReal_mono hi_fin (le_iSup₂_of_le i j le_rfl)
  constructor
  · have h := (matthews_bounds P irr univ x (mem_univ _) (lo := 0)
      (fun i j _ ↦ upper i j) (fun _ _ _ _ _ ↦ ENNReal.toReal_nonneg)).2
    have he := ENNReal.ofReal_le_ofReal h
    rwa [ENNReal.ofReal_toReal (fin _ _), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hi_fin] at he
  intro A
  by_cases hA : 1 < A.card
  · let lo := ⨅ i ∈ A, ⨅ j ∈ A, ⨅ (_ : i ≠ j), meanCover P {j} i
    have lower (i) (hi : i ∈ A) (j) (hj : j ∈ A) (hne : i ≠ j) : lo ≤ meanCover P {j} i :=
      iInf₂_le_of_le i hi (iInf₂_le_of_le j hj (iInf_le _ hne))
    obtain ⟨i, hiA, j, hj, hne⟩ := one_lt_card.mp hA
    have lo_fin := ne_top_of_le_ne_top (fin {j} i) (lower i hiA j hj hne)
    obtain ⟨y, hy, hmin⟩ := min_mem P irr (A := A) ⟨i, hiA⟩
    have h := (subset_cover_bounds P irr A y hy (lo := lo.toReal) (hi := hi.toReal)
      (fun a ha b hb ne ↦ ⟨ENNReal.toReal_mono (fin _ _) (lower a ha b hb ne), upper a b⟩)).2.1
    have he := ENNReal.ofReal_le_ofReal (h.trans (hmin x))
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal lo_fin,
      ENNReal.ofReal_toReal (fin _ _)] at he
    exact he.trans (lintegral_mono fun _ ↦ ENat.toENNReal_mono (sup_mono (subset_univ A)))
  · simp [Nat.sub_eq_zero_of_le (not_lt.mp hA)]

end Probability.FiniteMarkovChain.Matthews

open Probability.FiniteMarkovChain.Matthews

private theorem harmonic_eq (k : ℕ) :
    ENNReal.ofReal (harmonic k) = ∑ j ∈ range k, ((j : ℝ≥0∞) + 1)⁻¹ := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.succ_pos j)), ENNReal.ofReal_natCast,
    Nat.cast_succ]

private theorem coverTailSum_relabel {S : Type*} [Fintype S] {M : ℕ}
    (e : S ≃ Fin (M + 1)) (P : Matrix S S ℝ) (Q : StochasticMatrix M)
    (he : ∀ i j, Q.prob (e i) (e j) = P i j) (A : Finset S) (x : S) :
    coverTailSum P A x = meanCover Q (A.map e.toEmbedding) (e x) := by
  classical
  rw [meanCover_eq_coverTailSum, coverTailSum, coverTailSum]
  apply tsum_congr
  intro n
  refine Fintype.sum_equiv ((Equiv.refl (Fin (n + 1))).arrowCongr e) _ _ fun w ↦ ?_
  simp [Equiv.arrowCongr_apply, StochasticMatrix.toMatrix, he, -mem_map_equiv, mem_map]

/-- Matthews' cover-time bounds for an irreducible stochastic matrix on a finite set
of at least two states. For every starting state, the expected cover time is at most
the largest mean hitting time over all ordered pairs times `H_(|S|−1)`. For each
subset `A` of at least two states, the smallest mean hitting time over distinct ordered
pairs in `A` times `H_(|A|−1)` is a lower bound, with no requirement that the start
belong to `A`. The size restriction makes the off-diagonal minimum nonempty. The
path-law version also handles smaller sets with zero harmonic factor. -/
public theorem matthews_cover_all_starts {S : Type*} [Fintype S] [DecidableEq S] (P : Matrix S S ℝ)
    (hs : 2 ≤ Fintype.card S) (hP : ∀ i j, 0 ≤ P i j) (hsum : ∀ i, ∑ j, P i j = 1)
    (irr : ∀ i j, ∃ n : ℕ, 0 < (P ^ n) i j) :
    let E := coverTailSum P
    let H := fun m ↦ ∑ j ∈ range m, ((j : ℝ≥0∞) + 1)⁻¹
    ∀ x : S, E univ x ≤ (⨆ i, ⨆ j, E {j} i) * H (Fintype.card S - 1) ∧
      ∀ A : Finset S, 2 ≤ A.card →
        (⨅ i ∈ A, ⨅ j ∈ A, ⨅ (_ : i ≠ j), E {j} i) * H (A.card - 1) ≤ E univ x := by
  intro E H x
  let M := Fintype.card S - 1
  let e : S ≃ Fin (M + 1) := Fintype.equivFinOfCardEq (Nat.sub_add_cancel (by omega)).symm
  let Q : StochasticMatrix M := {
    prob i j := P (e.symm i) (e.symm j)
    nonneg _ _ := hP _ _
    row_sum i := (e.symm.sum_comp (P (e.symm i))).trans (hsum _) }
  have hQ : Q.toMatrix = Matrix.reindexAlgEquiv ℝ ℝ e P := rfl
  have reach (i j : Fin (M + 1)) : ∃ n : ℕ, 0 < (Q.toMatrix ^ n) i j := by
    obtain ⟨n, hn⟩ := irr (e.symm i) (e.symm j)
    refine ⟨n, ?_⟩
    rw [hQ, ← map_pow]
    exact hn
  have relabel := coverTailSum_relabel e P Q (by intros; simp [Q])
  have full : E univ x = meanCover Q univ (e x) := by
    simpa only [map_univ_equiv] using relabel univ x
  have hit (i j : S) : E {j} i = meanCover Q {e j} (e i) := by
    simpa only [map_singleton, Equiv.coe_toEmbedding] using relabel {j} i
  obtain ⟨upper, lower⟩ := matthews_bounds_all_starts Q reach (e x)
  have hH (k) : H k = ENNReal.ofReal (harmonic k) := (harmonic_eq k).symm
  rw [full, hH]
  constructor
  · have hi : (⨆ i, ⨆ j, E {j} i) = ⨆ i, ⨆ j, meanCover Q {j} i := by
      refine e.iSup_congr fun i ↦ ?_
      exact (e.iSup_congr fun j ↦ (hit i j).symm).symm
    rw [hi]
    exact upper
  intro A _hA
  have lo : (⨅ i ∈ A, ⨅ j ∈ A, ⨅ (_ : i ≠ j), E {j} i) =
      ⨅ i ∈ A.map e.toEmbedding, ⨅ j ∈ A.map e.toEmbedding, ⨅ (_ : i ≠ j), meanCover Q {j} i := by
    refine e.iInf_congr fun i ↦ ?_
    simp only [mem_map_equiv, Equiv.symm_apply_apply]
    symm
    refine iInf_congr fun _ ↦ e.iInf_congr fun j ↦ ?_
    simp only [Equiv.symm_apply_apply, ne_eq, e.injective.eq_iff, hit]
  rw [lo, hH]
  simpa only [card_map] using lower (A.map e.toEmbedding)

end MathlibExt
