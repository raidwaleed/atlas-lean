/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.PartialSups
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.HittingTime
import Mathlib.Data.Set.Card

/-! # Finite path counting for the fair simple random walk

Proves `finite_path_counting` (preserving all verbatim definitions and `step_pattern_probability`),
showing that for a fair simple random walk with independent `±1` increments, every event determined
by positions through time `n` has probability equal to the number of its admissible lattice paths
divided by `2 ^ n`.
-/

@[expose] public section

namespace ProbabilityTheory.SimpleRandomWalkMaximum

open MeasureTheory

/-- Position after `n` steps, with `X 0` denoting the source's first increment `ξ₁`.
The empty sum gives `S₀ = 0`. -/
def walkPosition {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℤ :=
  ∑ i ∈ Finset.range n, X i ω

/-- The running maximum `Mₙ = max_{0 ≤ k ≤ n} Sₖ`, including time zero. -/
def runningMaximum {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℤ :=
  partialSups (fun k => walkPosition X k ω) n

/-- First passage to a positive integer level, with value `⊤` if the level is never reached. -/
noncomputable def firstPassageTime {Ω : Type*} (X : ℕ → Ω → ℤ)
    (a : {z : ℤ // 0 < z}) : Ω → WithTop ℕ :=
  hittingAfter (walkPosition X) {a.1} 0

/-- The lattice paths of length `n` starting at zero and taking steps of size `±1`. -/
def admissiblePaths (n : ℕ) : Set (Fin (n + 1) → ℤ) :=
  {p | p 0 = 0 ∧ ∀ i : Fin n,
    p i.succ - p i.castSucc = 1 ∨ p i.succ - p i.castSucc = -1}

/-- The position path up to and including time `n`. -/
def positionPath {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : Fin (n + 1) → ℤ :=
  fun k => walkPosition X k ω

/-- For independent fair ±1-valued random variables on a probability space, every admissible
length-`n` increment pattern has probability `2⁻ⁿ`. -/
lemma step_pattern_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℤ)
    (hMeas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (hFair : ∀ i, μ {ω | X i ω = 1} = 1 / 2 ∧ μ {ω | X i ω = -1} = 1 / 2)
    (n : ℕ) (ε : Fin n → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    μ {ω | ∀ i : Fin n, X i ω = ε i} = (1 / 2 : ENNReal) ^ n := by
  have hJoint := iIndepFun.map_fun_eq_pi_map
    (fun i : Fin n => (hMeas i).aemeasurable) (hIndep.precomp Fin.val_injective)
  have hEval : Measurable (fun (ω : Ω) (i : Fin n) => X i ω) := Measurable.of_eval fun i => hMeas i
  have hSet : {ω | ∀ i : Fin n, X i ω = ε i} =
      (fun (ω : Ω) (i : Fin n) => X i ω) ⁻¹' {ε} := by ext ω; simp [funext_iff]
  rw [hSet, ← Measure.map_apply hEval (measurableSet_singleton ε), hJoint,
    Measure.pi_singleton]
  have hMarginal (i : Fin n) : μ.map (X i) {ε i} = 1 / 2 := by
    rw [Measure.map_apply (hMeas i) (measurableSet_singleton _)]
    rcases hε i with h | h <;> simp only [h, Set.preimage_singleton]
    · exact (hFair i).1
    · exact (hFair i).2
  simp [hMarginal]

private lemma finite_admissiblePaths (n : ℕ) : (admissiblePaths n).Finite := by
  let encode : (Fin (n + 1) → ℤ) → (Fin n → Bool) :=
    fun p i => decide (p i.succ - p i.castSucc = 1)
  refine Set.Finite.of_finite_image (f := encode) (Set.toFinite _) ?_
  intro p hp q hq hEq
  ext k
  induction k using Fin.inductionOn with
  | zero => exact hp.1.trans hq.1.symm
  | succ i ih =>
    have hstep_eq : p i.succ - p i.castSucc = q i.succ - q i.castSucc := by
      have hbi : decide (p i.succ - p i.castSucc = 1) = decide (q i.succ - q i.castSucc = 1) :=
        congrFun hEq i
      rcases hp.2 i with hp1 | hp2 <;> rcases hq.2 i with hq1 | hq2
      · exact hp1.trans hq1.symm
      · simp [hp1, hq2] at hbi
      · simp [hp2, hq1] at hbi
      · exact hp2.trans hq2.symm
    omega

private lemma positionPath_eq_iff {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω)
    (p : Fin (n + 1) → ℤ) (hp0 : p 0 = 0) :
    positionPath X n ω = p ↔ ∀ i : Fin n, X i ω = p i.succ - p i.castSucc := by
  constructor
  · intro h i
    have hsucc : walkPosition X (i.val + 1) ω = p i.succ := congrFun h i.succ
    have hcast : walkPosition X i.val ω = p i.castSucc := congrFun h i.castSucc
    rw [← hsucc, ← hcast, walkPosition, walkPosition, Finset.sum_range_succ]
    omega
  · intro h
    ext k
    induction k using Fin.inductionOn with
    | zero =>
      simp [positionPath, walkPosition, hp0]
    | succ i ih =>
      have hi := h i
      change walkPosition X (i.val + 1) ω = p i.succ
      rw [walkPosition, Finset.sum_range_succ]
      change walkPosition X i.val ω + X i.val ω = p i.succ
      change walkPosition X i.val ω = p i.castSucc at ih
      omega

private lemma measurable_positionPath {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℤ) (hMeas : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable (positionPath X n) :=
  Measurable.of_eval fun k =>
    Finset.measurable_sum (Finset.range k.val) fun i _ => hMeas i

/-- The fair simple random walk starts at zero and has independent measurable increments,
each taking values `±1` almost surely with probability `1/2` for either sign.
Its running maximum and first passage time are `runningMaximum` and `firstPassageTime`.
Every event determined by the positions through time `n` has probability equal to the
number of its admissible paths divided by `2ⁿ`; in particular each individual admissible
path has probability `2⁻ⁿ`. This includes the unique empty path when `n = 0`.

Measurability is stated explicitly, and increments are indexed from zero rather than one.
Null exceptional outcomes are permitted by `hSteps`.

Sources: Kyle Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*,
[The Simple Random Walk](https://www.randomservices.org/random/bernoulli/Walk.html),
section *The Maximum Position*;
William Feller, *An Introduction to Probability Theory and Its Applications*, vol. I,
third edition, Wiley, 1968, chapter III (Fluctuations in Coin Tossing and Random Walks). -/
theorem finite_path_counting {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℤ)
    (hMeas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (hSteps : ∀ i, ∀ᵐ ω ∂μ, X i ω = 1 ∨ X i ω = -1)
    (hFair : ∀ i, μ {ω | X i ω = 1} = 1 / 2 ∧ μ {ω | X i ω = -1} = 1 / 2)
    (n : ℕ) (A : Set (Fin (n + 1) → ℤ)) :
    μ {ω | positionPath X n ω ∈ A} =
      ((admissiblePaths n ∩ A).ncard : ENNReal) / (2 : ENNReal) ^ n := by
  have hae_adm : ∀ᵐ ω ∂μ, positionPath X n ω ∈ admissiblePaths n := by
    have hall : ∀ᵐ ω ∂μ, ∀ i : Fin n, X i ω = 1 ∨ X i ω = -1 :=
      ae_all_iff.mpr fun i => hSteps i.val
    filter_upwards [hall] with ω hω
    refine ⟨by simp [positionPath, walkPosition], fun i => ?_⟩
    have hdiff : positionPath X n ω i.succ - positionPath X n ω i.castSucc = X i.val ω := by
      simp only [positionPath, walkPosition, Fin.val_succ, Fin.val_castSucc, Finset.sum_range_succ]
      omega
    rw [hdiff]
    exact hω i
  have hcongr : μ {ω | positionPath X n ω ∈ A} =
      μ {ω | positionPath X n ω ∈ admissiblePaths n ∩ A} := by
    refine measure_congr ?_
    filter_upwards [hae_adm] with ω hω
    exact ⟨fun hA => ⟨hω, hA⟩, fun h => h.2⟩
  rw [hcongr]
  have hfin : (admissiblePaths n ∩ A).Finite :=
    (finite_admissiblePaths n).subset Set.inter_subset_left
  let S : Finset (Fin (n + 1) → ℤ) := hfin.toFinset
  have hunion : {ω | positionPath X n ω ∈ admissiblePaths n ∩ A} =
      ⋃ p ∈ S, {ω | positionPath X n ω = p} := by
    ext ω
    simp [S, hfin.mem_toFinset]
  have hdisj : (S : Set (Fin (n + 1) → ℤ)).PairwiseDisjoint
      (fun p => {ω | positionPath X n ω = p}) := fun p _ q _ hpq =>
    Set.disjoint_left.mpr fun ω hωp hωq => hpq (hωp.symm.trans hωq)
  have hmeas_fib : ∀ p ∈ S, MeasurableSet {ω | positionPath X n ω = p} := fun p _ =>
    (measurable_positionPath X hMeas n) (measurableSet_singleton p)
  rw [hunion, measure_biUnion_finset hdisj hmeas_fib]
  have hterm : ∀ p ∈ S, μ {ω | positionPath X n ω = p} = (1 / 2 : ENNReal) ^ n := by
    intro p hp
    have hpadm : p ∈ admissiblePaths n := (hfin.mem_toFinset.mp hp).1
    have hset : {ω | positionPath X n ω = p} =
        {ω | ∀ i : Fin n, X i ω = p i.succ - p i.castSucc} := by
      ext ω
      exact positionPath_eq_iff X n ω p hpadm.1
    rw [hset]
    exact step_pattern_probability μ X hMeas hIndep hFair n
      (fun i => p i.succ - p i.castSucc) hpadm.2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard : S.card = (admissiblePaths n ∩ A).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
  rw [hcard, one_div, ← ENNReal.inv_pow, div_eq_mul_inv]

end ProbabilityTheory.SimpleRandomWalkMaximum
