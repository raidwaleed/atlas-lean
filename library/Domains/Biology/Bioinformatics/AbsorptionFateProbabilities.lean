/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.FirstEntryTime
import MathlibExt.Probability.MarkovChainPathMeasure
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absorption probabilities as cell-fate probabilities

For a finite Markov chain and a set `R` of absorbing states that the chain reaches with positive
probability from every other state, let `Q` be the block of the transition matrix on the states
outside `R`. The fundamental matrix $(I - Q)^{-1}$ counts the expected visits to these states before
absorption, and multiplying it by the transitions into `R` gives the probabilities of the first
state of `R` reached, the fate probabilities.

## Main results

* `absorption_fundamentalMatrix`: the theorem.

## Implementation notes

The expected numbers `N i j` of visits to `j` before absorption are finite, since the absorption
time has a finite mean, and the first step of the chain gives `N = 1 + Q N`. So `1 - Q` is
invertible with the inverse `N`. For a set `D` of states of `R`, the probabilities `h i` that the
first state of `R` reached lies in `D` satisfy `h = Q h + S 1_D`
(`MathlibExt.Probability.FiniteMarkovChain.measure_hittingAfter_mem_unique`), so `h = N S 1_D`. The
proof does not use that the states of `R` are absorbing.
-/

namespace WantedExt.Biology.AbsorptionFateProbabilities

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.FiniteMarkovChain
open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)

open scoped ENNReal Matrix
open MathlibExt.Probability.MarkovChainPath (shiftPath measurable_shiftPath)

section Visits

variable {M : ℕ}

-- The law on path space of the chain with transition matrix `P` started at `x`.
local notation "ℙ[" P ", " x "]" => markovChainMeasure (finiteChainKernel P) (Measure.dirac x)

-- The first entry time into `R`.
local notation "τ[" R "]" =>
  hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) (R : Set (Fin (M + 1))) 0

/-- The paths that are at `j` at time `n` and have not entered `R` up to time `n`. -/
private def visit (R : Finset (Fin (M + 1))) (j : Fin (M + 1)) (n : ℕ) :
    Set (ℕ → Fin (M + 1)) := {ω | (n : WithTop ℕ) < τ[R] ω ∧ ω n = j}

private lemma mem_visit {R : Finset (Fin (M + 1))} {j : Fin (M + 1)} {n : ℕ}
    {ω : ℕ → Fin (M + 1)} : ω ∈ visit R j n ↔ (∀ k ≤ n, ω k ∉ R) ∧ ω n = j := by
  rw [visit, Set.mem_ofPred_eq, lt_hittingAfter_coord_iff]
  simp only [Finset.mem_coe]

private lemma measurableSet_visit (R : Finset (Fin (M + 1))) (j : Fin (M + 1)) (n : ℕ) :
    MeasurableSet (visit R j n) :=
  (measurableSet_lt_hittingAfter_coord _ n).inter
    ((measurable_pi_apply n : Measurable fun ω : ℕ → Fin (M + 1) => ω n)
      (measurableSet_singleton j))

variable (P : StochasticMatrix M) (R : Finset (Fin (M + 1)))

private lemma sum_split (f : Fin (M + 1) → ℝ) :
    ∑ y, f y = ∑ r : {r // r ∈ R}, f r + ∑ y : {x // x ∉ R}, f y := by
  rw [← Finset.sum_add_sum_compl R f, ← Finset.sum_coe_sort R f,
    Finset.sum_subtype Rᶜ (fun x => Finset.mem_compl) f]

private lemma measure_visit_of_mem {x : Fin (M + 1)} (hx : x ∈ R) (j : Fin (M + 1)) (n : ℕ) :
    ℙ[P, x] (visit R j n) = 0 :=
  measure_eq_zero_of_eval_zero P x fun _ hω h0 =>
    (mem_visit.1 hω).1 0 (Nat.zero_le _) (h0 ▸ hx)

private lemma measure_visit_zero {x : Fin (M + 1)} (hx : x ∉ R) (j : Fin (M + 1)) :
    (ℙ[P, x] (visit R j 0)).toReal = if x = j then 1 else 0 := by
  split_ifs with h
  · rw [measure_congr_of_eval_zero P x (F := Set.univ) ?_, measure_univ, ENNReal.toReal_one]
    intro ω hω
    refine ⟨fun _ => Set.mem_univ ω, fun _ => mem_visit.2 ⟨fun k hk => ?_, hω.trans h⟩⟩
    rw [Nat.le_zero.1 hk, hω]
    exact hx
  · rw [measure_eq_zero_of_eval_zero P x fun ω hω h0 => h (h0.symm.trans (mem_visit.1 hω).2),
      ENNReal.toReal_zero]

/-- The first-step equation for the visits, for a start outside `R`. -/
private lemma measure_visit_succ {x : Fin (M + 1)} (hx : x ∉ R) (j : Fin (M + 1)) (n : ℕ) :
    (ℙ[P, x] (visit R j (n + 1))).toReal =
      ∑ y, P.prob x y * (ℙ[P, y] (visit R j n)).toReal := by
  rw [← measureReal_preimage_shiftPath_one P x (measurableSet_visit R j n)]
  rw [measure_congr_of_eval_zero P x (F := shiftPath 1 ⁻¹' visit R j n) fun ω hω => ?_]
  rw [Set.mem_preimage, mem_visit, mem_visit]
  simp only [shiftPath]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun k hk => h1 (1 + k) (by omega), by rwa [Nat.add_comm 1 n]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun k hk => ?_, by rwa [Nat.add_comm n 1]⟩
    rcases k with _ | k
    · rw [hω]
      exact hx
    · have := h1 k (by omega)
      rwa [Nat.add_comm 1 k] at this

private lemma tsum_lt_le (t : WithTop ℕ) :
    ∑' n : ℕ, (if (n : WithTop ℕ) < t then (1 : ℝ≥0∞) else 0) ≤ ENat.toENNReal t := by
  induction t using WithTop.recTopCoe with
  | top => exact le_top.trans_eq ENat.toENNReal_top.symm
  | coe k =>
    simp only [Nat.cast_withTop, WithTop.coe_lt_coe]
    rw [tsum_eq_sum (s := Finset.range k) fun n hn => by
      simp only [Finset.mem_range] at hn
      simp [hn]]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) fun n hn => by
      simp [Finset.mem_range.1 hn], Finset.sum_const, Finset.card_range, nsmul_one]
    exact (ENat.toENNReal_coe k).ge

/-- The expected number of visits to `j` before the entry into `R`. -/
private lemma lintegral_visits (x j : Fin (M + 1)) :
    ∫⁻ ω, ∑' n : ℕ, (if (n : WithTop ℕ) < τ[R] ω ∧ ω n = j then 1 else 0) ∂ℙ[P, x] =
      ∑' n : ℕ, ℙ[P, x] (visit R j n) := by
  have h : ∀ n : ℕ, (fun ω : ℕ → Fin (M + 1) =>
      if (n : WithTop ℕ) < τ[R] ω ∧ ω n = j then (1 : ℝ≥0∞) else 0) =
      (visit R j n).indicator 1 := fun n => by
    funext ω
    simp only [Set.indicator_apply, visit, Set.mem_ofPred_eq, Pi.one_apply]
  have h' : ∀ n : ℕ, Measurable fun ω : ℕ → Fin (M + 1) =>
      if (n : WithTop ℕ) < τ[R] ω ∧ ω n = j then (1 : ℝ≥0∞) else 0 := fun n => by
    rw [h]
    exact measurable_one.indicator (measurableSet_visit R j n)
  rw [lintegral_tsum fun n => (h' n).aemeasurable]
  refine tsum_congr fun n => ?_
  rw [h, lintegral_indicator_one (measurableSet_visit R j n)]

/-- The transition probabilities between the states outside `R`. -/
private def transient : Matrix {x // x ∉ R} {x // x ∉ R} ℝ := fun i j => P.prob i j

/-- The expected numbers of visits before the entry into `R`, read as `0` where they are
infinite. -/
private noncomputable def visits : Matrix {x // x ∉ R} {x // x ∉ R} ℝ :=
  fun i j => (∑' n : ℕ, ℙ[P, (i : Fin (M + 1))] (visit R j n)).toReal

variable (hreach : ∀ x : Fin (M + 1), x ∉ R → 0 < ℙ[P, x] {ω : ℕ → Fin (M + 1) |
  hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) (R : Set (Fin (M + 1))) 0 ω < ⊤})
include hreach

private lemma tsum_visit_lt_top (x j : Fin (M + 1)) : ∑' n : ℕ, ℙ[P, x] (visit R j n) < ⊤ := by
  obtain ⟨-, -, -, -, -, -, h⟩ := exists_measure_lt_hittingAfter_le_pow P R fun x hx =>
    hreach x (by simpa using hx)
  rw [← lintegral_visits]
  refine (lintegral_mono fun ω => ?_).trans_lt (h x)
  refine le_trans (tsum_le_tsum fun n => ?_) (tsum_lt_le _)
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd h1.1 h2
  · exact zero_le_one
  · exact le_rfl

/-- The first-step equation for the expected number of visits, for a start outside `R`, if the chain
reaches `R` with positive probability from every state outside `R`. -/
private lemma visits_eq {x : Fin (M + 1)} (hx : x ∉ R) (j : Fin (M + 1)) :
    (∑' n : ℕ, ℙ[P, x] (visit R j n)).toReal = (if x = j then 1 else 0) +
      ∑ y, P.prob x y * (∑' n : ℕ, ℙ[P, y] (visit R j n)).toReal := by
  have hfin := fun y => tsum_visit_lt_top P R hreach y j
  have hne : ∀ y n, ℙ[P, y] (visit R j n) ≠ ⊤ := fun y n => measure_ne_top _ _
  have hsum : ∀ y, Summable fun n => (ℙ[P, y] (visit R j n)).toReal := fun y =>
    ENNReal.summable_toReal (hfin y).ne
  simp only [ENNReal.tsum_toReal_eq (hne _)]
  rw [(hsum x).tsum_eq_zero_add, measure_visit_zero P R hx]
  simp only [measure_visit_succ P R hx, ← tsum_mul_left]
  rw [Summable.tsum_finsetSum fun y _ => (hsum y).mul_left _]

/-- If the chain reaches `R` with positive probability from every state outside `R`, then
`(1 - Q) N = 1` for the matrix `N` of the expected numbers of visits before the entry into `R`. -/
private lemma one_sub_mul_visits : (1 - transient P R) * visits P R = 1 := by
  ext i j
  have h := visits_eq P R hreach i.2 (j : Fin (M + 1))
  have h2 : ∑ y, P.prob i y * (∑' n : ℕ, ℙ[P, y] (visit R (j : Fin (M + 1)) n)).toReal =
      ∑ y : {x // x ∉ R}, P.prob i y *
        (∑' n : ℕ, ℙ[P, (y : Fin (M + 1))] (visit R (j : Fin (M + 1)) n)).toReal := by
    rw [sum_split R]
    refine (add_eq_right.2 (Finset.sum_eq_zero fun y _ => ?_))
    simp only [measure_visit_of_mem P R y.2, tsum_zero, ENNReal.toReal_zero, mul_zero]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply]
  simp only [visits, transient]
  rw [h, h2, add_sub_cancel_right, Matrix.one_apply]
  simp only [Subtype.ext_iff]

/-- If the chain reaches `R` with positive probability from every state outside `R`, then for
`D ⊆ R` the probabilities `h` that the first state reached in `R` lies in `D` satisfy
`(1 - Q) h = S 1_D`. -/
private lemma first_state_eq (D : Set (Fin (M + 1))) (hD : D ⊆ R) (i : {x // x ∉ R}) :
    ((1 - transient P R) *ᵥ fun j : {x // x ∉ R} =>
      (ℙ[P, (j : Fin (M + 1))] {ω | ∃ n : ℕ, τ[R] ω = n ∧ ω n ∈ D}).toReal) i =
      ∑ r : {r // r ∈ R}, P.prob i r * D.indicator 1 (r : Fin (M + 1)) := by
  obtain ⟨h1, h2, -⟩ := measure_hittingAfter_mem_unique P R D hD
    (ae_hittingAfter_lt_top P R fun x hx => hreach x (by simpa using hx))
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  refine (congrArg (· - _) (h1 i (by simpa using i.2))).trans ?_
  rw [sum_split R]
  simp only [Matrix.mulVec, dotProduct, transient]
  rw [add_sub_cancel_right]
  exact Finset.sum_congr rfl fun r _ => congrArg (P.prob i r * ·) (h2 r r.2)

end Visits

/-- **Absorption probabilities as cell-fate probabilities.** Let a finite Markov chain on cells
have its states split into a set $\mathcal R$ made absorbing (all outgoing transitions of
terminal-state cells removed) and a transient set $\mathcal T$, with transition matrix in block
form $P = \begin{pmatrix} \tilde P & 0 \\ S & Q \end{pmatrix}$, where $Q$ is the restriction to
$\mathcal T$ and $S$ holds transitions from $\mathcal T$ to $\mathcal R$. Assume every transient
state reaches $\mathcal R$ with positive probability. Then $I - Q$ is invertible, and for the
fundamental matrix $M = (I - Q)^{-1}$:

1. $M_{ij}$ is the expected number of visits to $j \in \mathcal T$ before absorption, starting
   from $i \in \mathcal T$;
2. $B = MS$ has entries
   $B_{ir} = \Pr(\text{the first state of } \mathcal R \text{ reached is } r \mid X_0 = i)$, and
   each row of $B$ sums to $1$.

If $\mathcal R$ is partitioned into terminal index sets $R_1, \dots, R_{n_t}$, the fate
probability of transient cell $i$ towards terminal state $t$ is $F_{it} = \sum_{r \in R_t} B_{ir}$,
with $F_{it} \ge 0$ and $\sum_{t=1}^{n_t} F_{it} = 1$; it is the probability that the chain started
at $i$ is first absorbed in $R_t$, and in block form $(I - Q) F_{\cdot t} = S \mathbf 1_{R_t}$.

Conventions: the states are `Fin (M + 1)` and `P` is a `StochasticMatrix M`; the chain started at
`x` is the canonical path-space law `markovChainMeasure (finiteChainKernel P) (Measure.dirac x)`,
written `μ x`, with coordinate process `ω ↦ ω n`. $\mathcal R$ is the finset `R`, made absorbing by
`P.prob r r = 1`, and $\mathcal T$ is its complement, the subtype `{x // x ∉ R}`. The absorption
time is the first entry time `τ` of the chain into `R` (`hittingAfter`, with value `⊤` when `R` is
never entered), and the visits to `j` before absorption are the times `n < τ` with `ω n = j`. The
expectation is a `lintegral`, read in `ℝ` with `ENNReal.toReal`. The fundamental matrix is the
matrix inverse `(1 - Q)⁻¹`. The partition is a labelling `t` of the states of `R` by `Fin nt`, with
$R_k$ the states labelled `k`.

Source: as stated on the repository page `graph/roadmap/Biology/bioinformatics/`
`statistical-models-of-genomic-data/zinb-wave-factor-model-for-single-cell-counts/`
`single-cell-and-bulk-expression-analysis/markov-chain-cell-fate-mapping/`
`absorption-probabilities-as-cell-fate-probabilities.md`, which credits [M. Lange, V. Bergen,
M. Klein, et al., *CellRank for directed single-cell fate mapping* (Methods, Absorption
probabilities disclose cell fates, Computing absorption probabilities, Theorem 1 and
Quantifying multilineage potential through fate probabilities)][lange2022cellrank]
(not read; unverified). -/
public theorem absorption_fundamentalMatrix {M : ℕ} (P : StochasticMatrix M)
    (R : Finset (Fin (M + 1))) (hR : ∀ r ∈ R, P.prob r r = 1)
    (hreach : ∀ x ∉ R, 0 < markovChainMeasure (finiteChainKernel P) (Measure.dirac x)
      {ω | hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) (R : Set (Fin (M + 1))) 0 ω < ⊤}) :
    let μ : Fin (M + 1) → Measure (ℕ → Fin (M + 1)) :=
      fun x => markovChainMeasure (finiteChainKernel P) (Measure.dirac x)
    let τ := hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) (R : Set (Fin (M + 1))) 0
    let Q : Matrix {x // x ∉ R} {x // x ∉ R} ℝ := fun i j => P.prob i j
    let S : Matrix {x // x ∉ R} {r // r ∈ R} ℝ := fun i r => P.prob i r
    let B := (1 - Q)⁻¹ * S
    IsUnit (1 - Q) ∧
      (∀ i j, (1 - Q)⁻¹ i j = (∫⁻ ω, ∑' n : ℕ,
        (if (n : WithTop ℕ) < τ ω ∧ ω n = j then 1 else 0) ∂μ i).toReal) ∧
      (∀ i r, B i r = (μ i {ω | ∃ n : ℕ, τ ω = n ∧ ω n = r}).toReal) ∧
      (∀ i, ∑ r, B i r = 1) ∧
      ∀ (nt : ℕ) (t : {r // r ∈ R} → Fin nt),
        let F : Matrix {x // x ∉ R} (Fin nt) ℝ := fun i k => ∑ r with t r = k, B i r
        (∀ i k, 0 ≤ F i k) ∧ (∀ i, ∑ k, F i k = 1) ∧
          (∀ i k, F i k = (μ i {ω | ∃ n : ℕ, τ ω = n ∧
            ∃ r : {r // r ∈ R}, ω n = r ∧ t r = k}).toReal) ∧
          (1 - Q) * F = S * Matrix.of fun r k => if t r = k then (1 : ℝ) else 0 := by
  have _ := hR
  intro μ τ Q S B
  have hN : (1 - Q) * visits P R = 1 := one_sub_mul_visits P R hreach
  have hunit : IsUnit (1 - Q) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hN)
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hunit
  have hinv : (1 - Q)⁻¹ = visits P R := Matrix.inv_eq_right_inv hN
  -- a vector is determined by its product with `1 - Q`
  have hsolve : ∀ f g : {x // x ∉ R} → ℝ, (1 - Q) *ᵥ f = g → (1 - Q)⁻¹ *ᵥ g = f :=
    fun f g h => by
      rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  -- the probability that the first state reached in `R` lies in `D`
  have hD : ∀ (D : Set (Fin (M + 1))), D ⊆ R → ∀ i : {x // x ∉ R},
      (μ i {ω | ∃ n : ℕ, τ ω = n ∧ ω n ∈ D}).toReal =
        ∑ r : {r // r ∈ R}, B i r * D.indicator 1 (r : Fin (M + 1)) := by
    intro D hDR i
    have h1 := hsolve (fun j => (μ j {ω | ∃ n : ℕ, τ ω = n ∧ ω n ∈ D}).toReal)
      (S *ᵥ fun r : {r // r ∈ R} => D.indicator 1 (r : Fin (M + 1)))
      (funext fun i => first_state_eq P R hreach D hDR i)
    rw [Matrix.mulVec_mulVec] at h1
    exact (congrFun h1 i).symm
  have hrow : ∀ i, ∑ r, B i r = 1 := fun i => by
    have h1 := hsolve (fun _ => 1) (S *ᵥ fun _ => 1) (funext fun i => by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, sub_eq_iff_eq_add]
      simp only [Matrix.mulVec, dotProduct, mul_one]
      rw [← P.row_sum i, sum_split R])
    rw [Matrix.mulVec_mulVec] at h1
    have h2 := congrFun h1 i
    simpa only [Matrix.mulVec, dotProduct, mul_one] using h2
  have hset : ∀ (i : {x // x ∉ R}) (r : {r // r ∈ R}),
      B i r = (μ i {ω | ∃ n : ℕ, τ ω = n ∧ ω n = r}).toReal := fun i r => by
    refine Eq.trans ?_ (hD {(r : Fin (M + 1))} (Set.singleton_subset_iff.2 r.2) i).symm
    rw [Finset.sum_eq_single r (fun r' _ hr' => ?_) fun h => absurd (Finset.mem_univ r) h]
    · simp
    · rw [Set.indicator_of_notMem (fun h => hr' (Subtype.ext h)), mul_zero]
  refine ⟨hunit, fun i j => ?_, hset, hrow, fun nt t => ?_⟩
  · rw [hinv]
    exact congrArg ENNReal.toReal (lintegral_visits P R i j).symm
  · intro F
    refine ⟨fun i k => ?_, fun i => ?_, fun i k => ?_, ?_⟩
    · refine Finset.sum_nonneg fun r _ => ?_
      rw [hset]
      exact ENNReal.toReal_nonneg
    · rw [← hrow i]
      exact Finset.sum_fiberwise _ _ _
    · refine Eq.trans ?_ (hD {y | ∃ r : {r // r ∈ R}, y = r ∧ t r = k} ?_ i).symm
      · simp only [F]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases h : t r = k
        · have h1 : (r : Fin (M + 1)) ∈
              {y : Fin (M + 1) | ∃ r : {r // r ∈ R}, y = r ∧ t r = k} := ⟨r, rfl, h⟩
          rw [ite_eq_left h, Set.indicator_of_mem h1, Pi.one_apply, mul_one]
        · rw [ite_eq_right h, Set.indicator_of_notMem, mul_zero]
          rintro ⟨r', h1, h2⟩
          exact h (Subtype.ext h1 ▸ h2)
      · rintro y ⟨r, rfl, -⟩
        exact r.2
    · have hF : F = B * Matrix.of fun r k => if t r = k then (1 : ℝ) else 0 := by
        ext i k
        simp only [F, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_filter]
      rw [hF, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
        Matrix.one_mul]

end WantedExt.Biology.AbsorptionFateProbabilities
