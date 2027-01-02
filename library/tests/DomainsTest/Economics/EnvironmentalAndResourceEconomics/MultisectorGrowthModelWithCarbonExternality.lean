/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.EnvironmentalAndResourceEconomics.MultisectorGrowthModelWithCarbonExternality
import Mathlib.Tactic

/-!
# Tests for the multisector growth model with a carbon externality

A feasible two-state economy and its planner's solution. There are three energy types with
`I_g = 3`: types `0` and `1` (the source's sectors `1` and `2`) are dirty and type `2` is clean.
The two states are equally likely and revealed at date `1`. Each energy sector extracts half of
its remaining finite stock `R_{i0} = i + 1` every period, so energy is produced in every period
from finite reserves. The final good is `e^{-γ_t (S - 280)} (N + E_1 + E_2 + E_3)`, with a damage
parameter that is larger in one state from date `1` on, labour `1`, capital fully depreciating,
and a causal carbon cycle with a permanent and a decaying share, `1 - d_s = 1/5 + (4/5) (1/2)^s`,
counted from industrialization at date `-1`. Nothing is saved, so saving uses no information.
Consuming all output solves the planner's problem.

* The carbon sensitivity of each dirty source three periods on is `1 - d_3 = 3/10`.
* The two dirty sources have the same, strictly positive, marginal externality damage at date `0`.
-/

namespace DomainsTest.Economics.EnvironmentalAndResourceEconomics
namespace MultisectorGrowthModelWithCarbonExternality

open MeasureTheory Domains.Economics.EnvironmentalAndResourceEconomics

/-- The carbon cycle `d_s = 4/5 - (4/5) (1/2)^s`, so `1 - d_s = 1/5 + (4/5) (1/2)^s ∈ (0, 1]`. -/
noncomputable def dTest (s : ℕ) : ℝ := 4 / 5 - 4 / 5 * (1 / 2) ^ s

lemma dTest_mem (s : ℕ) : dTest s ∈ Set.Icc 0 1 := by
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ s := by positivity
  have h1 : ((1 : ℝ) / 2) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold dTest
  constructor <;> nlinarith

/-- One unit of fossil emissions at date `-1`. -/
def pastTest (_k : ℕ) : ℝ := 1

/-- Energy of type `i` produced at date `t`: half of the remaining stock `(i + 1) (1/2)^t`. -/
noncomputable def ETest (t : ℕ) (i : Fin 3) : ℝ := ((i : ℝ) + 1) * (1 / 2) ^ (t + 1)

/-- The damage parameter: `1/50` from date `1` on in state `true`, `1/100` otherwise. -/
noncomputable def γTest (t : ℕ) (ω : Bool) : ℝ := if t ≠ 0 ∧ ω then 1 / 50 else 1 / 100

/-- The final-good technology without damages: labour and energy produce one-for-one. -/
def FtildeTest (_t : ℕ) (_ω : Bool) (_K N : ℝ) (E : Fin 3 → ℝ) : ℝ := N + ∑ j, E j

/-- The carbon stock of the energy path `ETest`. -/
noncomputable def STest (t : ℕ) : ℝ :=
  linearCarbonCycle 280 dTest 1 pastTest (fossilEmissions 3 fun τ i => ETest τ i) t

/-- Consumption: all of output. -/
noncomputable def CTest (t : ℕ) (ω : Bool) : ℝ :=
  Real.exp (-γTest t ω * (STest t - 280)) * FtildeTest t ω 0 1 (ETest t)

/-- The states are revealed at date `1`. -/
def ℱTest : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq t := if t = 0 then ⊥ else inferInstance
  mono' s t hst := by
    by_cases hs : s = 0
    · simp [hs]
    · have ht : t ≠ 0 := by omega
      simp [hs, ht]
  le' t := by
    by_cases ht : t = 0
    · simp [ht]
    · simp [ht]

/-- The two states are equally likely. -/
noncomputable def μTest : Measure Bool :=
  (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure μTest := ⟨by
  rw [μTest, _root_.smul_apply, _root_.add_apply, measure_univ, measure_univ,
    one_add_one_eq_two, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- The test economy. -/
noncomputable def MTest : MultisectorCarbonEconomy Bool 3 where
  μ := μTest
  isProbabilityMeasure := inferInstance
  ℱ := ℱTest
  β := 24 / 25
  discount_mem := by norm_num
  U := Real.log
  δ := 1
  F0 t ω K N E S := Real.exp (-γTest t ω * (S - 280)) * FtildeTest t ω K N E
  F _ _ _ _ _ _ R := R / 2
  N _ _ := 1
  K₀ := 0
  R₀ i := (i : ℝ) + 1
  Ig := 3
  carbon := linearCarbonCycle 280 dTest 1 pastTest
  carbon_causal e₁ e₂ t h := by
    simp only [linearCarbonCycle]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s ≤ t
    · simp only [hs, ↓reduceIte, h (t - s) (Nat.sub_le t s)]
    · simp only [hs, ↓reduceIte]

/-- The allocation that consumes all output, puts all labour and energy into the final good and
invests nothing. -/
noncomputable def aTest : Allocation Bool 3 where
  C := CTest
  K _ _ := 0
  K0 _ _ := 0
  N0 _ _ := 1
  E0 t _ := ETest t
  Ks _ _ _ := 0
  Ns _ _ _ := 0
  Ein _ _ _ _ := 0
  E t _ := ETest t
  R t _ i := ((i : ℝ) + 1) * (1 / 2) ^ t

instance : IsProbabilityMeasure MTest.μ := MTest.isProbabilityMeasure

private lemma output_aTest (t : ℕ) (ω : Bool) : output MTest aTest t ω = CTest t ω := rfl

private lemma fossil_ETest :
    (fossilEmissions 3 fun τ i => ETest τ i) = fun τ => 3 * (1 / 2 : ℝ) ^ (τ + 1) := by
  funext τ
  simp [fossilEmissions, Finset.sum_filter, Fin.sum_univ_three, ETest]
  ring

private lemma sum_ETest (t : ℕ) : ∑ j, ETest t j = 6 * (1 / 2) ^ (t + 1) := by
  simp [Fin.sum_univ_three, ETest]
  ring

private lemma geom_half (n : ℕ) :
    ∑ τ ∈ Finset.range n, (1 / 2 : ℝ) ^ (τ + 1) = 1 - (1 / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private lemma STest_eq (t : ℕ) : STest t - 280 = ∑ s ∈ Finset.range (t + 1 + 1),
    (1 - dTest s) * if s ≤ t then 3 * (1 / 2 : ℝ) ^ (t - s + 1) else 1 := by
  simp only [STest, linearCarbonCycle, fossil_ETest, pastTest, add_sub_cancel_left]

private lemma sum_emissions (t : ℕ) : ∑ s ∈ Finset.range (t + 1 + 1),
    (if s ≤ t then 3 * (1 / 2 : ℝ) ^ (t - s + 1) else 1) = 3 * (1 - (1 / 2) ^ (t + 1)) + 1 := by
  rw [Finset.sum_range_succ]
  have hA : ∑ s ∈ Finset.range (t + 1), (if s ≤ t then 3 * (1 / 2 : ℝ) ^ (t - s + 1) else 1) =
      ∑ s ∈ Finset.range (t + 1), 3 * (1 / 2 : ℝ) ^ (t - s + 1) :=
    Finset.sum_congr rfl fun s hs => by simp [Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)]
  have hB := Finset.sum_range_reflect (fun τ => 3 * (1 / 2 : ℝ) ^ (τ + 1)) (t + 1)
  simp only [Nat.add_sub_cancel] at hB
  have hC : ¬t + 1 ≤ t := by omega
  rw [hA, hB, ← Finset.mul_sum, geom_half]
  simp [hC]

/-- The carbon stock stays within `4` units above the pre-industrial stock. -/
private lemma STest_bounds (t : ℕ) : 0 ≤ STest t - 280 ∧ STest t - 280 ≤ 4 := by
  have hx : ∀ s, (0 : ℝ) ≤ if s ≤ t then 3 * (1 / 2 : ℝ) ^ (t - s + 1) else 1 := by
    intro s
    split_ifs
    · positivity
    · norm_num
  have hpow : (0 : ℝ) ≤ (1 / 2) ^ (t + 1) := by positivity
  rw [STest_eq]
  refine ⟨Finset.sum_nonneg fun s _ => mul_nonneg (by linarith [(dTest_mem s).2]) (hx s), ?_⟩
  calc _ ≤ ∑ s ∈ Finset.range (t + 1 + 1),
        (if s ≤ t then 3 * (1 / 2 : ℝ) ^ (t - s + 1) else 1) := by
        refine Finset.sum_le_sum fun s _ => ?_
        have h1 := (dTest_mem s).1
        have h2 := (dTest_mem s).2
        have h3 := hx s
        nlinarith
    _ ≤ 4 := by rw [sum_emissions]; linarith

private lemma γTest_bounds (t : ℕ) (ω : Bool) : 0 ≤ γTest t ω ∧ γTest t ω ≤ 1 / 50 := by
  unfold γTest
  split_ifs <;> norm_num

private lemma CTest_pos (t : ℕ) (ω : Bool) : 0 < CTest t ω := by
  unfold CTest FtildeTest
  rw [sum_ETest]
  positivity

/-- Consumption has a bounded logarithm. -/
private lemma abs_log_CTest (t : ℕ) (ω : Bool) : |Real.log (CTest t ω)| ≤ 6 := by
  obtain ⟨hS0, hS4⟩ := STest_bounds t
  obtain ⟨hγ0, hγ1⟩ := γTest_bounds t ω
  have hpow : (0 : ℝ) ≤ (1 / 2) ^ (t + 1) := by positivity
  have hpow1 : ((1 : ℝ) / 2) ^ (t + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hy : 0 < 1 + 6 * ((1 : ℝ) / 2) ^ (t + 1) := by positivity
  have hlog : Real.log (CTest t ω) =
      -γTest t ω * (STest t - 280) + Real.log (1 + 6 * (1 / 2) ^ (t + 1)) := by
    unfold CTest FtildeTest
    rw [sum_ETest, Real.log_mul (Real.exp_pos _).ne' hy.ne', Real.log_exp]
  have hl0 : 0 ≤ Real.log (1 + 6 * ((1 : ℝ) / 2) ^ (t + 1)) := Real.log_nonneg (by linarith)
  have hl1 : Real.log (1 + 6 * ((1 : ℝ) / 2) ^ (t + 1)) ≤ 6 * (1 / 2) ^ (t + 1) := by
    have := Real.log_le_sub_one_of_pos hy
    linarith
  have hγS : 0 ≤ γTest t ω * (STest t - 280) := mul_nonneg hγ0 hS0
  have hγS' : γTest t ω * (STest t - 280) ≤ 1 / 50 * 4 :=
    mul_le_mul hγ1 hS4 hS0 (by norm_num)
  rw [hlog, abs_le]
  constructor <;> linarith

private lemma measurable_ℱTest {β : Type*} [MeasurableSpace β] (t : ℕ) (f : Bool → β)
    (hf : t = 0 → ∀ ω, f ω = f true) : Measurable[ℱTest t] f := by
  by_cases ht : t = 0
  · have hfc : f = fun _ => f true := funext (hf ht)
    rw [hfc]
    exact measurable_const
  · have h : ℱTest.seq t = (inferInstance : MeasurableSpace Bool) := by simp [ℱTest, ht]
    show Measurable[ℱTest.seq t] f
    rw [h]
    exact measurable_of_finite f

private lemma feasible_aTest : IsFeasible MTest aTest where
  adapted t := by
    refine ⟨measurable_ℱTest t _ fun ht ω => ?_, measurable_const, measurable_const,
      measurable_const, measurable_const, measurable_const, measurable_const, measurable_const,
      measurable_const, measurable_const⟩
    subst ht
    cases ω <;> simp [aTest, CTest, γTest, FtildeTest]
  saving_adapted _ := measurable_const
  capital_zero _ := rfl
  stock_zero _ := by funext i; simp [aTest, MTest]
  budget t ω := by
    show CTest t ω + 0 = output MTest aTest t ω + (1 - 1) * 0
    rw [output_aTest]
    ring
  energy t ω i := by
    simp only [aTest, MTest, ETest, pow_succ]
    ring
  energy_nonneg t ω i := by simp only [aTest, ETest]; positivity
  stock_succ t ω i := by
    simp only [aTest, ETest, pow_succ]
    ring
  stock_nonneg t ω i := by simp only [aTest]; positivity
  capital_clear _ _ := by simp [aTest]
  labour_clear _ _ := by simp [aTest, MTest]
  energy_clear _ _ _ := by simp [aTest]
  consumption_pos := CTest_pos
  inputs_nonneg t ω := by
    refine ⟨le_rfl, zero_le_one, fun j => ?_, fun i => ⟨le_rfl, le_rfl, fun j => le_rfl⟩⟩
    simp only [aTest, ETest]
    positivity

private lemma summable_utility_aTest (ω : Bool) :
    Summable fun t => MTest.β ^ t * MTest.U (aTest.C t ω) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 24 / 25) (by norm_num)).mul_left 6)
    fun t => ?_
  show ‖(24 / 25 : ℝ) ^ t * Real.log (CTest t ω)‖ ≤ 6 * (24 / 25) ^ t
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
    abs_of_pos (by norm_num : (0 : ℝ) < 24 / 25), mul_comm 6]
  exact mul_le_mul_of_nonneg_left (abs_log_CTest t ω) (by positivity)

/-- Every feasible allocation extracts exactly `aTest`'s energy. -/
private lemma feasible_E {b : Allocation Bool 3} (hb : IsFeasible MTest b) (t : ℕ) (ω : Bool) :
    b.E t ω = ETest t ∧ b.R t ω = aTest.R t ω := by
  have hR : ∀ t, b.R t ω = aTest.R t ω := by
    intro t
    induction t with
    | zero =>
      rw [hb.stock_zero]
      funext i
      simp [aTest, MTest]
    | succ t ih =>
      funext i
      rw [hb.stock_succ, hb.energy]
      show b.R t ω i - b.R t ω i / 2 = _
      rw [ih]
      simp only [aTest, pow_succ]
      ring
  refine ⟨?_, hR t⟩
  funext i
  rw [hb.energy]
  show b.R t ω i / 2 = _
  rw [hR]
  simp only [aTest, ETest, pow_succ]
  ring

/-- Every feasible allocation consumes at most `aTest`'s consumption. -/
private lemma feasible_C_le {b : Allocation Bool 3} (hb : IsFeasible MTest b) (t : ℕ)
    (ω : Bool) : b.C t ω ≤ CTest t ω := by
  have hS : carbonStock MTest b t ω = STest t := by
    have : (fun τ => b.E τ ω) = fun τ i => ETest τ i := by
      funext τ i
      rw [(feasible_E hb τ ω).1]
    simp only [carbonStock, this]
    rfl
  have hK : 0 ≤ b.K (t + 1) ω := by
    rw [← hb.capital_clear]
    obtain ⟨h1, -, -, h4⟩ := hb.inputs_nonneg (t + 1) ω
    exact add_nonneg h1 (Finset.sum_nonneg fun i _ => (h4 i).1)
  have hN : b.N0 t ω ≤ 1 := by
    have := hb.labour_clear t ω
    have h0 : 0 ≤ ∑ i, b.Ns t ω i :=
      Finset.sum_nonneg fun i _ => ((hb.inputs_nonneg t ω).2.2.2 i).2.1
    change b.N0 t ω + ∑ i, b.Ns t ω i = 1 at this
    linarith
  have hE : ∀ j, b.E0 t ω j ≤ ETest t j := by
    intro j
    have := hb.energy_clear t ω j
    rw [(feasible_E hb t ω).1] at this
    have h0 : 0 ≤ ∑ i, b.Ein t ω i j :=
      Finset.sum_nonneg fun i _ => ((hb.inputs_nonneg t ω).2.2.2 i).2.2 j
    linarith
  have hY : output MTest b t ω ≤ CTest t ω := by
    show Real.exp (-γTest t ω * (carbonStock MTest b t ω - 280)) *
        FtildeTest t ω (b.K0 t ω) (b.N0 t ω) (b.E0 t ω) ≤ _
    rw [hS]
    unfold CTest FtildeTest
    exact mul_le_mul_of_nonneg_left (add_le_add hN (Finset.sum_le_sum fun j _ => hE j))
      (Real.exp_pos _).le
  have hbud := hb.budget t ω
  change b.C t ω + b.K (t + 1) ω = output MTest b t ω + (1 - 1) * b.K t ω at hbud
  linarith

private lemma planner_aTest : IsPlannerSolution MTest aTest where
  feasible := feasible_aTest
  summable := Filter.Eventually.of_forall summable_utility_aTest
  integrable := Integrable.of_finite
  optimal b hb hbs hbi := by
    refine condExp_mono hbi Integrable.of_finite ?_
    filter_upwards [hbs] with ω hω
    refine hω.tsum_le_tsum (fun t => ?_) (summable_utility_aTest ω)
    show (24 / 25 : ℝ) ^ t * Real.log (b.C t ω) ≤ (24 / 25) ^ t * Real.log (CTest t ω)
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (hb.consumption_pos t ω) (feasible_C_le hb t ω)) (by positivity)

/-- Each dirty source's carbon sensitivity to emissions three periods earlier is
`1 - d_3 = 1/5 + (4/5)(1/8) = 3/10`, in every state and at every date. -/
example (t : ℕ) (ω : Bool) (i : Fin 3) (hi : (i : ℕ) + 1 < 3) :
    HasDerivAt (perturbedCarbonStock MTest aTest i t 3 ω) (3 / 10) 0 := by
  have h := ((marginalExternalityDamage_dirty_source MTest aTest planner_aTest).2 γTest 280
    FtildeTest dTest 1 pastTest dTest_mem rfl (fun _ _ _ _ _ _ => rfl) rfl i hi).1 t 3 ω
  convert h using 1
  norm_num [dTest]

/-- The specialized marginal externality damage series of `aTest` at date `0`. -/
noncomputable def XTest (ω : Bool) : ℝ :=
  ∑' j, MTest.β ^ j * (aTest.C 0 ω / aTest.C (0 + j) ω) * γTest (0 + j) ω *
    output MTest aTest (0 + j) ω * (1 - dTest j)

private lemma term_XTest (j : ℕ) (ω : Bool) :
    MTest.β ^ j * (aTest.C 0 ω / aTest.C (0 + j) ω) * γTest (0 + j) ω *
      output MTest aTest (0 + j) ω * (1 - dTest j) =
      (24 / 25 : ℝ) ^ j * (CTest 0 ω * γTest j ω * (1 - dTest j)) := by
  rw [zero_add, output_aTest]
  show (24 / 25 : ℝ) ^ j * (CTest 0 ω / CTest j ω) * γTest j ω * CTest j ω * (1 - dTest j) = _
  field_simp [(CTest_pos j ω).ne']

private lemma term_nonneg (j : ℕ) (ω : Bool) :
    0 ≤ (24 / 25 : ℝ) ^ j * (CTest 0 ω * γTest j ω * (1 - dTest j)) := by
  have := (γTest_bounds j ω).1
  have := (CTest_pos 0 ω).le
  have : 0 ≤ 1 - dTest j := by linarith [(dTest_mem j).2]
  positivity

private lemma summable_XTest (ω : Bool) :
    Summable fun j => MTest.β ^ j * (aTest.C 0 ω / aTest.C (0 + j) ω) * γTest (0 + j) ω *
      output MTest aTest (0 + j) ω * (1 - dTest j) := by
  simp only [term_XTest]
  refine Summable.of_nonneg_of_le (fun j => term_nonneg j ω) (fun j => ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 24 / 25) (by norm_num)).mul_right
      (CTest 0 ω * (1 / 50)))
  obtain ⟨hγ0, hγ1⟩ := γTest_bounds j ω
  have hd := dTest_mem j
  have hC := (CTest_pos 0 ω).le
  have h1 : γTest j ω * (1 - dTest j) ≤ 1 / 50 := by nlinarith [hd.1, hd.2]
  have h2 : CTest 0 ω * γTest j ω * (1 - dTest j) ≤ CTest 0 ω * (1 / 50) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hC
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The series is at least its date-`0` term `γ_0 C_0 = C_0 / 100`. -/
private lemma XTest_ge (ω : Bool) : CTest 0 true / 100 ≤ XTest ω := by
  have h := (summable_XTest ω).le_tsum 0 fun j _ => by rw [term_XTest]; exact term_nonneg j ω
  have hC0 : CTest 0 ω = CTest 0 true := by cases ω <;> simp [CTest, γTest, FtildeTest]
  have hγ0 : γTest 0 ω = 1 / 100 := by simp [γTest]
  have hd0 : dTest 0 = 0 := by simp [dTest]
  rw [term_XTest, hC0, hγ0, hd0, pow_zero] at h
  unfold XTest
  linarith

/-- The two dirty sources have the same marginal externality damage at date `0`, and it is
strictly positive in both states. -/
example : ∃ Λ : Bool → ℝ, (∀ ω, 0 < Λ ω) ∧ IsMarginalExternalityDamage MTest aTest 0 0 Λ ∧
    IsMarginalExternalityDamage MTest aTest 1 0 Λ := by
  have hmain := marginalExternalityDamage_dirty_source MTest aTest planner_aTest
  have hspec := (hmain.2 γTest 280 FtildeTest dTest 1 pastTest dTest_mem rfl
    (fun _ _ _ _ _ _ => rfl) rfl 0 (by decide)).2 0
  have hint : Integrable XTest MTest.μ := Integrable.of_finite
  have h0 : IsMarginalExternalityDamage MTest aTest 0 0 (condExp (MTest.ℱ 0) MTest.μ XTest) :=
    (hspec _).2 ⟨Filter.Eventually.of_forall summable_XTest, hint, Filter.EventuallyEq.rfl⟩
  refine ⟨condExp (MTest.ℱ 0) MTest.μ XTest, fun ω => ?_, h0,
    ((hmain.1 0 1 (by decide) (by decide)).2 0 _).1 h0⟩
  have hbot : MTest.ℱ 0 = ⊥ := rfl
  rw [hbot, condExp_bot]
  have := integral_mono (integrable_const (CTest 0 true / 100)) hint XTest_ge
  simp only [integral_const, probReal_univ, one_smul] at this
  have hpos := CTest_pos 0 true
  linarith

end MultisectorGrowthModelWithCarbonExternality
end DomainsTest.Economics.EnvironmentalAndResourceEconomics
