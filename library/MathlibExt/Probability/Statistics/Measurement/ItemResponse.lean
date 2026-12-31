/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Sufficiency.Discrete
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Fintype.BigOperators

/-!
# Item response theory: Rasch sufficiency, 2PL affine maps, graded response

This module combines three item-response contracts.

D03.3 Finite Rasch model with local independence. Total score is sufficient
for person ability given fixed item difficulties (Mair and Hatzinger 2007,
Section 3.1), proved by the factorization theorem.

D06.2 Two-parameter logistic (2PL) affine invariance. The law is unchanged
under ability rescaling `θ ↦ A * θ + B` with matching slope and difficulty
maps (Weeks 2010, (7), (8a), (8b)). The algebra needs only `A ≠ 0`. A
positive-scale version keeps discriminations positive. One anchor item pins
`A = 1` and `B = 0`.

D06.3 Graded-response model. Cumulative probabilities follow Weeks 2010,
(2); category probabilities follow Weeks 2010, (3). Categories are shifted
down by one relative to Weeks. Sums telescope to one. Nonnegativity needs
`0 ≤ a` with ordered thresholds; positivity needs strict versions.

Logistic metric: every model here uses the scaling constant `D = 1`.
Weeks (2010) writes the logistic argument as `D * a * (θ - b)`, in (1) for
the dichotomous models and in (2) for the graded model; the common choice
`D = 1.7` approximates the normal ogive and gives different probabilities
for the same parameters. The `D`-scaled model with discriminations `a` is the
model here with discriminations `D * a`.

We do not claim identification of the 2PL parameters from the law.
Identification is addressed only within affine maps.

References:

* Mair and Hatzinger (2007), extended Rasch modeling.
* J. P. Weeks, *plink: An R package for linking mixed-format tests using
  IRT-based methods*, Journal of Statistical Software 35(12) (2010),
  DOI 10.18637/jss.v035.i12, Section 2, Equations (1), (2), (3), (7), (8a),
  (8b).
* Rizopoulos, JSS v017 i05, DOI 10.18637/jss.v017.i05.
-/

namespace MathlibExt.Probability.Statistics.Measurement

@[expose]
public section

/-- Locally independent binary responses with success probabilities `q`. -/
noncomputable def localIndepPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    PMF (ι → Bool) :=
  PMF.ofFintype (fun x => ∏ i, (if x i then ENNReal.ofReal (q i)
    else ENNReal.ofReal (1 - q i))) (by
    have hfac : (∑ x : ι → Bool, ∏ i, (if x i
      then ENNReal.ofReal (q i) else ENNReal.ofReal (1 - q i)))
      = ∏ i, ∑ b : Bool, (if b then ENNReal.ofReal (q i)
        else ENNReal.ofReal (1 - q i)) := by
      have h := Finset.sum_prod_piFinset (ι := ι) (κ := Bool)
        (s := Finset.univ)
        (fun i b => if b then ENNReal.ofReal (q i)
          else ENNReal.ofReal (1 - q i))
      rw [Fintype.piFinset_univ] at h
      exact h
    rw [hfac]
    refine Finset.prod_eq_one (fun i _ => ?_)
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    have h1 : 0 ≤ q i := hq0 i
    have h2 : 0 ≤ 1 - q i := sub_nonneg.mpr (hq1 i)
    have heq : q i + (1 - q i) = 1 := by ring
    rw [← ENNReal.ofReal_add h1 h2, heq, ENNReal.ofReal_one])

/-- Mass of a response pattern under locally independent binary responses. -/
theorem localIndepPMF_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (x : ι → Bool) :
    localIndepPMF q hq0 hq1 x
      = ∏ i, (if x i then ENNReal.ofReal (q i)
        else ENNReal.ofReal (1 - q i)) := by
  exact rfl

/-- Raw score: the number of correct responses. -/
def totalScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → Bool) : ℕ :=
  (Finset.univ.filter (fun i => x i = true)).card

/-- Rasch model with fixed item difficulties `b`, indexed by ability `θ`. -/
noncomputable def raschPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (θ : ℝ) : PMF (ι → Bool) :=
  localIndepPMF (fun i => Real.sigmoid (θ - b i))
    (fun i => le_of_lt (Real.sigmoid_pos (θ - b i)))
    (fun i => le_of_lt (Real.sigmoid_lt_one (θ - b i)))

/-- Mass of a response pattern under the Rasch model. -/
theorem raschPMF_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (θ : ℝ) (x : ι → Bool) :
    raschPMF b θ x = ∏ i, (if x i
      then ENNReal.ofReal (Real.sigmoid (θ - b i))
      else ENNReal.ofReal (1 - Real.sigmoid (θ - b i))) := by
  exact rfl

/-- Two-parameter logistic model with discriminations `a` and difficulties `b`,
in the logistic metric `D = 1` (Weeks 2010, (1), with no lower asymptote and
`D = 1`). -/
noncomputable def twoPLPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (θ : ℝ) : PMF (ι → Bool) :=
  localIndepPMF (fun i => Real.sigmoid (a i * (θ - b i)))
    (fun i => le_of_lt (Real.sigmoid_pos (a i * (θ - b i))))
    (fun i => le_of_lt (Real.sigmoid_lt_one (a i * (θ - b i))))

/-- Mass of a response pattern under the two-parameter logistic model. -/
theorem twoPLPMF_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (θ : ℝ) (x : ι → Bool) :
    twoPLPMF a b θ x = ∏ i, (if x i
      then ENNReal.ofReal (Real.sigmoid (a i * (θ - b i)))
      else ENNReal.ofReal (1 - Real.sigmoid (a i * (θ - b i)))) := by
  exact rfl

/-- The Rasch model is the two-parameter model with all discriminations one. -/
theorem raschPMF_eq_twoPLPMF_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (θ : ℝ) :
    raschPMF b θ = twoPLPMF (fun _ => 1) b θ := by
  ext x
  simp only [raschPMF_apply, twoPLPMF_apply, one_mul]

private theorem raschPMF_factor_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (x : ι → Bool) (θ : ℝ) :
    raschPMF b θ x
      = (ENNReal.ofReal (Real.exp (θ * (totalScore x : ℝ)))
        * ∏ i, ENNReal.ofReal ((1 + Real.exp (θ - b i))⁻¹))
        * ENNReal.ofReal (Real.exp
          (-∑ i ∈ Finset.univ.filter (fun i => x i = true), b i)) := by
  rw [raschPMF_apply]
  have hmass (i : ι) : (if x i then ENNReal.ofReal (Real.sigmoid (θ - b i))
      else ENNReal.ofReal (1 - Real.sigmoid (θ - b i)))
      = ENNReal.ofReal ((1 + Real.exp (θ - b i))⁻¹) *
        (if x i then ENNReal.ofReal (Real.exp (θ - b i)) else 1) := by
    split
    · rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simpa only [Real.sigmoid_def, neg_neg] using
        (Real.sigmoid_mul_rexp_neg (-(θ - b i))).symm
    · rw [← Real.sigmoid_neg, Real.sigmoid_def, neg_neg, mul_one]
  rw [Finset.prod_congr rfl (fun i _ => hmass i), Finset.prod_mul_distrib,
    ← Finset.prod_filter, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.exp_nonneg _),
    ← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_comm _ θ, sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  unfold totalScore
  ac_rfl

/-- The Rasch likelihood factors through the raw score: the first factor sees
the data only through `totalScore x`, and the second is free of `θ`. -/
theorem raschPMF_factorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) :
    ∃ (g : ℕ → ℝ → ENNReal) (h : (ι → Bool) → ENNReal),
      ∀ (x : ι → Bool) (θ : ℝ),
        raschPMF b θ x = g (totalScore x) θ * h x :=
  ⟨fun s θ => ENNReal.ofReal (Real.exp (θ * s))
    * ∏ i, ENNReal.ofReal ((1 + Real.exp (θ - b i))⁻¹),
    fun x => ENNReal.ofReal (Real.exp
      (-∑ i ∈ Finset.univ.filter (fun i => x i = true), b i)),
    fun x θ => raschPMF_factor_eq b x θ⟩

/-- The raw score is sufficient for ability in the Rasch model with fixed
difficulties (Mair and Hatzinger 2007, Section 3.1), proved by the
factorization theorem. -/
theorem totalScore_sufficient_rasch {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : ι → ℝ) :
    MathlibExt.Probability.Statistics.Sufficiency.IsSufficientPMF
      (fun θ : ℝ => raschPMF b θ) totalScore := by
  classical
  refine MathlibExt.Probability.Statistics.Sufficiency.isSufficientPMF_of_factorization
    (fun θ s => (ENNReal.ofReal (Real.exp (θ * s))
      * ∏ i, ENNReal.ofReal ((1 + Real.exp (θ - b i))⁻¹)).toNNReal)
    (fun x => (ENNReal.ofReal (Real.exp
      (-∑ i ∈ Finset.univ.filter (fun i => x i = true), b i))).toNNReal)
    (fun θ x => ?_)
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
  · exact raschPMF_factor_eq b x θ
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)

/-- **Rasch pattern probability given the raw score.** For `k` items with real difficulties `b`,
the patterns of any score `r ≤ k` have a positive normalizing sum `Z`. At every ability the score
has positive probability. Conditional on that score, each pattern has probability `w x / Z`,
independent of ability, where `w x` is the exponential of minus the sum of difficulties of the
items answered correctly (including both extreme scores). The cited model takes `k ≥ 1` and
centered difficulties `∑ i, b i = 0`; the cancellation also holds for `k = 0` and arbitrary `b`.

Source: [Helmut Strasser, *The covariance structure of cml-estimates in the Rasch model*
(manuscript of 23 August 2012, §1, p. 2 and §3, p. 10, definitions
of γ and q)][strasser2012covariance] (not read; unverified). Item easiness is the
negative of the difficulty used here.

Source: [Patrick Mair and Reinhold Hatzinger, *Extended Rasch Modeling: The eRm Package
for the Application of IRT Models in R* (§2.2, (3), p. 3)][mair2007extended]
(not read; unverified). -/
theorem raschPMF_given_totalScore {k : ℕ} (b : Fin k → ℝ)
    (r : ℕ) (hr : r ≤ k) :
    let D := Finset.univ.filter (fun x : Fin k → Bool => totalScore x = r)
    let w := fun x : Fin k → Bool =>
      Real.exp (-∑ i ∈ Finset.univ.filter (fun i => x i = true), b i)
    let Z := ∑ y ∈ D, w y
    0 < Z ∧ ∀ θ : ℝ, 0 < ((raschPMF b θ).map totalScore r).toReal ∧
      ∀ x : Fin k → Bool, totalScore x = r →
        (raschPMF b θ x / (raschPMF b θ).map totalScore r).toReal = w x / Z := by
  intro D w Z
  have hZ : 0 < Z := by
    obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
      (show r ≤ (Finset.univ : Finset (Fin k)).card by simpa using hr)
    refine Finset.sum_pos (fun _ _ => Real.exp_pos _) ?_
    refine ⟨fun i => decide (i ∈ s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [totalScore] using hs
  refine ⟨hZ, fun θ => ?_⟩
  let c := Real.exp (θ * r) * ∏ i, (1 + Real.exp (θ - b i))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have mass (x : Fin k → Bool) (hx : totalScore x = r) :
      (raschPMF b θ x).toReal = c * w x := by
    rw [raschPMF_factor_eq, hx, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_prod]
    have hd (i) := ENNReal.toReal_ofReal (show 0 ≤ (1 + Real.exp (θ - b i))⁻¹ by positivity)
    simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), hd]
    rfl
  have score : ((raschPMF b θ).map totalScore r).toReal = c * Z := by
    have event : (raschPMF b θ).map totalScore r = ∑ y ∈ D, raschPMF b θ y := by
      unfold D
      rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : totalScore y = r
      · rw [ite_eq_left hy.symm, ite_eq_left hy]
      · rw [ite_eq_right (Ne.symm hy), ite_eq_right hy]
    rw [event, ENNReal.toReal_sum (fun y _ => PMF.apply_ne_top _ y)]
    unfold Z
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y hy => mass y (Finset.mem_filter.mp hy).2
  rw [score]
  refine ⟨mul_pos hc hZ, fun x hx => ?_⟩
  rw [ENNReal.toReal_div, mass x hx, score, mul_div_mul_left _ _ hc.ne']

/-- Invariance of the locally independent 2PL law under the change of ability
scale `θ ↦ A * θ + B` with the corresponding slope and difficulty
transformation (Weeks 2010, (7), (8a), (8b)); the algebra needs only `A ≠ 0`.
-/
theorem twoPLPMF_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (θ A B : ℝ) (hA : A ≠ 0) :
    twoPLPMF a b θ = twoPLPMF (fun i => a i / A)
      (fun i => A * b i + B) (A * θ + B) := by
  ext x
  simp only [twoPLPMF_apply, add_sub_add_right_eq_sub, ← mul_sub, ← mul_assoc,
    div_mul_cancel₀ _ hA]

/-- Under a positive affine change of the ability scale with positive
discriminations, the transformed discriminations stay positive and the 2PL law
is unchanged. -/
theorem twoPLPMF_affine_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (θ A B : ℝ) (hA : 0 < A)
    (ha : ∀ i, 0 < a i) :
    (∀ i, 0 < a i / A) ∧ twoPLPMF a b θ
      = twoPLPMF (fun i => a i / A) (fun i => A * b i + B)
        (A * θ + B) := by
  refine ⟨fun i => div_pos (ha i) hA, ?_⟩
  exact twoPLPMF_affine a b θ A B (ne_of_gt hA)

/-- Fixing the discrimination and difficulty of one anchor item removes the
affine indeterminacy (the other common choice, standardizing the ability
distribution, is not formalized here). -/
theorem affine_eq_of_anchor {ι : Type*} (a b : ι → ℝ) (k : ι)
    (A B : ℝ) (hA : A ≠ 0) (ha : a k ≠ 0)
    (hda : a k / A = a k) (hdb : A * b k + B = b k) :
    A = 1 ∧ B = 0 := by
  have hA1 : A = 1 := mul_left_cancel₀ ha (by rw [mul_one, ← (div_eq_iff hA).mp hda])
  exact ⟨hA1, by simpa [hA1] using hdb⟩

/-- Graded-response cumulative probability (Weeks 2010, (2)) in the logistic
metric `D = 1`: the argument is `a * (θ - b)` where Weeks has
`D * a * (θ - b)`. -/
noncomputable def gradedCumulative (a : ℝ) {m : ℕ} (b : Fin m → ℝ)
    (θ : ℝ) (j : ℕ) : ℝ :=
  if _ : j = 0 then 1
  else if _ : m < j then 0
  else Real.sigmoid (a * (θ - b ⟨j - 1, by omega⟩))

/-- Cumulative probability at zero is one (Weeks 2010, (2)). -/
theorem gradedCumulative_zero (a : ℝ) {m : ℕ} (b : Fin m → ℝ)
    (θ : ℝ) : gradedCumulative a b θ 0 = 1 := by
  simp [gradedCumulative]

/-- Cumulative probability vanishes beyond the last threshold (Weeks 2010,
(2)). -/
theorem gradedCumulative_beyond (a : ℝ) {m : ℕ} (b : Fin m → ℝ)
    (θ : ℝ) (j : ℕ) (hj : m < j) :
    gradedCumulative a b θ j = 0 := by
  unfold gradedCumulative
  by_cases hj0 : j = 0
  · omega
  · simp [hj0, hj]

/-- Cumulative probability at a threshold index (Weeks 2010, (2)). -/
theorem gradedCumulative_succ (a : ℝ) {m : ℕ} (b : Fin m → ℝ)
    (θ : ℝ) (j : ℕ) (hj : j < m) :
    gradedCumulative a b θ (j + 1)
      = Real.sigmoid (a * (θ - b ⟨j, hj⟩)) := by
  have hjm : ¬ m < j + 1 := by omega
  unfold gradedCumulative
  simp [hjm]

/-- Graded-response category probability (Weeks 2010, (3)). -/
noncomputable def gradedProb (a : ℝ) {m : ℕ} (b : Fin m → ℝ)
    (θ : ℝ) (j : ℕ) : ℝ :=
  gradedCumulative a b θ j - gradedCumulative a b θ (j + 1)

/-- Category probabilities telescope to one (Weeks 2010, (3)). -/
theorem gradedProb_sum (a : ℝ) {m : ℕ} (b : Fin m → ℝ) (θ : ℝ) :
    ∑ j : Fin (m + 1), gradedProb a b θ j.val = 1 := by
  rw [Fin.sum_univ_eq_sum_range (gradedProb a b θ)]
  simpa only [gradedProb, gradedCumulative_zero, gradedCumulative_beyond a b θ (m + 1)
    (by omega), sub_zero] using Finset.sum_range_sub' (gradedCumulative a b θ) (m + 1)

private theorem gradedCumulative_step_le (a : ℝ) {m : ℕ} (b : Fin m → ℝ)
    (θ : ℝ) (ha : 0 ≤ a) (hb : Monotone b) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j + 1 ≤ m) :
    gradedCumulative a b θ (j + 1) ≤ gradedCumulative a b θ j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [gradedCumulative_succ a b θ (k + 1) (by omega),
    gradedCumulative_succ a b θ k (by omega)]
  exact Real.sigmoid_monotone (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (hb (Fin.mk_le_mk.mpr (Nat.le_succ k))) θ) ha)

private theorem gradedCumulative_step_lt (a : ℝ) {m : ℕ} (b : Fin m → ℝ)
    (θ : ℝ) (ha : 0 < a) (hb : StrictMono b) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j + 1 ≤ m) :
    gradedCumulative a b θ (j + 1) < gradedCumulative a b θ j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [gradedCumulative_succ a b θ (k + 1) (by omega),
    gradedCumulative_succ a b θ k (by omega)]
  exact Real.sigmoid_strictMono (mul_lt_mul_of_pos_left
    (sub_lt_sub_left (hb (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))) θ) ha)

/-- The cumulative probability `gradedCumulative a b θ j` is less than one for
every index `1 ≤ j`. -/
private theorem gradedCumulative_lt_one (a : ℝ) {m : ℕ} (b : Fin m → ℝ)
    (θ : ℝ) (j : ℕ) (hj : 1 ≤ j) : gradedCumulative a b θ j < 1 := by
  by_cases hmj : m < j
  · rw [gradedCumulative_beyond a b θ j hmj]
    exact zero_lt_one
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [gradedCumulative_succ a b θ k (by omega)]
    exact Real.sigmoid_lt_one _

/-- The cumulative probability `gradedCumulative a b θ j` is positive for every
index `j ≤ m`. -/
private theorem gradedCumulative_pos (a : ℝ) {m : ℕ} (b : Fin m → ℝ)
    (θ : ℝ) (j : ℕ) (hj : j ≤ m) : 0 < gradedCumulative a b θ j := by
  rcases j with _ | k
  · rw [gradedCumulative_zero]
    exact zero_lt_one
  · rw [gradedCumulative_succ a b θ k (by omega)]
    exact Real.sigmoid_pos _

/-- Category probabilities are nonnegative for ordered thresholds. -/
theorem gradedProb_nonneg (a : ℝ) {m : ℕ} (b : Fin m → ℝ) (θ : ℝ)
    (ha : 0 ≤ a) (hb : Monotone b) (j : Fin (m + 1)) :
    0 ≤ gradedProb a b θ j.val := by
  unfold gradedProb
  rw [sub_nonneg]
  by_cases hjm : j.val = m
  · rw [hjm, gradedCumulative_beyond a b θ (m + 1) (by omega)]
    exact (gradedCumulative_pos a b θ m le_rfl).le
  by_cases hj0 : j.val = 0
  · rw [hj0, gradedCumulative_zero]
    exact (gradedCumulative_lt_one a b θ 1 le_rfl).le
  exact gradedCumulative_step_le a b θ ha hb j.val (by omega) (by omega)

/-- Category probabilities are positive for strictly ordered thresholds. -/
theorem gradedProb_pos (a : ℝ) {m : ℕ} (b : Fin m → ℝ) (θ : ℝ)
    (ha : 0 < a) (hb : StrictMono b) (j : Fin (m + 1)) :
    0 < gradedProb a b θ j.val := by
  unfold gradedProb
  rw [sub_pos]
  by_cases hjm : j.val = m
  · rw [hjm, gradedCumulative_beyond a b θ (m + 1) (by omega)]
    exact gradedCumulative_pos a b θ m le_rfl
  by_cases hj0 : j.val = 0
  · rw [hj0, gradedCumulative_zero]
    exact gradedCumulative_lt_one a b θ 1 le_rfl
  exact gradedCumulative_step_lt a b θ ha hb j.val (by omega) (by omega)

/-- Graded-response law for ordered thresholds (Weeks 2010, (3)). -/
noncomputable def gradedResponsePMF (a : ℝ) {m : ℕ} (b : Fin m → ℝ)
    (θ : ℝ) (ha : 0 ≤ a) (hb : Monotone b) : PMF (Fin (m + 1)) :=
  PMF.ofFintype (fun j => ENNReal.ofReal (gradedProb a b θ j.val)) (by
    have hnn : ∀ j : Fin (m + 1), 0 ≤ gradedProb a b θ j.val := by
      intro j
      exact gradedProb_nonneg a b θ ha hb j
    have hsum : ∑ j : Fin (m + 1), gradedProb a b θ j.val = 1 := by
      exact gradedProb_sum a b θ
    have hof : ∑ j : Fin (m + 1), ENNReal.ofReal (gradedProb a b θ j.val)
        = ENNReal.ofReal (∑ j : Fin (m + 1), gradedProb a b θ j.val) := by
      exact (ENNReal.ofReal_sum_of_nonneg (fun j _ => hnn j)).symm
    rw [hof, hsum, ENNReal.ofReal_one])

/-- Mass of a category under the graded-response law (Weeks 2010, (3)). -/
theorem gradedResponsePMF_apply (a : ℝ) {m : ℕ} (b : Fin m → ℝ)
    (θ : ℝ) (ha : 0 ≤ a) (hb : Monotone b) (j : Fin (m + 1)) :
    gradedResponsePMF a b θ ha hb j
      = ENNReal.ofReal (gradedProb a b θ j.val) := by
  exact rfl

end

end MathlibExt.Probability.Statistics.Measurement
