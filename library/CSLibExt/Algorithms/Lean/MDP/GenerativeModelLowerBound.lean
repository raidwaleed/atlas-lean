/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import CSLibExt.MachineLearning.Bandit.IdentificationCharacteristicTime
public import CSLibExt.MachineLearning.KLUCB.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.InformationTheory.BinaryRelativeEntropyFundamental
import MathlibExt.InformationTheory.BinaryRelativeEntropyOrder
import MathlibExt.InformationTheory.BinaryTestingSeparation
import CSLibExt.MachineLearning.Bandit.HypercubeLowerBound

/-!
# Lower bounds on the samples needed to estimate optimal values from a generative model

To estimate the optimal values of a discounted decision process within $\varepsilon$ with
probability $1 - \delta$, a method that samples transitions, however it chooses them and when it
stops, needs, on a product family of processes that depends on $\varepsilon$, of order
$\log(1/\delta) / ((1 - \gamma)^3 \varepsilon^2)$ samples of every state that it must estimate,
and of order $k \log(k/\delta) / ((1 - \gamma)^3 \varepsilon^2)$ samples in all on one process of
the family when it must estimate $k$ values at once.

## Main statements

* `optimalValue_liveState`: the optimal values of the processes used for the lower bounds.
* `ofReal_le_lintegral_of_correct`: the lower bound on the expected number of samples of each
  state when each value must be estimated with probability $1 - \delta$, and the lower bound on
  the expected total number of samples when all the values must be estimated at once.

## References

* [M. Gheshlaghi Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample complexity of
  reinforcement learning with a generative model* (Theorem 3, p. 7, and Section 4.2,
  pp. 19–25)][azar2013minimax] (read: Sections 3 and 4.2 of the authors' copy)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning.Bandit
  Cslib.MachineLearning.KLUCB
open MathlibExt.InformationTheory (binaryRelativeEntropy binaryRelativeEntropy_eq_ofReal
  binaryRelativeEntropy_le_of_separated binaryRelativeEntropy_le_sq klDiv_bernoulliMeasure)
open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {k : ℕ}

/-! ### The hard processes -/

/-- **A state that stays with probability $p$ and pays $1$ has optimal value $1/(1 - \gamma p)$.**
Let $k$ be a natural number, $p(z) \in [0, 1]$ for $z = 0, \dots, k - 1$, and $0 \le \gamma < 1$.
Let $M_p$ be the decision process with one action whose states are the pairs $(z, \ell)$ and
$(z, d)$: the live state $(z, \ell)$ pays the reward $1$ and stays live with probability $p(z)$, and
otherwise moves to $(z, d)$, which pays $0$ and never moves. Then $M_p$ has transition probabilities
(nonnegative, with sum $1$ from every state), and its optimal values with discount $\gamma$ are
$1/(1 - \gamma p(z))$ at $(z, \ell)$ and $0$ at $(z, d)$.

Source: [M. Gheshlaghi Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample complexity
of reinforcement learning with a generative model* (Section 4.2, Figure 1 and the closed form of the
optimal action values, pp. 19–20)][azar2013minimax] (read: Section 4.2 of the authors' copy), where
each live state follows a decision state and the optimal action value of that state is
$\gamma / (1 - \gamma p)$, for one parameter $p$ shared by all live states. -/
theorem optimalValue_liveState (p : Fin k → unitInterval) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let M : MDP (Fin k × Bool) Unit ℝ :=
      ⟨fun s _ ↦ if s.2 then 1 else 0, fun s _ s' ↦
        if s'.1 = s.1 then (if s.2 then (if s'.2 then (p s.1 : ℝ) else 1 - p s.1)
          else (if s'.2 then 0 else 1)) else 0⟩
    M.Stochastic ∧ ∀ hM : M.Stochastic, ∀ z,
      optimalValue M γ hM hγ0 hγ1 (z, true) = 1 / (1 - γ * p z) ∧
      optimalValue M γ hM hγ0 hγ1 (z, false) = 0 := by
  intro M
  have hst : M.Stochastic := by
    refine ⟨fun s _ s' ↦ ?_, fun s _ ↦ ?_⟩
    · simp only [M]
      have := (p s.1).2.1
      have := (p s.1).2.2
      split_ifs <;> linarith
    · rw [Fintype.sum_prod_type]
      simp only [M, Fintype.sum_bool]
      rw [Finset.sum_eq_single s.1 (fun b _ hb ↦ by simp [hb]) (by simp)]
      rcases s with ⟨x, _ | _⟩ <;> simp
  refine ⟨hst, fun hM y ↦ ?_⟩
  set W : Fin k × Bool → ℝ := fun s ↦ if s.2 then 1 / (1 - γ * p s.1) else 0 with hW
  have hlt : ∀ x, 0 < 1 - γ * (p x : ℝ) := fun x ↦ by
    have := (p x).2.2
    nlinarith
  have hfix : bellman M γ W = W := by
    funext s
    simp only [bellman, qValue, Finset.univ_unique, Finset.sup'_singleton]
    rw [Fintype.sum_prod_type]
    simp only [M, W, Fintype.sum_bool]
    rw [Finset.sum_eq_single s.1 (fun b _ hb ↦ by simp [hb]) (by simp)]
    rcases s with ⟨x, _ | _⟩
    · simp
    · have := hlt x
      simp only [↓reduceIte, Bool.false_eq_true]
      field_simp
      ring
  have heq := eq_optimalValue_of_bellman_eq hM hγ0 hγ1 hfix
  rw [← heq]
  simp [W]

/-! ### Relative entropies of Bernoulli laws -/

-- `log (1 / (4δ)) ≤ (1 - 2δ) log ((1 - δ) / δ)` for `0 < δ < 1/2`.
private theorem log_le_kl {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    Real.log (1 / (4 * δ)) ≤ (1 - 2 * δ) * Real.log ((1 - δ) / δ) := by
  have h1δ : 0 < 1 - δ := by linarith
  have hent := Real.binEntropy_le_log_two (p := δ)
  simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def] at hent
  have hl1 : Real.log (1 - δ) ≤ 0 := Real.log_nonpos h1δ.le (by linarith)
  rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hδ.ne', Real.log_four_eq,
    Real.log_div h1δ.ne' hδ.ne']
  linarith

/-! ### Change of measure for one arm -/

-- Changing the success probability of one arm: the information bound reduces to that arm.
private theorem binaryRelativeEntropy_le_of_update [NeZero k] (π : Policy k)
    {τ : Trajectory k → WithTop ℕ} (hτ : IsStoppingTime (observationFiltration k) τ)
    {p p' : Fin k → unitInterval} {z : Fin k} (hpp' : ∀ a ≠ z, p' a = p a)
    (hfin : ∀ᵐ ω ∂trajectoryLaw (bernoulliBandit p) π, τ ω ≠ ⊤)
    (hfin' : ∀ᵐ ω ∂trajectoryLaw (bernoulliBandit p') π, τ ω ≠ ⊤)
    {E : Set (Trajectory k)} (hE : MeasurableSet[hτ.measurableSpace] E) :
    binaryRelativeEntropy ⟨(trajectoryLaw (bernoulliBandit p) π).real E, by simp⟩
      ⟨(trajectoryLaw (bernoulliBandit p') π).real E, by simp⟩ ≤
      (∫⁻ ω, stoppedPullCount τ z ω ∂trajectoryLaw (bernoulliBandit p) π) *
        binaryRelativeEntropy (p z) (p' z) := by
  refine (binaryRelativeEntropy_le_lintegral_mul_klDiv π hτ (a := z) (fun a ha ↦ ?_) hfin hfin'
    hE).trans_eq ?_
  · rw [law_bernoulliBandit, law_bernoulliBandit, hpp' a ha]
  · rw [law_bernoulliBandit, law_bernoulliBandit, klDiv_bernoulliMeasure one_ne_zero]

-- A bound of the form `x ≤ T κ` with `κ = 1024 ε² (1 - γ)³ / (9γ)`, solved for `T`.
private theorem ofReal_le_of_le_mul {γ ε x : ℝ} {T : ℝ≥0∞} (hγ : 0 < γ) (h1γ : 0 < 1 - γ)
    (hε : 0 < ε) (h : ENNReal.ofReal x ≤
      T * ENNReal.ofReal (1024 * ε ^ 2 * (1 - γ) ^ 3 / (9 * γ))) :
    ENNReal.ofReal (9 * γ / 1024 * x / ((1 - γ) ^ 3 * ε ^ 2)) ≤ T := by
  rw [show 9 * γ / 1024 * x / ((1 - γ) ^ 3 * ε ^ 2) =
    x / (1024 * ε ^ 2 * (1 - γ) ^ 3 / (9 * γ)) by field_simp,
    ENNReal.ofReal_div_of_pos (by positivity)]
  exact ENNReal.div_le_of_le_mul h

section LowerBounds

/-! ### The constants -/

variable {γ ε : ℝ} {q₀ q₁ : unitInterval} (hγ : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hε : 0 < ε)
  (hεγ : ε ≤ 3 / (64 * (1 - γ))) (hq₀ : (q₀ : ℝ) = (4 * γ - 1) / (3 * γ))
  (hq₁ : (q₁ : ℝ) = q₀ + 32 * ε * (1 - γ) ^ 2 / (9 * γ))
include hγ hγ1 hε hεγ hq₀ hq₁

-- The facts on `γ`, `ε`, `q₀` and `q₁` used below.
private theorem consts : 0 < γ ∧ 0 < 1 - γ ∧ q₀ ≠ q₁ ∧ 2 / 3 ≤ (q₀ : ℝ) ∧
    1 - (q₀ : ℝ) = (1 - γ) / (3 * γ) ∧ (q₁ : ℝ) - q₀ = 32 * ε * (1 - γ) ^ 2 / (9 * γ) ∧
    0 < (q₁ : ℝ) - q₀ ∧ (1 - γ) / (6 * γ) ≤ 1 - (q₁ : ℝ) ∧ 2 / 3 ≤ (q₁ : ℝ) ∧
    (q₁ : ℝ) < 1 := by
  have hγ0 : 0 < γ := by linarith
  have h1γ : 0 < 1 - γ := by linarith
  have hq₀2 : 2 / 3 ≤ (q₀ : ℝ) := by
    rw [hq₀, le_div_iff₀ (by positivity)]
    linarith
  have h1q₀ : 1 - (q₀ : ℝ) = (1 - γ) / (3 * γ) := by
    rw [hq₀]
    field_simp
    ring
  have hd : (q₁ : ℝ) - q₀ = 32 * ε * (1 - γ) ^ 2 / (9 * γ) := by
    rw [hq₁]
    ring
  have hdpos : 0 < (q₁ : ℝ) - q₀ := by
    rw [hd]
    positivity
  have h64 : 64 * ε * (1 - γ) ≤ 3 := by
    rw [le_div_iff₀ (by positivity)] at hεγ
    linarith
  have hdle : (q₁ : ℝ) - q₀ ≤ (1 - γ) / (6 * γ) := by
    rw [hd, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos h1γ hγ0]
  have h1q₁ : (1 - γ) / (6 * γ) ≤ 1 - (q₁ : ℝ) := by
    have h2 : (1 - γ) / (3 * γ) = 2 * ((1 - γ) / (6 * γ)) := by
      field_simp
      ring
    have : 1 - (q₁ : ℝ) = (1 - q₀) - (q₁ - q₀) := by ring
    rw [this, h1q₀, h2]
    linarith
  have hpos : 0 < (1 - γ) / (6 * γ) := by positivity
  exact ⟨hγ0, h1γ, fun e ↦ by simp [e] at hdpos, hq₀2, h1q₀, hd, hdpos, h1q₁, by linarith,
    by linarith⟩

-- The two values differ by more than `2ε`.
private theorem two_mul_lt_sub : 2 * ε < 1 / (1 - γ * q₁) - 1 / (1 - γ * q₀) := by
  obtain ⟨hγ0, h1γ, -, -, h1q₀, hd, hdpos, -, -, hq₁1⟩ := consts hγ hγ1 hε hεγ hq₀ hq₁
  set a := 1 - γ * (q₀ : ℝ) with ha
  set b := 1 - γ * (q₁ : ℝ) with hb
  have ha' : a = 4 * (1 - γ) / 3 := by
    have : γ * (q₀ : ℝ) = γ * (1 - (1 - q₀)) := by ring
    rw [ha, this, h1q₀]
    field_simp
    ring
  have hapos : 0 < a := by rw [ha']; positivity
  have hbpos : 0 < b := by
    rw [hb]
    nlinarith [(q₁).2.1]
  have hab : b < a := by
    rw [ha, hb]
    nlinarith
  have hkey : (a - b) / a ^ 2 = 2 * ε := by
    have : a - b = γ * ((q₁ : ℝ) - q₀) := by rw [ha, hb]; ring
    rw [this, hd, ha']
    field_simp
    ring
  rw [← hkey, div_sub_div _ _ hbpos.ne' hapos.ne', one_mul, mul_one, sq]
  exact div_lt_div_of_pos_left (by linarith) (by positivity)
    (mul_lt_mul_of_pos_right hab hapos)

-- A number within `ε` of the value of one parameter is not within `ε` of the other value.
private theorem lt_abs_sub_of_ne {x y : unitInterval} (hx : x = q₀ ∨ x = q₁)
    (hy : y = q₀ ∨ y = q₁) (hxy : x ≠ y) {w : ℝ} (hw : |w - 1 / (1 - γ * x)| ≤ ε) :
    ε < |w - 1 / (1 - γ * y)| := by
  have h := two_mul_lt_sub hγ hγ1 hε hεγ hq₀ hq₁
  rw [abs_le] at hw
  rw [lt_abs]
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx] at hw hxy <;> rw [hy] at hxy ⊢
  · exact absurd rfl hxy
  · exact .inr (by linarith)
  · exact .inl (by linarith)
  · exact absurd rfl hxy

-- Both relative entropies of the two Bernoulli laws are at most `1024 ε² (1 - γ)³ / (9γ)`.
private theorem binaryRelativeEntropy_le_const {x y : unitInterval} (hx : x = q₀ ∨ x = q₁)
    (hy : y = q₀ ∨ y = q₁) (hxy : x ≠ y) :
    binaryRelativeEntropy x y ≤ ENNReal.ofReal (1024 * ε ^ 2 * (1 - γ) ^ 3 / (9 * γ)) := by
  obtain ⟨hγ0, h1γ, -, hq₀2, h1q₀, hd, hdpos, h1q₁, hq₁2, hq₁1⟩ := consts hγ hγ1 hε hεγ hq₀ hq₁
  have hsq : ((x : ℝ) - y) ^ 2 = ((q₁ : ℝ) - q₀) ^ 2 := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact absurd rfl hxy | ring
  have hvar : (1 - γ) / (9 * γ) ≤ (y : ℝ) * (1 - y) := by
    rcases hy with hy | hy <;> rw [hy]
    · rw [h1q₀]
      calc (1 - γ) / (9 * γ) = 1 / 3 * ((1 - γ) / (3 * γ)) := by field_simp; ring
        _ ≤ (q₀ : ℝ) * ((1 - γ) / (3 * γ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · calc (1 - γ) / (9 * γ) = 2 / 3 * ((1 - γ) / (6 * γ)) := by field_simp; ring
        _ ≤ (q₁ : ℝ) * (1 - q₁) := mul_le_mul hq₁2 h1q₁ (by positivity) (by linarith)
  have hy0 : 0 < (y : ℝ) := by rcases hy with hy | hy <;> rw [hy] <;> linarith
  have hy1 : (y : ℝ) < 1 := by rcases hy with hy | hy <;> rw [hy] <;> linarith
  refine (binaryRelativeEntropy_le_sq hy0 hy1).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hsq, div_le_iff₀ (by nlinarith)]
  calc ((q₁ : ℝ) - q₀) ^ 2 = 1024 * ε ^ 2 * (1 - γ) ^ 3 / (9 * γ) * ((1 - γ) / (9 * γ)) := by
        rw [hd]; field_simp; ring
    _ ≤ 1024 * ε ^ 2 * (1 - γ) ^ 3 / (9 * γ) * ((y : ℝ) * (1 - y)) :=
        mul_le_mul_of_nonneg_left hvar (by positivity)

/-! ### One pair -/

variable [NeZero k] {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (π : Policy k)
  {τ : Trajectory k → WithTop ℕ} (hτ : IsStoppingTime (observationFiltration k) τ)
  (V : Trajectory k → Fin k → ℝ) (hV : ∀ z, Measurable[hτ.measurableSpace] fun ω ↦ V ω z)
  (hfin : ∀ p : Fin k → unitInterval, (∀ z, p z = q₀ ∨ p z = q₁) →
    ∀ᵐ ω ∂trajectoryLaw (bernoulliBandit p) π, τ ω ≠ ⊤)
include hδ hδ2 hV hfin

-- The bound for one state.
private theorem ofReal_le_lintegral_stoppedPullCount
    (hcorrect : ∀ p : Fin k → unitInterval, (∀ z, p z = q₀ ∨ p z = q₁) → ∀ z,
      1 - δ ≤ (trajectoryLaw (bernoulliBandit p) π).real {ω | |V ω z - 1 / (1 - γ * p z)| ≤ ε})
    (p : Fin k → unitInterval) (hp : ∀ z, p z = q₀ ∨ p z = q₁) (z : Fin k) :
    ENNReal.ofReal (9 * γ / 1024 * ((1 - 2 * δ) * Real.log ((1 - δ) / δ)) /
        ((1 - γ) ^ 3 * ε ^ 2)) ≤
      ∫⁻ ω, stoppedPullCount τ z ω ∂trajectoryLaw (bernoulliBandit p) π ∧
    ENNReal.ofReal (9 * γ / 1024 * Real.log (1 / (4 * δ)) / ((1 - γ) ^ 3 * ε ^ 2)) ≤
      ∫⁻ ω, stoppedPullCount τ z ω ∂trajectoryLaw (bernoulliBandit p) π := by
  classical
  obtain ⟨hγ0, h1γ, hne, -⟩ := consts hγ hγ1 hε hεγ hq₀ hq₁
  -- the change of measure
  obtain ⟨c, hc, hcz⟩ : ∃ c, (c = q₀ ∨ c = q₁) ∧ p z ≠ c := by
    rcases hp z with h | h
    · exact ⟨q₁, .inr rfl, h ▸ hne⟩
    · exact ⟨q₀, .inl rfl, h ▸ hne.symm⟩
  set p' := Function.update p z c
  have hp' : ∀ y, p' y = q₀ ∨ p' y = q₁ := fun y ↦ by
    rcases eq_or_ne y z with rfl | hy
    · simpa [p'] using hc
    · simpa [p', hy] using hp y
  have hpp' : ∀ a ≠ z, p' a = p a := fun a ha ↦ Function.update_of_ne ha _ _
  have hz : p z ≠ p' z := by simpa [p'] using hcz
  have hκ := binaryRelativeEntropy_le_const hγ hγ1 hε hεγ hq₀ hq₁ (hp z) (hp' z) hz
  set G : Set (Trajectory k) := {ω | |V ω z - 1 / (1 - γ * p z)| ≤ ε}
  have hGm : MeasurableSet[hτ.measurableSpace] G :=
    hV z (measurableSet_le (f := fun x ↦ |x - 1 / (1 - γ * p z)|) (by fun_prop) measurable_const)
  set P := trajectoryLaw (bernoulliBandit p) π
  set P' := trajectoryLaw (bernoulliBandit p') π
  have hPE : P.real Gᶜ ≤ δ := by
    rw [measureReal_compl (hτ.measurableSpace_le _ hGm), probReal_univ]
    linarith [hcorrect p hp z]
  have hP'E : 1 - δ ≤ P'.real Gᶜ := (hcorrect p' hp' z).trans (measureReal_mono fun ω hω ↦
    not_le.2 (lt_abs_sub_of_ne hγ hγ1 hε hεγ hq₀ hq₁ (hp' z) (hp z) hz.symm hω))
  set δu : unitInterval := ⟨δ, hδ.le, by linarith⟩
  have hsepkl := binaryRelativeEntropy_le_of_separated (δ := δu) hδ (by simpa using hδ2)
    (p := ⟨P.real Gᶜ, by simp⟩) (q := ⟨P'.real Gᶜ, by simp⟩) hPE
    (by change 1 - δ ≤ P'.real Gᶜ; exact hP'E)
  have hcm := binaryRelativeEntropy_le_of_update π hτ hpp' (hfin p hp) (hfin p' hp') hGm.compl
  have hkl : binaryRelativeEntropy δu (unitInterval.symm δu) =
      ENNReal.ofReal ((1 - 2 * δ) * Real.log ((1 - δ) / δ)) := by
    rw [binaryRelativeEntropy_eq_ofReal]
    · congr 1
      change δ * Real.log (δ / (1 - δ)) + (1 - δ) * Real.log ((1 - δ) / (1 - (1 - δ))) = _
      rw [sub_sub_cancel, Real.log_div hδ.ne' (by linarith),
        Real.log_div (by linarith) hδ.ne']
      ring
    all_goals
      intro h
      have := congrArg Subtype.val h
      simp [δu] at this
      linarith
  have hbound := hkl ▸ hsepkl.trans (hcm.trans (mul_le_mul_right hκ _))
  exact ⟨ofReal_le_of_le_mul hγ0 h1γ hε hbound, ofReal_le_of_le_mul hγ0 h1γ hε
    ((ENNReal.ofReal_le_ofReal (log_le_kl hδ hδ2)).trans hbound)⟩

/-! ### All pairs -/

-- The core inequality: the sum over the `2^k` processes of the expected numbers of samples, times
-- `1024 ε² (1 - γ)³ / (9γ)`, is at least `2^k k ((1 - δ) log (k / δ) - log 2)`.
private theorem ofReal_le_sum_mul
    (hcorrect : ∀ p : Fin k → unitInterval, (∀ z, p z = q₀ ∨ p z = q₁) →
      1 - δ ≤ (trajectoryLaw (bernoulliBandit p) π).real
        {ω | ∀ z, |V ω z - 1 / (1 - γ * p z)| ≤ ε}) :
    ENNReal.ofReal (2 ^ k * k * ((1 - δ) * Real.log (k / δ) - Real.log 2)) ≤
      (∑ c : Fin k → Bool, ∫⁻ ω, ENat.toENNReal (τ ω)
        ∂trajectoryLaw (bernoulliBandit fun z ↦ if c z then q₁ else q₀) π) *
        ENNReal.ofReal (1024 * ε ^ 2 * (1 - γ) ^ 3 / (9 * γ)) := by
  classical
  obtain ⟨hγ0, h1γ, hne, -⟩ := consts hγ hγ1 hε hεγ hq₀ hq₁
  set pc : (Fin k → Bool) → Fin k → unitInterval := fun c z ↦ if c z then q₁ else q₀
  have hpc : ∀ c z, pc c z = q₀ ∨ pc c z = q₁ := fun c z ↦ by
    by_cases h : c z <;> simp [pc, h]
  have hpc_ne : ∀ c c' z, c z ≠ c' z → pc c z ≠ pc c' z := fun c c' z h ↦ by
    cases hc : c z <;> cases hc' : c' z <;> simp_all [pc, hne.symm]
  set E : (Fin k → Bool) → Set (Trajectory k) :=
    fun c ↦ {ω | ∀ z, |V ω z - 1 / (1 - γ * pc c z)| ≤ ε}
  have hEm : ∀ c, MeasurableSet[hτ.measurableSpace] (E c) := fun c ↦ by
    simp only [E, Set.ofPred_forall]
    exact MeasurableSet.iInter fun z ↦ hV z (measurableSet_le
      (f := fun x ↦ |x - 1 / (1 - γ * pc c z)|) (by fun_prop) measurable_const)
  -- no estimates are accurate for two different processes
  have hdisj : ∀ c c', c ≠ c' → Disjoint (E c) (E c') := by
    intro c c' hcc'
    obtain ⟨z, hz⟩ := Function.ne_iff.1 hcc'
    exact Set.disjoint_left.2 fun ω h h' ↦ (lt_abs_sub_of_ne hγ hγ1 hε hεγ hq₀ hq₁ (hpc c z)
      (hpc c' z) (hpc_ne c c' z hz) (h z)).not_ge (h' z)
  -- the hypercube bound, with every arm informative
  have hsame : ∀ c z, ∀ a ≠ id z, (bernoulliBandit (pc (Function.update c z (!c z)))).law a =
      (bernoulliBandit (pc c)).law a := fun c z a ha ↦ by
    change a ≠ z at ha
    rw [law_bernoulliBandit, law_bernoulliBandit]
    simp [pc, Function.update_of_ne ha]
  have hkl : ∀ c z, InformationTheory.klDiv ((bernoulliBandit (pc c)).law (id z))
      ((bernoulliBandit (pc (Function.update c z (!c z)))).law (id z)) ≤
        ENNReal.ofReal (1024 * ε ^ 2 * (1 - γ) ^ 3 / (9 * γ)) := fun c z ↦ by
    rw [id_eq, law_bernoulliBandit, law_bernoulliBandit, klDiv_bernoulliMeasure one_ne_zero]
    exact binaryRelativeEntropy_le_const hγ hγ1 hε hεγ hq₀ hq₁ (hpc c z) (hpc _ z)
      (hpc_ne c _ z (by simp))
  simpa only [Fintype.card_fin] using ofReal_le_sum_lintegral_stop_mul hδ (by linarith)
    (by positivity) (fun c ↦ bernoulliBandit (pc c)) Function.injective_id hsame hkl π hτ
    (fun c ↦ hfin _ (hpc c)) E hEm hdisj (fun c ↦ hcorrect (pc c) (hpc c))

end LowerBounds

/-! ### The lower bounds -/

/-- **Estimating optimal values from transition samples needs many samples of every state.** Let
$k \ge 1$, $1/2 \le \gamma < 1$, $0 < \varepsilon \le 3 / (64 (1 - \gamma))$, $0 < \delta < 1/2$,
$p_0 = (4\gamma - 1)/(3\gamma)$ and $p_1 = p_0 + 32 \varepsilon (1 - \gamma)^2 / (9\gamma)$. For
probabilities $p(z) \in [0, 1]$, $z = 0, \dots, k - 1$, the live state $z$ of a decision process
pays the reward $1$ and stays live with probability $p(z)$, and otherwise moves to an absorbing
state that pays $0$; its optimal value with discount $\gamma$ is $1/(1 - \gamma p(z))$. A method
samples the live states: in each round it chooses a state $z$, possibly at random, from the earlier
choices and observations, and observes $1$ (the state stays live) with probability $p(z)$ and $0$
otherwise, independently of everything else. It stops at a stopping time $\tau$ of the observations,
the total number of samples, and outputs estimates $\hat V(z)$, functions of the observations up to
$\tau$; let $T_z$ be the number of samples of $z$ before $\tau$. Suppose that for every $p$ with
values in $\{p_0, p_1\}$ the method stops almost surely.

1. If for every such $p$ and every $z$, $|\hat V(z) - 1/(1 - \gamma p(z))| \le \varepsilon$ with
   probability at least $1 - \delta$, then for every such $p$ and every $z$,
   $\mathbb{E}_p[T_z] \ge \frac{9\gamma}{1024} \cdot
   \frac{(1 - 2\delta) \log((1 - \delta)/\delta)}{(1 - \gamma)^3 \varepsilon^2}$, where
   $(1 - 2\delta) \log((1 - \delta)/\delta)$ is the relative entropy of the Bernoulli law of mean
   $1 - \delta$ to that of mean $\delta$, and
   $\mathbb{E}_p[T_z] \ge \frac{9\gamma}{1024} \cdot \frac{\log(1/(4\delta))}{(1 - \gamma)^3
   \varepsilon^2}$.
2. If for every such $p$, with probability at least $1 - \delta$,
   $|\hat V(z) - 1/(1 - \gamma p(z))| \le \varepsilon$ for all $z$ at once, then, with
   $B = \frac{9\gamma}{1024} \cdot \frac{k ((1 - \delta) \log(k/\delta) - \log 2)}{(1 - \gamma)^3
   \varepsilon^2}$: the sum of $\mathbb{E}_p[\tau]$ over the $2^k$ functions $p$ with values in
   $\{p_0, p_1\}$ is at least $2^k B$; some such $p$ has $\mathbb{E}_p[\tau] \ge B$; and if
   $\delta \le 1/4$, some such $p$ has $\mathbb{E}_p[\tau] \ge \frac{9\gamma}{4096} \cdot
   \frac{k \log(k/\delta)}{(1 - \gamma)^3 \varepsilon^2}$.

The expectations may be infinite.

Source: [M. Gheshlaghi Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample complexity
of reinforcement learning with a generative model* (Theorem 3, p. 7, and Section 4.2 with Lemmas 17
and 18, pp. 19–25)][azar2013minimax] (read: Sections 3 and 4.2 of the authors' copy), for $N = 3KL$
state–action pairs, of which $KL$ are followed by a live state, one class of processes for every
$\varepsilon$, a total number of samples and numerical constants. Lemma 17 proposes a lower bound on
the probability of an error for a pair sampled a fixed number of times, through a likelihood ratio,
with the perturbation $2 (1 - \gamma p_0)^2 \varepsilon / \gamma^2$ of the values
$\gamma / (1 - \gamma p)$. The proof there uses two processes in which all pairs have the same
parameter, so that the samples of one pair inform on the others, and applies a bound proved for a
fixed number of samples of a pair to numbers of samples that may depend on the observations (pp. 20
and 23–24); here the parameters of the pairs are independent, the numbers of samples may depend on
the observations, and the family of processes depends on $\varepsilon$. Derived here: both bounds,
with these constants, by a change of measure at the stopping time; for the second, each process is
compared with the $k$ processes that differ from it at one state, and the bounds are averaged over
the $2^k$ processes. -/
theorem ofReal_le_lintegral_of_correct [NeZero k] {γ ε δ : ℝ} {q₀ q₁ : unitInterval}
    (hγ : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hε : 0 < ε) (hεγ : ε ≤ 3 / (64 * (1 - γ)))
    (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hq₀ : (q₀ : ℝ) = (4 * γ - 1) / (3 * γ))
    (hq₁ : (q₁ : ℝ) = q₀ + 32 * ε * (1 - γ) ^ 2 / (9 * γ)) (π : Policy k)
    {τ : Trajectory k → WithTop ℕ} (hτ : IsStoppingTime (observationFiltration k) τ)
    (V : Trajectory k → Fin k → ℝ) (hV : ∀ z, Measurable[hτ.measurableSpace] fun ω ↦ V ω z)
    (hfin : ∀ p : Fin k → unitInterval, (∀ z, p z = q₀ ∨ p z = q₁) →
      ∀ᵐ ω ∂trajectoryLaw (bernoulliBandit p) π, τ ω ≠ ⊤) :
    ((∀ p : Fin k → unitInterval, (∀ z, p z = q₀ ∨ p z = q₁) → ∀ z,
        1 - δ ≤ (trajectoryLaw (bernoulliBandit p) π).real
          {ω | |V ω z - 1 / (1 - γ * p z)| ≤ ε}) →
      ∀ p : Fin k → unitInterval, (∀ z, p z = q₀ ∨ p z = q₁) → ∀ z,
        ENNReal.ofReal (9 * γ / 1024 * ((1 - 2 * δ) * Real.log ((1 - δ) / δ)) /
            ((1 - γ) ^ 3 * ε ^ 2)) ≤
          ∫⁻ ω, stoppedPullCount τ z ω ∂trajectoryLaw (bernoulliBandit p) π ∧
        ENNReal.ofReal (9 * γ / 1024 * Real.log (1 / (4 * δ)) / ((1 - γ) ^ 3 * ε ^ 2)) ≤
          ∫⁻ ω, stoppedPullCount τ z ω ∂trajectoryLaw (bernoulliBandit p) π) ∧
    ((∀ p : Fin k → unitInterval, (∀ z, p z = q₀ ∨ p z = q₁) →
        1 - δ ≤ (trajectoryLaw (bernoulliBandit p) π).real
          {ω | ∀ z, |V ω z - 1 / (1 - γ * p z)| ≤ ε}) →
      2 ^ k * ENNReal.ofReal (9 * γ / 1024 * (k * ((1 - δ) * Real.log (k / δ) - Real.log 2)) /
          ((1 - γ) ^ 3 * ε ^ 2)) ≤
        ∑ c : Fin k → Bool, ∫⁻ ω, ENat.toENNReal (τ ω)
          ∂trajectoryLaw (bernoulliBandit fun z ↦ if c z then q₁ else q₀) π ∧
      (∃ p : Fin k → unitInterval, (∀ z, p z = q₀ ∨ p z = q₁) ∧
        ENNReal.ofReal (9 * γ / 1024 * (k * ((1 - δ) * Real.log (k / δ) - Real.log 2)) /
          ((1 - γ) ^ 3 * ε ^ 2)) ≤
          ∫⁻ ω, ENat.toENNReal (τ ω) ∂trajectoryLaw (bernoulliBandit p) π) ∧
      (δ ≤ 1 / 4 → ∃ p : Fin k → unitInterval, (∀ z, p z = q₀ ∨ p z = q₁) ∧
        ENNReal.ofReal (9 * γ / 4096 * (k * Real.log (k / δ)) / ((1 - γ) ^ 3 * ε ^ 2)) ≤
          ∫⁻ ω, ENat.toENNReal (τ ω) ∂trajectoryLaw (bernoulliBandit p) π)) := by
  refine ⟨ofReal_le_lintegral_stoppedPullCount hγ hγ1 hε hεγ hq₀ hq₁ hδ hδ2 π hτ V hV hfin,
    fun hcorrect ↦ ?_⟩
  obtain ⟨hγ0, h1γ, -⟩ := consts hγ hγ1 hε hεγ hq₀ hq₁
  set X := (1 - δ) * Real.log (k / δ) - Real.log 2 with hXdef
  set Q : (Fin k → Bool) → ℝ≥0∞ := fun c ↦ ∫⁻ ω, ENat.toENNReal (τ ω)
    ∂trajectoryLaw (bernoulliBandit fun z ↦ if c z then q₁ else q₀) π
  have hpc : ∀ c : Fin k → Bool, ∀ z, (fun z ↦ if c z then q₁ else q₀) z = q₀ ∨
      (fun z ↦ if c z then q₁ else q₀) z = q₁ := fun c z ↦ by
    by_cases h : c z <;> simp [h]
  -- the sum
  have hsum : 2 ^ k * ENNReal.ofReal (9 * γ / 1024 * (k * X) / ((1 - γ) ^ 3 * ε ^ 2)) ≤
      ∑ c, Q c := by
    rw [show (2 : ℝ≥0∞) ^ k = ENNReal.ofReal (2 ^ k) by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by positivity), show (2 : ℝ) ^ k * (9 * γ / 1024 * (k * X) /
        ((1 - γ) ^ 3 * ε ^ 2)) = 9 * γ / 1024 * (2 ^ k * k * X) / ((1 - γ) ^ 3 * ε ^ 2) by ring]
    exact ofReal_le_of_le_mul hγ0 h1γ hε
      (ofReal_le_sum_mul hγ hγ1 hε hεγ hq₀ hq₁ hδ hδ2 π hτ V hV hfin hcorrect)
  -- the largest term
  obtain ⟨c₀, -, hc₀⟩ := Finset.exists_max_image Finset.univ Q Finset.univ_nonempty
  have hmax : ENNReal.ofReal (9 * γ / 1024 * (k * X) / ((1 - γ) ^ 3 * ε ^ 2)) ≤ Q c₀ := by
    have hle : ∑ c, Q c ≤ 2 ^ k * Q c₀ := by
      calc ∑ c, Q c ≤ Finset.univ.card • Q c₀ :=
            Finset.sum_le_card_nsmul _ _ _ fun c _ ↦ hc₀ c (Finset.mem_univ c)
        _ = 2 ^ k * Q c₀ := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast
            rfl
    have h2 : (2 : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2' : (2 : ℝ≥0∞) ^ k ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    exact (ENNReal.mul_le_mul_iff_right h2 h2').1 (hsum.trans hle)
  refine ⟨hsum, ⟨_, hpc c₀, hmax⟩, fun hδ4 ↦ ⟨_, hpc c₀, le_trans ?_ hmax⟩⟩
  -- for `δ ≤ 1/4`, `log (k / δ) / 4 ≤ X`
  refine ENNReal.ofReal_le_ofReal ?_
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  have h4 : 4 ≤ (k : ℝ) / δ := by rw [le_div_iff₀ hδ]; linarith
  have hlog4 : Real.log 4 ≤ Real.log (k / δ) := Real.log_le_log (by norm_num) h4
  have hX : Real.log (k / δ) / 4 ≤ X := by
    rw [hXdef]
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ k / δ by linarith), Real.log_four_eq]
  have hden : 0 < (1 - γ) ^ 3 * ε ^ 2 := by positivity
  rw [div_le_div_iff_of_pos_right hden]
  have hk0 : (0 : ℝ) ≤ k := by positivity
  calc 9 * γ / 4096 * (k * Real.log (k / δ)) = 9 * γ / 1024 * (k * (Real.log (k / δ) / 4)) := by
        ring
    _ ≤ 9 * γ / 1024 * (k * X) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX hk0) (by positivity)

end Cslib.Algorithms.Lean.MarkovDecision
