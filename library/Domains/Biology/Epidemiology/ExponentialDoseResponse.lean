/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SpatialMutationWaitingTimes
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.InnerProductSpace.Gleason.Polarization

/-!
# Exponential dose–response and Poisson exposures

Let `P n` be the probability that a host escapes infection after a dose `n ≥ 0`. Suppose that
`P` is nonincreasing on `[0, ∞)`, that `P 0 = 1`, that `P n₀ > 0` for some `n₀ > 0`, and that
`P (n₁ + n₂) = P n₁ * P n₂` for all `n₁, n₂ ≥ 0`. Then there is `α ≥ 0` with
`P n = exp (-(α * n))` for every `n ≥ 0`. A dose `D ≥ 0` with infection probability
`1 - P D = 1 / 2` exists if and only if `α > 0`, and every such dose satisfies `α = log 2 / D`.

Let `V` be measurable with `V t ≥ 0` for every time `t`, and let `ρ ≥ 0`. For exposures at the
points of a Poisson process of rate `ρ` on a set of times `T`, each at time `t` to a dose `V t`,
whose outcomes are independent given the exposure times, with infection probability `1 - P (V t)` at
time `t` (encoded by marks, as described under *Implementation notes*), the infecting exposures form
a Poisson process of intensity `ρ * (1 - exp (-(α * V t)))` on `T`. That rate is at most `ρ` and at
most `α * ρ * V t`, and as a function of the dose it vanishes at dose `0`, where its derivative is
`α * ρ`.

## Main results

* `exponentialDoseResponse`: the escape probability is exponential in the dose; the dose with
  infection probability one half; the bounds on the environmental infection rate and its first
  order at dose `0`; the Poisson process of infecting exposures.

## Implementation notes

Independent outcomes of the exposures are encoded by marks. The exposures are the points
`(t, u)` of a Poisson point set on `ℝ × ℝ` with intensity `ρ dt ⊗ du` on `T × [0, 1]`, where
`t` is the time and `u` is a uniform mark; an exposure counts as infecting, that is, as one that
would infect a susceptible host, when `u < 1 - P (V t)`. By the marking theorem for Poisson
processes (G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press
(2017) (not read; unverified)), this is a Poisson process of exposure times of rate `ρ` on `T`
whose points carry independent marks uniform on `[0, 1]`.

## References

* R. Breban, J. M. Drake, D. E. Stallknecht and P. Rohani, *The role of environmental
  transmission in recurrent avian influenza epidemics*, PLoS Computational Biology 5 (2009),
  e1000346, doi:10.1371/journal.pcbi.1000346, section *Model* (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Domains.Biology.Epidemiology.ExponentialDoseResponse

open Domains.Biology.CancerGenomics.SpatialMutationWaitingTimes (IsIndepPoissonFamily)

universe u

section Proposition

variable {P : ℝ → ℝ}

/-- If `P 0 = 1` and `P (n₁ + n₂) = P n₁ * P n₂` for all `n₁, n₂ ≥ 0`, then
`P (m * n₀) = P n₀ ^ m` for every `n₀ ≥ 0` and every natural number `m`. -/
private lemma pow_eq (h0 : P 0 = 1)
    (hmul : ∀ n₁ n₂, 0 ≤ n₁ → 0 ≤ n₂ → P (n₁ + n₂) = P n₁ * P n₂) {n₀ : ℝ} (hn₀ : 0 ≤ n₀) :
    ∀ m : ℕ, P (m * n₀) = P n₀ ^ m := by
  intro m
  induction m with
  | zero => simp [h0]
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k * n₀ := mul_nonneg (Nat.cast_nonneg k) hn₀
    rw [Nat.cast_succ, add_mul, one_mul, hmul _ _ hk hn₀, ih, pow_succ]

/-- Under the four hypotheses of `exponentialDoseResponse` on `P`, `P n > 0` for every
`n ≥ 0`. -/
private lemma pos_of (hanti : AntitoneOn P (Ici 0)) (h0 : P 0 = 1)
    (hpos : ∃ n₀, 0 < n₀ ∧ 0 < P n₀)
    (hmul : ∀ n₁ n₂, 0 ≤ n₁ → 0 ≤ n₂ → P (n₁ + n₂) = P n₁ * P n₂) :
    ∀ n, 0 ≤ n → 0 < P n := by
  obtain ⟨n₀, hn₀, hPn₀⟩ := hpos
  intro n hn
  obtain ⟨m, hm⟩ := exists_nat_ge (n / n₀)
  have hle : n ≤ m * n₀ := by rwa [div_le_iff₀ hn₀] at hm
  have hm0 : (0 : ℝ) ≤ m * n₀ := mul_nonneg (Nat.cast_nonneg m) hn₀.le
  have := hanti (mem_Ici.2 hn) (mem_Ici.2 hm0) hle
  rw [pow_eq h0 hmul hn₀.le m] at this
  exact lt_of_lt_of_le (pow_pos hPn₀ m) this

/-- Under the four hypotheses of `exponentialDoseResponse` on `P`, there is `α ≥ 0` with
`P n = exp (-(α * n))` for every `n ≥ 0`. The proof takes `α = -log (P 1)`. -/
private lemma exp_form (hanti : AntitoneOn P (Ici 0)) (h0 : P 0 = 1)
    (hpos : ∃ n₀, 0 < n₀ ∧ 0 < P n₀)
    (hmul : ∀ n₁ n₂, 0 ≤ n₁ → 0 ≤ n₂ → P (n₁ + n₂) = P n₁ * P n₂) :
    ∃ α : ℝ, 0 ≤ α ∧ ∀ n, 0 ≤ n → P n = Real.exp (-(α * n)) := by
  have hP := pos_of hanti h0 hpos hmul
  -- `g = -log P` on `[0, ∞)`, extended to an odd function on `ℝ`.
  set g : ℝ → ℝ := fun x => -Real.log (P x) with hg
  have gadd : ∀ a b, 0 ≤ a → 0 ≤ b → g (a + b) = g a + g b := by
    intro a b ha hb
    simp only [hg, hmul a b ha hb, Real.log_mul (hP a ha).ne' (hP b hb).ne']
    ring
  set G : ℝ → ℝ := fun x => if 0 ≤ x then g x else -g (-x) with hG
  have Gadd : ∀ s t : ℝ, G (s + t) = G s + G t := by
    intro s t
    rcases le_or_gt 0 s with hs | hs <;> rcases le_or_gt 0 t with ht | ht <;>
      rcases le_or_gt 0 (s + t) with hst | hst
    · simp only [hG, hs, ht, hst, ↓reduceIte]; exact gadd s t hs ht
    · exact absurd hst (not_lt.2 (add_nonneg hs ht))
    · simp only [hG, hs, (not_le.2 ht), hst, ↓reduceIte]
      have := gadd (s + t) (-t) hst (by linarith)
      rw [show s + t + -t = s by ring] at this
      linarith
    · simp only [hG, hs, (not_le.2 ht), (not_le.2 hst), ↓reduceIte]
      have := gadd (-(s + t)) s (by linarith) hs
      rw [show -(s + t) + s = -t by ring] at this
      linarith
    · simp only [hG, (not_le.2 hs), ht, hst, ↓reduceIte]
      have := gadd (s + t) (-s) hst (by linarith)
      rw [show s + t + -s = t by ring] at this
      linarith
    · simp only [hG, (not_le.2 hs), ht, (not_le.2 hst), ↓reduceIte]
      have := gadd (-(s + t)) t (by linarith) ht
      rw [show -(s + t) + t = -s by ring] at this
      linarith
    · exact absurd hst (not_le.2 (by linarith))
    · simp only [hG, (not_le.2 hs), (not_le.2 ht), (not_le.2 hst), ↓reduceIte]
      have := gadd (-s) (-t) (by linarith) (by linarith)
      rw [show -s + -t = -(s + t) by ring] at this
      linarith
  -- `0 ≤ g x ≤ g 1` for `x ∈ [0, 1]`.
  have gbound : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ g x ∧ g x ≤ g 1 := by
    intro x hx0 hx1
    have h1 : P x ≤ P 0 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hx0) hx0
    have h2 : P 1 ≤ P x := hanti (mem_Ici.2 hx0) (mem_Ici.2 zero_le_one) hx1
    refine ⟨?_, ?_⟩
    · simp only [hg, neg_nonneg]
      exact Real.log_nonpos (hP x hx0).le (h0 ▸ h1)
    · simp only [hg, neg_le_neg_iff]
      exact Real.log_le_log (hP 1 zero_le_one) h2
  have Gbound : ∀ t : ℝ, |t| ≤ 1 → |G t| ≤ g 1 := by
    intro t ht
    rcases le_or_gt 0 t with h | h
    · simp only [hG, h, ↓reduceIte]
      obtain ⟨a, b⟩ := gbound t h (le_trans (le_abs_self t) ht)
      rw [abs_of_nonneg a]; exact b
    · simp only [hG, (not_le.2 h), ↓reduceIte]
      obtain ⟨a, b⟩ := gbound (-t) (by linarith) (by rw [abs_of_neg h] at ht; exact ht)
      rw [abs_neg, abs_of_nonneg a]; exact b
  have hlin := MathlibExt.Analysis.Gleason.additive_bounded_linear G Gadd Gbound
  have hG1 : G 1 = g 1 := by simp [hG]
  refine ⟨g 1, (gbound 1 zero_le_one le_rfl).1, fun n hn => ?_⟩
  have hn' : G n = g n := by simp only [hG, hn, ↓reduceIte]
  have := hlin n
  rw [hn', hG1] at this
  rw [mul_comm, ← this]
  simp only [hg, neg_neg]
  exact (Real.exp_log (hP n hn)).symm

/-- If `P n = exp (-(α * n))` for `n ≥ 0`, `P 0 = 1` and `1 - P D = 1 / 2` for a dose `D ≥ 0`,
then `D > 0` and `α * D = log 2`. -/
private lemma half_dose {α : ℝ} (h0 : P 0 = 1) (hform : ∀ n, 0 ≤ n → P n = Real.exp (-(α * n)))
    {D : ℝ} (hD : 0 ≤ D) (h : 1 - P D = 1 / 2) : 0 < D ∧ α * D = Real.log 2 := by
  have hD0 : D ≠ 0 := by
    rintro rfl
    rw [h0] at h
    norm_num at h
  refine ⟨lt_of_le_of_ne hD (Ne.symm hD0), ?_⟩
  rw [hform D hD] at h
  have he : Real.exp (-(α * D)) = (2 : ℝ)⁻¹ := by linarith
  have hlog : -(α * D) = Real.log (2 : ℝ)⁻¹ := by rw [← he, Real.log_exp]
  rw [Real.log_inv] at hlog
  linarith

end Proposition

section Corollary

/-- For `ρ ≥ 0`, a measurable `q ≤ 1` and a measurable set `A`, the measure
`(ρ • λ_T) ⊗ λ_[0,1]` of the pairs `(t, u)` with `t ∈ A` and `u < q t` is the measure of `A`
under `λ_T` with density `ρ * q`, read as `0` where `q` is negative. -/
private lemma intensity_eq {ρ : ℝ} (hρ : 0 ≤ ρ) (T : Set ℝ) {q : ℝ → ℝ} (hq : Measurable q)
    (hq1 : ∀ t, q t ≤ 1) {A : Set ℝ} (hA : MeasurableSet A) :
    ((ENNReal.ofReal ρ • volume.restrict T).prod (volume.restrict (Icc (0 : ℝ) 1)))
        {z : ℝ × ℝ | z.1 ∈ A ∧ z.2 < q z.1} =
      (volume.restrict T).withDensity (fun t => ENNReal.ofReal (ρ * q t)) A := by
  have hB : MeasurableSet {z : ℝ × ℝ | z.1 ∈ A ∧ z.2 < q z.1} :=
    (hA.preimage measurable_fst).inter (measurableSet_lt measurable_snd (hq.comp measurable_fst))
  have hsec : ∀ x : ℝ, (volume.restrict (Icc (0 : ℝ) 1))
      (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 ∈ A ∧ z.2 < q z.1}) =
        A.indicator (fun t => ENNReal.ofReal (q t)) x := by
    intro x
    by_cases hx : x ∈ A
    · have hpre : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 ∈ A ∧ z.2 < q z.1} = Iio (q x) := by
        ext u; simp [hx]
      have hIco : Iio (q x) ∩ Icc 0 1 = Ico 0 (q x) := by
        ext u
        simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith [hq1 x]⟩
      rw [hpre, indicator_of_mem hx, Measure.restrict_apply measurableSet_Iio, hIco,
        Real.volume_Ico, sub_zero]
    · have hpre : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 ∈ A ∧ z.2 < q z.1} = ∅ := by
        ext u; simp [hx]
      rw [hpre, indicator_of_notMem hx, measure_empty]
  rw [Measure.prod_apply hB, withDensity_apply _ hA, lintegral_smul_measure]
  simp_rw [hsec]
  rw [lintegral_indicator hA, smul_eq_mul, ← lintegral_const_mul]
  · refine lintegral_congr fun t => ?_
    rw [ENNReal.ofReal_mul hρ]
  · exact ENNReal.measurable_ofReal.comp hq

end Corollary

/-- **Exponential dose–response, existence of a half-infection dose, and thinning of Poisson
exposures.** Let `P : ℝ → ℝ` be nonincreasing on `[0, ∞)`, with `P 0 = 1`, `P n₀ > 0` for some
`n₀ > 0`, and `P (n₁ + n₂) = P n₁ * P n₂` for all `n₁, n₂ ≥ 0`. Then there is `α ≥ 0` with the
following properties.

1. For every `n ≥ 0`, `P n = exp (-(α * n))` and `1 - P n = 1 - exp (-(α * n))`.
2. For every `D ≥ 0` with `1 - P D = 1 / 2`, `α = log 2 / D`.
3. Some `D ≥ 0` satisfies `1 - P D = 1 / 2` if and only if `α > 0`.
4. For all `ρ, v, s ≥ 0`, `ρ * (1 - exp (-(α * v))) ≤ ρ` and
   `ρ * (1 - exp (-(α * v))) * s ≤ α * ρ * v * s`.
5. For all real `ρ` and `s`, the function `v ↦ ρ * (1 - exp (-(α * v))) * s` has derivative
   `α * ρ * s` at `v = 0`.
6. Let `μ` be a measure on a measurable space `Ω`, let `ρ ≥ 0`, let `T ⊆ ℝ` be any set of times,
   let `V : ℝ → ℝ` be measurable with `V t ≥ 0` for every `t`, and let `X ω ⊆ ℝ × ℝ` be a
   Poisson point set under `μ` (`IsIndepPoissonFamily`, with one index) of intensity
   `(ρ • λ_T) ⊗ λ_[0,1]`, where `λ_T` is Lebesgue measure restricted to `T` and `λ_[0,1]` is
   Lebesgue measure restricted to `[0, 1]`. Let `ν` be the measure `λ_T` with density
   `ρ * (1 - exp (-(α * V t)))`. Then for every `k`, and all pairwise disjoint measurable sets
   `A 0, …, A (k - 1) ⊆ ℝ` with `ν (A j) < ∞`, the counts
   `#(X ω ∩ {(t, u) | t ∈ A j ∧ u < 1 - P (V t)})`, read in `[0, ∞]`, map `μ` to the product
   over `j` of the Poisson laws of means `ν (A j)`: under `μ` they are independent Poisson
   variables of these means.

In the model, `P n` is the probability that a host escapes infection after a dose `n` (a number
of virions, treated as a nonnegative real), and the functional equation says that escaping one
dose does not change the response to the next. The theorem does not assume `0 ≤ P n ≤ 1`, nor
anything about `P` at negative doses; an escape probability `P` with values in `[0, 1]` that
satisfies the four hypotheses above is the case of the model. Item 1 gives the exponential
dose–response, with infection probability `1 - exp (-(α * n))`; item 2 is
`α = log 2 / ID₅₀` for a dose `ID₅₀ ≥ 0` at which half of the exposed hosts are infected, and
item 3 says that such a dose exists exactly when `α > 0`.

In item 6 a point `(t, u)` of `X ω` is an exposure at time `t` to the environmental virus pool, a
dose `V t`, with an independent mark `u` uniform on `[0, 1]`; the exposure counts as infecting,
that is, as one that would infect a susceptible host, when `u < 1 - P (V t)`, which, given its
time `t`, has probability `1 - P (V t)`. Item 6 says that the
infecting exposures form a Poisson process in time of intensity `ρ * (1 - exp (-(α * V t)))` on `T`;
the times `T = [0, ∞)` and `T = ℝ` are the cases of a Poisson exposure process of rate `ρ` on the
half-line and on the line. Items 4 and 5 are about this rate and about the environmental
transmission term `ρ * (1 - exp (-(α * v))) * s` for `s` susceptible hosts at virus pool `v`: the
rate is at most `ρ`, the term is at most `α * ρ * v * s`, and, since the term vanishes at `v = 0`,
to first order in `v` at `v = 0` the term is `α * ρ * v * s`. -/
theorem exponentialDoseResponse {P : ℝ → ℝ} (hanti : AntitoneOn P (Ici 0)) (h0 : P 0 = 1)
    (hpos : ∃ n₀, 0 < n₀ ∧ 0 < P n₀)
    (hmul : ∀ n₁ n₂, 0 ≤ n₁ → 0 ≤ n₂ → P (n₁ + n₂) = P n₁ * P n₂) :
    ∃ α : ℝ, 0 ≤ α ∧
      (∀ n, 0 ≤ n → P n = Real.exp (-(α * n)) ∧ 1 - P n = 1 - Real.exp (-(α * n))) ∧
      (∀ D, 0 ≤ D → 1 - P D = 1 / 2 → α = Real.log 2 / D) ∧
      ((∃ D, 0 ≤ D ∧ 1 - P D = 1 / 2) ↔ 0 < α) ∧
      (∀ ρ v s : ℝ, 0 ≤ ρ → 0 ≤ v → 0 ≤ s →
        ρ * (1 - Real.exp (-(α * v))) ≤ ρ ∧
          ρ * (1 - Real.exp (-(α * v))) * s ≤ α * ρ * v * s) ∧
      (∀ ρ s : ℝ, HasDerivAt (fun v => ρ * (1 - Real.exp (-(α * v))) * s) (α * ρ * s) 0) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (ρ : ℝ) (T : Set ℝ) (V : ℝ → ℝ)
        (X : Ω → Set (ℝ × ℝ)), 0 ≤ ρ → Measurable V → (∀ t, 0 ≤ V t) →
        IsIndepPoissonFamily μ (fun _ : Unit => X)
          (fun _ => (ENNReal.ofReal ρ • volume.restrict T).prod
            (volume.restrict (Icc (0 : ℝ) 1))) →
        ∀ (k : ℕ) (A : Fin k → Set ℝ), (∀ j, MeasurableSet (A j)) →
          (∀ j, (volume.restrict T).withDensity
            (fun t => ENNReal.ofReal (ρ * (1 - Real.exp (-(α * V t))))) (A j) ≠ ∞) →
          Pairwise (fun j j' => Disjoint (A j) (A j')) →
          μ.map (fun ω j => ((X ω ∩ {z : ℝ × ℝ | z.1 ∈ A j ∧ z.2 < 1 - P (V z.1)}).encard :
              ℝ≥0∞)) =
            Measure.pi fun j => (poissonMeasure ((volume.restrict T).withDensity
              (fun t => ENNReal.ofReal (ρ * (1 - Real.exp (-(α * V t))))) (A j)).toNNReal).map
                (Nat.cast : ℕ → ℝ≥0∞) := by
  obtain ⟨α, hα, hform⟩ := exp_form hanti h0 hpos hmul
  refine ⟨α, hα, fun n hn => ⟨hform n hn, by rw [hform n hn]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro D hD h
    obtain ⟨hDpos, hαD⟩ := half_dose h0 hform hD h
    exact eq_div_of_mul_eq hDpos.ne' hαD
  · constructor
    · rintro ⟨D, hD, h⟩
      obtain ⟨hDpos, hαD⟩ := half_dose h0 hform hD h
      rcases hα.lt_or_eq with hlt | heq
      · exact hlt
      · rw [← heq, zero_mul] at hαD
        exact absurd hαD.symm (Real.log_pos one_lt_two).ne'
    · intro hαpos
      have hD : 0 ≤ Real.log 2 / α := div_nonneg (Real.log_nonneg one_le_two) hαpos.le
      refine ⟨Real.log 2 / α, hD, ?_⟩
      rw [hform _ hD, mul_div_cancel₀ _ hαpos.ne', Real.exp_neg, Real.exp_log two_pos]
      norm_num
  · intro ρ v s hρ hv hs
    have he := Real.exp_pos (-(α * v))
    have h1 : 1 - Real.exp (-(α * v)) ≤ α * v := by
      linarith [Real.add_one_le_exp (-(α * v))]
    refine ⟨by nlinarith [mul_nonneg hρ he.le], ?_⟩
    calc ρ * (1 - Real.exp (-(α * v))) * s ≤ ρ * (α * v) * s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hρ) hs
      _ = α * ρ * v * s := by ring
  · intro ρ s
    have h := ((((hasDerivAt_id (0 : ℝ)).const_mul α).neg.exp).const_sub 1).const_mul ρ
      |>.mul_const s
    convert h using 1
    · rfl
    · rw [show (-fun y : ℝ => α * id y) 0 = 0 by simp, Real.exp_zero]
      ring
  · intro Ω _ μ ρ T V X hρ hV hV0 hX k A hA hfin hdisj
    have hq : (fun t => 1 - P (V t)) = fun t => 1 - Real.exp (-(α * V t)) :=
      funext fun t => by rw [hform _ (hV0 t)]
    have hqm : Measurable fun t => 1 - P (V t) := by rw [hq]; fun_prop
    have hq1 : ∀ t, 1 - P (V t) ≤ 1 := fun t => by
      rw [hform _ (hV0 t)]; linarith [Real.exp_pos (-(α * V t))]
    have hν : (fun t => ENNReal.ofReal (ρ * (1 - Real.exp (-(α * V t))))) =
        fun t => ENNReal.ofReal (ρ * (1 - P (V t))) :=
      funext fun t => by rw [hform _ (hV0 t)]
    have key : ∀ j, ((ENNReal.ofReal ρ • volume.restrict T).prod
        (volume.restrict (Icc (0 : ℝ) 1))) {z : ℝ × ℝ | z.1 ∈ A j ∧ z.2 < 1 - P (V z.1)} =
          (volume.restrict T).withDensity
            (fun t => ENNReal.ofReal (ρ * (1 - Real.exp (-(α * V t))))) (A j) := by
      intro j
      rw [hν]
      exact intensity_eq hρ T hqm hq1 (hA j)
    have := hX k (fun _ => ()) (fun j => {z : ℝ × ℝ | z.1 ∈ A j ∧ z.2 < 1 - P (V z.1)})
      (fun j => ((hA j).preimage measurable_fst).inter
        (measurableSet_lt measurable_snd (hqm.comp measurable_fst)))
      (fun j => by rw [key j]; exact hfin j)
      (fun j j' hne _ => Set.disjoint_left.2 fun z hz hz' =>
        Set.disjoint_left.1 (hdisj hne) hz.1 hz'.1)
    simp only [key] at this
    exact this

end Domains.Biology.Epidemiology.ExponentialDoseResponse
