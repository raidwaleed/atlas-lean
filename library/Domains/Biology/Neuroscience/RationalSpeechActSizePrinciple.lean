/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Card

/-!
# Size principle for the rational speech act speaker

A reference game has finitely many referents and words, each word literally true of a nonempty
set of referents. The rational speech act model has a literal listener, uniform on the referents
a word is true of; a speaker who chooses among the words true of the intended referent by a
soft-max rule on informativeness minus cost; and a pragmatic listener who inverts the speaker by
Bayes' rule. With rationality parameter one and constant cost, the speaker chooses a true word in
inverse proportion to the size of its extension (the size principle), and the pragmatic listener
has a closed form.

## Main results

* `Domains.Biology.Neuroscience.RationalSpeechAct.speaker_size_principle`: the speaker and
  pragmatic-listener formulas.

## References

* M. C. Frank and N. D. Goodman, *Predicting Pragmatic Reasoning in Language Games*, Science 336
  (2012), 998, doi:10.1126/science.1218633, Eqs. (1)–(2) and Supplementary Text, Eqs. (S1)–(S4).
* N. D. Goodman and M. C. Frank, *Pragmatic language interpretation as probabilistic inference*,
  Trends in Cognitive Sciences 20 (2016), 818–829, doi:10.1016/j.tics.2016.08.005, Section 2.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.RationalSpeechAct

open Finset

/-- **Reference game.** Finitely many referents `R` and words `W`; each word `w` has a nonempty
extension `ext w`, the set of referents it is literally true of, and every referent has at least
one word true of it. -/
structure ReferenceGame (R W : Type*) [Fintype R] [Fintype W] where
  /-- The extension of each word: the referents it is literally true of. -/
  ext : W → Finset R
  /-- Every extension is nonempty. -/
  ext_nonempty : ∀ w, (ext w).Nonempty
  /-- Every referent has a word true of it. -/
  exists_true_word : ∀ r, ∃ w, r ∈ ext w

variable {R W : Type*} [Fintype R] [Fintype W] [DecidableEq R]

namespace ReferenceGame

variable (G : ReferenceGame R W)

/-- The words true of the referent `r`: those whose extension contains `r`. -/
def trueWords (r : R) : Finset W :=
  univ.filter fun w => r ∈ G.ext w

/-- **Literal listener.** On hearing `w`, uniform on its extension: `1 / |w|` for a referent in
the extension, `0` otherwise, where `|w|` is the number of referents in the extension. -/
noncomputable def literalListener (w : W) (r : R) : ℝ :=
  if r ∈ G.ext w then 1 / ((G.ext w).card : ℝ) else 0

/-- The speaker's utility of the word `w` for the intended referent `r` with cost `c`: the log
probability of `r` under the literal listener minus the cost, `log L₀(r | w) - c(w)`. -/
noncomputable def utility (c : W → ℝ) (w : W) (r : R) : ℝ :=
  Real.log (G.literalListener w r) - c w

/-- **Speaker.** With rationality parameter `λ` and cost `c`, the speaker meaning `r` chooses
among the words true of `r` with probabilities proportional to `exp (λ · U(w; r))`, and gives
probability `0` to every other word. -/
noncomputable def speaker (lam : ℝ) (c : W → ℝ) (r : R) (w : W) : ℝ :=
  if r ∈ G.ext w then
    Real.exp (lam * G.utility c w r) /
      ∑ w' ∈ G.trueWords r, Real.exp (lam * G.utility c w' r)
  else 0

/-- **Pragmatic listener.** Inverting the speaker by Bayes' rule with prior `P`: the speaker
probability of `w` for `r` times `P r`, divided by the sum of these products over all
referents. The posterior is meant when that denominator is positive (otherwise the division by
zero gives `0`). -/
noncomputable def pragmaticListener (lam : ℝ) (c : W → ℝ) (P : R → ℝ) (w : W) (r : R) : ℝ :=
  G.speaker lam c r w * P r / ∑ r', G.speaker lam c r' w * P r'

/-- The speaker normalizer `Z(r) = ∑_{w' ∈ W_r} |w'|⁻¹` over the words true of `r`. -/
noncomputable def normalizer (r : R) : ℝ :=
  ∑ w' ∈ G.trueWords r, ((G.ext w').card : ℝ)⁻¹

private theorem mem_trueWords {r : R} {w : W} : w ∈ G.trueWords r ↔ r ∈ G.ext w := by
  simp [trueWords]

omit [DecidableEq R] in
private theorem card_ext_pos (w : W) : (0 : ℝ) < (G.ext w).card := by
  exact_mod_cast (G.ext_nonempty w).card_pos

private theorem normalizer_pos {r : R} {w : W} (h : r ∈ G.ext w) : 0 < G.normalizer r := by
  unfold normalizer
  have hw : w ∈ G.trueWords r := G.mem_trueWords.2 h
  exact lt_of_lt_of_le (inv_pos.2 (G.card_ext_pos w))
    (single_le_sum (fun w' _ => (inv_pos.2 (G.card_ext_pos w')).le) hw)

-- With rationality one and constant cost `c₀`, the soft-max weight of a true word is
-- `|w|⁻¹ e^{-c₀}`.
private theorem exp_utility_of_mem {c : W → ℝ} {c0 : ℝ} (hc : ∀ w, c w = c0) {r : R} {w : W}
    (h : r ∈ G.ext w) :
    Real.exp (1 * G.utility c w r) = ((G.ext w).card : ℝ)⁻¹ * Real.exp (-c0) := by
  have hL : G.literalListener w r = ((G.ext w).card : ℝ)⁻¹ := by
    simp only [literalListener, h, ↓reduceIte, one_div]
  rw [one_mul, utility, hL, hc, Real.exp_sub, Real.exp_log (inv_pos.2 (G.card_ext_pos w)),
    Real.exp_neg, div_eq_mul_inv]

/-- **Size principle for the rational speech act speaker.** In a reference game with
rationality parameter `λ = 1` and constant cost `c ≡ c₀`:

1. for every referent `r` and every word `w` true of `r`, the speaker chooses `w` with
   probability `S₁(w | r) = |w|⁻¹ / Z(r)`, where `Z(r) = ∑_{w' ∈ W_r} |w'|⁻¹`;
2. for every nonnegative prior `P` (for instance a prior distribution) and every word `w` whose
   extension contains a referent of positive prior probability, the denominator of the pragmatic
   listener is positive, and the pragmatic listener is
   `L₁(r | w) = (P(r) / Z(r)) / ∑_{r' ∈ ⟦w⟧} P(r') / Z(r')` for `r` in the extension of `w` and
   `0` otherwise.

Source: Frank and Goodman (2012), Eqs. (1)–(2) and Supplementary Text, Eqs. (S1)–(S4),
doi:10.1126/science.1218633; Goodman and Frank (2016), Section 2,
doi:10.1016/j.tics.2016.08.005. The proof is derived here. -/
theorem speaker_size_principle {c : W → ℝ} {c0 : ℝ} (hc : ∀ w, c w = c0) :
    (∀ r w, r ∈ G.ext w →
      G.speaker 1 c r w = ((G.ext w).card : ℝ)⁻¹ / G.normalizer r) ∧
    ∀ (P : R → ℝ), (∀ r, 0 ≤ P r) → ∀ w, (∃ r ∈ G.ext w, 0 < P r) →
      0 < ∑ r', G.speaker 1 c r' w * P r' ∧
      ∀ r, G.pragmaticListener 1 c P w r =
        if r ∈ G.ext w then
          (P r / G.normalizer r) / ∑ r' ∈ G.ext w, P r' / G.normalizer r'
        else 0 := by
  have hS : ∀ r w, r ∈ G.ext w →
      G.speaker 1 c r w = ((G.ext w).card : ℝ)⁻¹ / G.normalizer r := by
    intro r w h
    have hsum : ∑ w' ∈ G.trueWords r, Real.exp (1 * G.utility c w' r) =
        G.normalizer r * Real.exp (-c0) := by
      rw [normalizer, sum_mul]
      exact sum_congr rfl fun w' hw' => G.exp_utility_of_mem hc (G.mem_trueWords.1 hw')
    simp only [speaker, h, ↓reduceIte]
    rw [hsum, G.exp_utility_of_mem hc h, mul_div_mul_right _ _ (Real.exp_pos _).ne']
  refine ⟨hS, fun P hP w ⟨r0, hr0, hPr0⟩ => ?_⟩
  set k : ℝ := ((G.ext w).card : ℝ)⁻¹ with hk
  have hk0 : 0 < k := inv_pos.2 (G.card_ext_pos w)
  -- The denominator of the pragmatic listener.
  have hden : ∑ r', G.speaker 1 c r' w * P r' =
      k * ∑ r' ∈ G.ext w, P r' / G.normalizer r' := by
    have hterm : ∀ r', G.speaker 1 c r' w * P r' =
        if r' ∈ G.ext w then k * (P r' / G.normalizer r') else 0 := by
      intro r'
      by_cases h : r' ∈ G.ext w
      · simp only [h, ↓reduceIte]
        rw [hS r' w h, hk]
        ring
      · simp only [h, ↓reduceIte, speaker, zero_mul]
    simp_rw [hterm]
    rw [sum_ite_mem, univ_inter, mul_sum]
  have hpos : 0 < ∑ r' ∈ G.ext w, P r' / G.normalizer r' :=
    lt_of_lt_of_le (div_pos hPr0 (G.normalizer_pos hr0))
      (single_le_sum (fun r' hr' => div_nonneg (hP r') (G.normalizer_pos hr').le) hr0)
  refine ⟨by rw [hden]; exact mul_pos hk0 hpos, fun r => ?_⟩
  rw [pragmaticListener, hden]
  by_cases h : r ∈ G.ext w
  · simp only [h, ↓reduceIte]
    rw [hS r w h, ← hk, show k / G.normalizer r * P r = k * (P r / G.normalizer r) by ring,
      mul_div_mul_left _ _ hk0.ne']
  · simp only [h, ↓reduceIte, speaker, zero_mul, zero_div]

end ReferenceGame

end Domains.Biology.Neuroscience.RationalSpeechAct
