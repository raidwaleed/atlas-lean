/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.PerTokenPerplexity

/-!
# Perplexity of a uniform next-token predictor

This module proves that if a next-token predictor assigns uniform probability $1 / |V|$ to every
token of a finite nonempty vocabulary $V$ at every history of ordinary (non-stop) tokens, then its
per-token perplexity on any nonempty corpus of complete sentences equals $|V|$.
-/

@[expose] public section

namespace Cslib.MachineLearning.InformationTheory

open scoped ENNReal BigOperators

/-- Every prefix occurring in `heldOutTokenSample stop (.inr sentences)` consists purely of
ordinary (non-stop) tokens. -/
private lemma mem_heldOutTokenSample_inr_exists_prefix {V : Type*} (stop : V)
    (sentences : List (List {token : V // token ≠ stop}))
    {p : List V × V} (hp : p ∈ heldOutTokenSample stop (.inr sentences)) :
    ∃ c : List {token : V // token ≠ stop}, p.1 = c.map Subtype.val := by
  simp only [heldOutTokenSample, List.mem_flatMap, tokenStreamSample, List.mem_ofFn] at hp
  obtain ⟨sentence, _, i, hi⟩ := hp
  refine ⟨sentence.take i.val, ?_⟩
  rw [← hi]
  have hle : i.val ≤ (sentence.map Subtype.val).length := by
    have := i.isLt
    simp only [List.length_append, List.length_map, List.length_singleton] at this ⊢
    omega
  rw [List.take_append_of_le_length hle, List.map_take]

/-- **Perplexity of a uniform next-token predictor.** Let `V` be a finite nonempty output
vocabulary including `stop`, with cardinality `k`. If a next-token predictor assigns probability
`1 / k` to every output at every history of ordinary tokens, its per-token perplexity on any
nonempty corpus of complete sentences is `k`.

Ordinary sentence tokens exclude `stop`. The sentence branch of `perTokenPerplexity` starts
with an empty history for each sentence, scores its tokens in order and then one final `stop`,
and normalizes by the positive total number of scored positions, including those stops.
A marker supplied only as initial context is not scored.
If `stop` is the only output, every nonempty corpus of empty sentences has perplexity `1`.

Source: Michael Collins, *Language Modeling*, §1.3.3, uniform-model example on p. 10,
https://www.cs.columbia.edu/~mcollins/lm-spring2013.pdf. -/
theorem perTokenPerplexity_uniform {V : Type*} [Fintype V] [Nonempty V]
    (q : List V → PMF V) (stop : V)
    (sentences : List (List {token : V // token ≠ stop}))
    (hsentences : sentences ≠ [])
    (huniform : ∀ (c : List {token : V // token ≠ stop}) (w : V),
      q (c.map Subtype.val) w = (Fintype.card V : ℝ≥0∞)⁻¹) :
    perTokenPerplexity q stop (.inr sentences) = some (Fintype.card V : ℝ≥0∞) := by
  obtain ⟨hN_eq, _, hspec⟩ := perTokenPerplexity_spec q stop (.inr sentences)
  set D := heldOutTokenSample stop (.inr sentences)
  set N := D.length
  have hN_ne : N ≠ 0 := by
    cases sentences with
    | nil => exact absurd rfl hsentences
    | cons s ss =>
      simp only [List.map_cons, List.sum_cons] at hN_eq
      omega
  have hterm : ∀ i : Fin N, q (D.get i).1 (D.get i).2 = (Fintype.card V : ℝ≥0∞)⁻¹ := by
    intro i
    obtain ⟨c, hc⟩ := mem_heldOutTokenSample_inr_exists_prefix stop sentences (List.get_mem D i)
    rw [hc]
    exact huniform c (D.get i).2
  have hL_eq : (∏ i : Fin N, q (D.get i).1 (D.get i).2) =
      ((Fintype.card V : ℝ≥0∞)⁻¹) ^ N := by
    simp_rw [hterm]
    simp
  have hk_ne_top : (Fintype.card V : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hk_inv_pos : (0 : ℝ≥0∞) < (Fintype.card V : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.mpr hk_ne_top
  have hL_pos : (0 : ℝ≥0∞) < ∏ i : Fin N, q (D.get i).1 (D.get i).2 := by
    rw [hL_eq]
    exact ENNReal.pow_pos hk_inv_pos N
  rw [(hspec hN_ne).2.2.1 hL_pos, hL_eq]
  congr 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN_ne
  calc ((Fintype.card V : ℝ≥0∞)⁻¹ ^ N) ^ (-1 / (N : ℝ))
      = ((Fintype.card V : ℝ≥0∞)⁻¹ ^ (N : ℝ)) ^ (-1 / (N : ℝ)) := by
        rw [ENNReal.rpow_natCast]
    _ = (Fintype.card V : ℝ≥0∞)⁻¹ ^ ((N : ℝ) * (-1 / (N : ℝ))) := by
        rw [← ENNReal.rpow_mul]
    _ = (Fintype.card V : ℝ≥0∞)⁻¹ ^ (-1 : ℝ) := by
        congr 1
        field_simp [hN_pos.ne']
    _ = (Fintype.card V : ℝ≥0∞) := by
        rw [ENNReal.rpow_neg_one, inv_inv]

end Cslib.MachineLearning.InformationTheory

end
