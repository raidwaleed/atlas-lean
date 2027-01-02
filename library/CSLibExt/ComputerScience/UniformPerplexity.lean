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

This module proves that a next-token predictor which assigns probability `1 / k` to every
output at every history of ordinary tokens has per-token perplexity `k` on any nonempty corpus
of complete sentences, where `k` is the cardinality of the finite nonempty output vocabulary.

## Main results

* `Cslib.MachineLearning.InformationTheory.perTokenPerplexity_uniform`: per-token perplexity
  of a uniform next-token predictor equals the vocabulary size.

## References

* Michael Collins, *Language Modeling*, §1.3.3, uniform-model example on p. 10,
  https://www.cs.columbia.edu/~mcollins/lm-spring2013.pdf.
-/

@[expose] public section

namespace Cslib.MachineLearning.InformationTheory

open scoped ENNReal BigOperators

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
public theorem perTokenPerplexity_uniform {V : Type*} [Fintype V] [Nonempty V]
    (q : List V → PMF V) (stop : V)
    (sentences : List (List {token : V // token ≠ stop}))
    (hsentences : sentences ≠ [])
    (huniform : ∀ (c : List {token : V // token ≠ stop}) (w : V),
      q (c.map Subtype.val) w = (Fintype.card V : ℝ≥0∞)⁻¹) :
    perTokenPerplexity q stop (.inr sentences) = some (Fintype.card V : ℝ≥0∞) := by
  obtain ⟨hlen, -, hscore⟩ := perTokenPerplexity_spec q stop (.inr sentences)
  let sample := heldOutTokenSample stop (.inr sentences)
  have hN : sample.length ≠ 0 := by
    intro hz
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil sentences hsentences
    exact Nat.succ_ne_zero s.length (List.sum_eq_zero_iff_forall_eq_nat.mp
      (hlen.symm.trans hz) _ (List.mem_map_of_mem hs))
  have hall : ∀ p ∈ sample, q p.1 p.2 = (Fintype.card V : ℝ≥0∞)⁻¹ := by
    intro p hp
    simp only [sample, heldOutTokenSample, List.mem_flatMap, tokenStreamSample,
      List.mem_ofFn] at hp
    obtain ⟨s, _, j, rfl⟩ := hp
    have hj : j.val ≤ (s.map Subtype.val).length := by
      simpa [Nat.lt_succ_iff] using j.isLt
    simp only [List.take_append_of_le_length hj, ← List.map_take]
    exact huniform _ _
  have hL : ∏ i : Fin sample.length, q (sample.get i).1 (sample.get i).2 =
      (Fintype.card V : ℝ≥0∞) ^ (-(sample.length : ℝ)) :=
    (Finset.prod_congr rfl fun i _ => hall _ (List.get_mem sample i)).trans
      (by simp [ENNReal.rpow_neg, ENNReal.inv_pow])
  have hpos : 0 < (Fintype.card V : ℝ≥0∞) ^ (-(sample.length : ℝ)) :=
    ENNReal.rpow_pos (Nat.cast_pos.mpr Fintype.card_pos) (ENNReal.natCast_ne_top _)
  have hexp : -(sample.length : ℝ) * (-1 / sample.length) = 1 := by
    field_simp
  rw [(hscore hN).2.2.1 (hL ▸ hpos), hL, ← ENNReal.rpow_mul, hexp, ENNReal.rpow_one]

end Cslib.MachineLearning.InformationTheory

end
