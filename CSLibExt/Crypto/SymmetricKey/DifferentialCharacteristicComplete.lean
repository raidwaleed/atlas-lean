/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.DifferentialTransition
public import Mathlib.Probability.Independence.Basic

/-!
# Differential transition probabilities and Heys's characteristic estimate

This module proves `differentialTransition_characteristic`, collecting the four core properties
of differential cryptanalysis from Heys (*Cryptologia* 26(3):189–221, 2002, §§4.1–4.3):

1. **Difference distribution table (DDT) normalization and count recovery**: for $n \ge 1$,
   each entry $\operatorname{DTP}(F, a, b)$ equals the normalized count $|\{x : F(x) \oplus
   F(x \oplus a) = b\}| / 2^n \in \mathbb{Q}$, with integer counts recovered by multiplying by
   $2^n$.
2. **Boundary-sequence characterization**: round difference pairs form a differential
   characteristic iff they arise from a sequence $\Delta$ of shared boundary differences.
3. **Adjacent-round criterion**: for a nonempty round sequence, compatibility is equivalent to
   every round's output difference matching the next round's input difference.
4. **Heys's product estimate under independence**: for a finite family $\iota$ of S-box
   occurrences across rounds, if the active transition events ($a_i \ne 0$) are measurable,
   mutually independent (`iIndepSet`), and carry their uniform-input DDT probabilities, then
   their intersection has probability
   $\prod_{i : a_i \ne 0} \operatorname{DTP}(S_i, a_i, b_i)$.

## References

* Howard M. Heys, *A Tutorial on Linear and Differential Cryptanalysis*,
  Cryptologia 26(3):189–221 (2002), §§4.1–4.3.
  https://www.engr.mun.ca/~howard/PAPERS/ldc_tutorial.pdf
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Cslib.Crypto.SymmetricKey

/-- Heys's characteristic probability estimate: multiply the difference-distribution entries
of the active S-box occurrences, indexed across all rounds by the finite type `ι`.
An occurrence is active when its input difference is nonzero (Heys, §§4.2–4.3). -/
def differentialCharacteristicEstimate {ι : Type*} [Fintype ι] (n m : ι → ℕ)
    (S : (i : ι) → BitVec (n i) → BitVec (m i))
    (a : (i : ι) → BitVec (n i)) (b : (i : ι) → BitVec (m i)) : ℚ :=
  ∏ i ∈ Finset.univ.filter (fun i => a i ≠ 0), differentialTransitionProb (S i) (a i) (b i)

/-- **Differential transition probabilities and characteristics.** For `n ≥ 1`, each entry
of the difference distribution table is the number of uniformly sampled inputs producing
its XOR difference pair divided by `2^n`. Quantifying over every pair gives the entire table,
with counts recovered by multiplying its entries by `2^n`. Round difference pairs form a
characteristic exactly when they arise from a sequence of shared boundary differences;
for a nonempty round sequence this is equivalent to adjacent boundaries matching.

For a substitution–permutation network, `ι` indexes S-box occurrences across all rounds.
Inactive boxes have zero input and output difference. In a probability model whose active
transition events have the uniform-input table probabilities and are mutually independent
across boxes and rounds, the probability of their intersection is the product estimate.
Measurability and a probability measure make this independence model precise. This product
is Heys's estimate for a cipher characteristic, not an unconditional equality for the
actual distribution of uniform plaintexts and keys. Boundary compatibility alone imposes
no realizability or positivity requirement.

Source: Howard M. Heys, *A Tutorial on Linear and Differential Cryptanalysis*,
Cryptologia 26(3):189–221 (2002), §§4.1–4.3.
https://www.engr.mun.ca/~howard/PAPERS/ldc_tutorial.pdf -/
theorem differentialTransition_characteristic :
    (∀ (n m : ℕ), 1 ≤ n → ∀ (F : BitVec n → BitVec m) (a : BitVec n) (b : BitVec m),
      differentialTransitionProb F a b =
        (Finset.univ.filter (fun x => F x ^^^ F (x ^^^ a) = b)).card / (2 : ℚ) ^ n ∧
      differentialTransitionProb F a b * (2 : ℚ) ^ n =
        (Finset.univ.filter (fun x => F x ^^^ F (x ^^^ a) = b)).card) ∧
    (∀ (r : ℕ) (w : Fin (r + 1) → ℕ)
      (d : (i : Fin r) → BitVec (w i.castSucc) × BitVec (w i.succ)),
      IsDifferentialCharacteristic d ↔
        ∃ Δ : (j : Fin (r + 1)) → BitVec (w j),
          ∀ i, d i = (Δ i.castSucc, Δ i.succ)) ∧
    (∀ (r : ℕ) (w : Fin (r + 2) → ℕ)
      (d : (i : Fin (r + 1)) → BitVec (w i.castSucc) × BitVec (w i.succ)),
      IsDifferentialCharacteristic d ↔ ∀ i : Fin r, (d i.castSucc).2 = (d i.succ).1) ∧
    (∀ (ι Ω : Type*) [Fintype ι] [MeasurableSpace Ω] (n m : ι → ℕ)
      (S : (i : ι) → BitVec (n i) → BitVec (m i))
      (a : (i : ι) → BitVec (n i)) (b : (i : ι) → BitVec (m i))
      (μ : Measure Ω) [IsProbabilityMeasure μ] (E : ι → Set Ω),
      (∀ i, a i = 0 → b i = 0) → (∀ i, MeasurableSet (E i)) →
      iIndepSet (fun i : {i : ι // a i ≠ 0} => E i.val) μ →
      (∀ i, a i ≠ 0 → μ (E i) =
        ENNReal.ofReal (differentialTransitionProb (S i) (a i) (b i) : ℝ)) →
      μ (⋂ i ∈ Finset.univ.filter (fun i => a i ≠ 0), E i) =
        ENNReal.ofReal (differentialCharacteristicEstimate n m S a b : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n m _ F a b
    exact ⟨rfl, (differentialTransitionProb_eq_iff F a b _).mp rfl⟩
  · intro r w d
    exact Iff.rfl
  · intro r w d
    exact isDifferentialCharacteristic_iff_adjacent d
  · intro ι Ω _ _ n m S a b μ _ E _ hMeas hIndep hProb
    have hinter : (⋂ i ∈ Finset.univ.filter (fun i => a i ≠ 0), E i) =
        ⋂ i ∈ (Finset.univ : Finset {i : ι // a i ≠ 0}), E i.val := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.forall,
        true_imp_iff]
    rw [hinter, (iIndepSet_iff_meas_biInter (fun i : {i : ι // a i ≠ 0} => hMeas i.val)).mp
      hIndep Finset.univ]
    let f : ι → ℝ := fun i => (differentialTransitionProb (S i) (a i) (b i) : ℝ)
    have hprod : ∏ i : {i : ι // a i ≠ 0}, μ (E i.val) =
        ∏ i : {i : ι // a i ≠ 0}, ENNReal.ofReal (f i.val) :=
      Finset.prod_congr rfl fun i _ => hProb i.val i.property
    rw [hprod]
    rw [← ENNReal.ofReal_prod_of_nonneg (s := (Finset.univ : Finset {i : ι // a i ≠ 0}))
      (f := fun i => f i.val)
      (fun i _ => Rat.cast_nonneg.mpr
        (differentialTransitionProb_nonneg (S i.val) (a i.val) (b i.val)))]
    congr 1
    rw [differentialCharacteristicEstimate, Rat.cast_prod]
    exact (Finset.prod_subtype (Finset.univ.filter fun i => a i ≠ 0)
      (p := fun i => a i ≠ 0) (fun i => by simp) f).symm

end Cslib.Crypto.SymmetricKey
