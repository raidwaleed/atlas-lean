/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Crypto.RandomnessExtraction
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import MathlibExt.Probability.TotalVariationDistance
import MathlibExt.Probability.MarkovChain.PermutationTupleKernel
import Mathlib.Algebra.Order.Chebyshev

/-!
# Collision probability controls distance to uniform

Throughout: `p` is a probability mass function on a nonempty finite set `α` whose points are
measurable. `CP(p)` is its collision probability, the sum of the squares of its masses, and `δ` is
the total variation distance between `p` and the uniform law on `α`.

`collisionProbability_distance_to_uniform` states `4 δ² ≤ |α| CP(p) - 1` and
`δ ≤ √(|α| CP(p) - 1) / 2`, that `CP` is multiplicative over a product of two independent laws, and
that some point has mass at least `CP(p)`.

The first bound is the Cauchy–Schwarz inequality for the sum of `|p(a) - 1 / |α||`, which is `2 δ`.
-/

@[expose] public section

open MathlibExt.Probability MathlibExt.Probability.TotalVariationDistance

namespace Cslib.Crypto.RandomnessExtraction

/-- The masses of a law on a finite set sum to `1`. -/
private theorem sum_toReal {α : Type*} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  have h : ∑ a, p a = 1 := (tsum_fintype _).symm.trans p.tsum_coe
  rw [← ENNReal.toReal_sum fun a _ => p.apply_ne_top a, h, ENNReal.toReal_one]

/-- **Collision probability controls distance to uniform.** Let `p` be a probability mass function
on a nonempty finite set `α` whose points are measurable, let `CP(p)` be its collision probability,
and let `δ` be the total variation distance between `p` and the uniform law on `α`. Then

1. `4 δ² ≤ |α| CP(p) - 1`;
2. `δ ≤ √(|α| CP(p) - 1) / 2`;
3. `CP(p ⊗ q) = CP(p) CP(q)` for every probability mass function `q` on a finite set `β`, where
   `p ⊗ q` is the law of a pair of independent draws from `p` and `q`;
4. some `a` has `p(a) ≥ CP(p)`.

Sources: T. Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for
Any Hardness*, TCC 2006, Section 3.3 (not read; unverified); S. Vadhan, *Pseudorandomness*,
Foundations and Trends in Theoretical Computer Science 7 (2012), Sections 6.1.2 and 6.2.1 (not read;
unverified). The proof is derived here. -/
theorem collisionProbability_distance_to_uniform {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF α) :
    let δ := totalVariationDist p.toMeasure (PMF.uniformFintype α).toMeasure
    4 * δ ^ 2 ≤ Fintype.card α * collisionProbability p - 1 ∧
      δ ≤ 1 / 2 * √(Fintype.card α * collisionProbability p - 1) ∧
      (∀ {β : Type*} [Fintype β] (q : PMF β),
        collisionProbability (p.bind fun a => q.map (Prod.mk a)) =
          collisionProbability p * collisionProbability q) ∧
      ∃ a, collisionProbability p ≤ (p a).toReal := by
  intro δ
  have hN : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hδ : 2 * δ = ∑ a, |(p a).toReal - (Fintype.card α : ℝ)⁻¹| := by
    simp only [δ, PermutationTupleKernel.totalVariationDist_toMeasure_eq_tvDist,
      MarkovMixing.tvDist_eq_sum_abs_sub_div_two]
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    simp
  have h₁ : 4 * δ ^ 2 ≤ Fintype.card α * collisionProbability p - 1 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun a => |(p a).toReal - (Fintype.card α : ℝ)⁻¹|)
    rw [← hδ, Finset.card_univ] at hcs
    have hsum : ∑ a, |(p a).toReal - (Fintype.card α : ℝ)⁻¹| ^ 2 =
        collisionProbability p - (Fintype.card α : ℝ)⁻¹ := by
      rw [collisionProbability_eq_sum_sq]
      simp only [sq_abs, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, sum_toReal, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      field_simp
      ring
    rw [hsum, mul_sub, mul_inv_cancel₀ hN.ne'] at hcs
    linarith
  refine ⟨h₁, ?_, ?_, ?_⟩
  · have : 2 * δ ≤ √(Fintype.card α * collisionProbability p - 1) :=
      Real.le_sqrt_of_sq_le (by linarith)
    linarith
  · intro β _ q
    have hq (a : α) (b : β) : ((p.bind fun a => q.map (Prod.mk a)) (a, b)) = p a * q b := by
      rw [PMF.bind_apply, tsum_eq_single a, PMF.map_apply, tsum_eq_single b, ite_eq_left rfl]
      · exact fun b' hb => ite_eq_right fun h => hb (congrArg Prod.snd h).symm
      · intro a' ha
        have : q.map (Prod.mk a') (a, b) = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun h => by
          obtain ⟨b', -, hb'⟩ := (PMF.mem_support_map_iff _ _ _).mp h
          exact ha (congrArg Prod.fst hb')
        rw [this, mul_zero]
    simp only [collisionProbability_eq_sum_sq, Fintype.sum_prod_type, hq, ENNReal.toReal_mul,
      mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  · by_contra! h
    have hlt : ∑ a, (p a).toReal ^ 2 < collisionProbability p := by
      obtain ⟨a, ha⟩ := p.support_nonempty
      have ha0 : 0 < (p a).toReal := ENNReal.toReal_pos ((p.mem_support_iff a).mp ha)
        (p.apply_ne_top a)
      calc ∑ a, (p a).toReal ^ 2 < ∑ a, (p a).toReal * collisionProbability p := by
            refine Finset.sum_lt_sum (fun b _ => ?_) ⟨a, Finset.mem_univ a, ?_⟩
            · rw [sq]
              exact mul_le_mul_of_nonneg_left (h b).le ENNReal.toReal_nonneg
            · rw [sq]
              exact mul_lt_mul_of_pos_left (h a) ha0
        _ = collisionProbability p := by rw [← Finset.sum_mul, sum_toReal, one_mul]
    exact hlt.ne (collisionProbability_eq_sum_sq p).symm

end Cslib.Crypto.RandomnessExtraction
