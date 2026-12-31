/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.CyclePairTorus
import MathlibExt.InformationTheory.InformationMeasures
import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Test for torus grids from independent pairs

* Two independent fair bits have an extension by their exclusive or.
* So for four independent fair bits every component of the graph of the quadruple is a torus grid.
-/

open InformationTheory
open scoped ENNReal

private noncomputable abbrev bits : PMF (Bool × Bool) := PMF.uniformFintype (Bool × Bool)

private theorem marginals :
    bits.map Prod.fst = PMF.uniformFintype Bool ∧ bits.map Prod.snd = PMF.uniformFintype Bool := by
  have h : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  have h' : 2 * (4 : ℝ≥0∞)⁻¹ = 2⁻¹ := by rw [two_mul, h]
  constructor <;>
  · ext b
    cases b <;> simp [bits, PMF.map_apply, Fintype.sum_prod_type, h, h']

private theorem hasCycleExtension_bits : HasCycleExtension bits := by
  let f : Bool × Bool → (Bool × Bool) × Bool := fun e => (e, xor e.1 e.2)
  have hinj {T : Type} [Fintype T] (g : Bool × Bool → T) (hg : Function.Injective g) :
      shannonEntropy (bits.map g) = shannonEntropy bits := shannonEntropy_map_of_injective _ _ hg
  have hbits : shannonEntropy bits = 2 := by
    rw [(shannonEntropy_eq_logb_card_iff bits).mpr rfl, Fintype.card_prod, Fintype.card_bool]
    rw [show ((2 * 2 : ℕ) : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  have hbit : shannonEntropy (PMF.uniformFintype Bool) = 1 := by
    rw [(shannonEntropy_eq_logb_card_iff _).mpr rfl, Fintype.card_bool]
    exact Real.logb_self_eq_one one_lt_two
  have hu : (bits.map f).map Prod.snd = PMF.uniformFintype Bool := by
    have e : (bits.map fun e => (e.1, xor e.1 e.2)) = bits := by
      ext ⟨a, b⟩
      cases a <;> cases b <;> simp [bits, PMF.map_apply, Fintype.sum_prod_type]
    have h := congrArg (fun r : PMF (Bool × Bool) => r.map Prod.snd) e
    simp only [PMF.map_comp] at h
    rw [PMF.map_comp]
    exact h.trans marginals.2
  have hf : Function.Injective f := fun x y h => congrArg Prod.fst h
  refine ⟨bits.map f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [PMF.map_comp]
    exact PMF.map_id _
  · intro u
    rw [hu]
    simp
  all_goals simp only [PMF.map_comp, hu, marginals.1, marginals.2]
  · rw [hinj _ (by decide), hbits, hbit]
    norm_num
  · rw [hinj _ (by decide), hbits, hbit]
    norm_num
  · rw [hinj _ hf, hinj _ (by decide)]
  · rw [hinj _ (by decide), hinj _ (by decide)]
  · rw [hinj _ (by decide)]

example (P : PMF ((Bool × Bool) × (Bool × Bool))) (h1 : P.map Prod.fst = bits)
    (h2 : P.map Prod.snd = bits)
    (hind : ∀ x y, P (x, y) = (P.map Prod.fst) x * (P.map Prod.snd) y)
    (c : (quadrupleGraph P).ConnectedComponent) :
    ∃ a b, 2 ≤ a ∧ 2 ≤ b ∧ Nonempty (c.toSimpleGraph ≃g torusGrid (2 * a) (2 * b)) :=
  quadrupleGraph_component_iso_torusGrid P hind (h1 ▸ hasCycleExtension_bits)
    (h2 ▸ hasCycleExtension_bits) c
