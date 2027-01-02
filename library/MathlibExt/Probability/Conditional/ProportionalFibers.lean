/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Conditioning a finite mixture with proportional weights

`MathlibExt.conditional_finite_factorization` gives the conditional marginal and independence
on all rectangles from proportionality on the positive-mass fibers of the mixing variable.
`MathlibExt.exists_proportional_fibers_changed_marginal` shows that conditioning can still
change the distribution of that variable.
-/

open Set MeasureTheory

namespace MathlibExt

/-- Let `X` and `Y` be finite-valued random variables and `H` an event. Measurability of the
fibers expresses measurability for the full power sets. Suppose that, given each positive-mass
value of `Y`, the probabilities of `X = i` together with `H` are a common positive multiple of
nonnegative weights `w i` of positive total `W`. No condition is imposed on null fibers.

Then `H` has positive probability. Under conditioning on `H`, every joint mass factors as
`w i / W` times the conditional mass of `Y = j`, including for null fibers. The conditional
masses of `X` are `w i / W`, and the two variables are independent on all subsets of their
value sets. The marginal of `Y` in these identities is conditional, not necessarily original. -/
public theorem conditional_finite_factorization {Ω I J : Type*} [MeasurableSpace Ω]
    [Fintype I] [Finite J] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → I) (Y : Ω → J) (H : Set Ω) (w : I → ℝ)
    (hX : ∀ i, MeasurableSet {x | X x = i}) (hY : ∀ j, MeasurableSet {x | Y x = j})
    (hH : MeasurableSet H) (hw : ∀ i, 0 ≤ w i) :
    let W := ∑ i, w i
    0 < W → (∀ j, 0 < μ.real {x | Y x = j} → ∃ c : ℝ, 0 < c ∧ ∀ i,
      μ.real ({x | X x = i} ∩ H ∩ {x | Y x = j}) / μ.real {x | Y x = j} = c * w i) →
    let p := fun A ↦ μ.real (A ∩ H) / μ.real H
    0 < μ.real H ∧ (∀ i j, p {x | X x = i ∧ Y x = j} = w i / W * p {x | Y x = j}) ∧
      (∀ i, p {x | X x = i} = w i / W) ∧ ∀ A : Set I, ∀ B : Set J,
        p {x | X x ∈ A ∧ Y x ∈ B} = p (X ⁻¹' A) * p (Y ⁻¹' B) := by
  classical
  let _ := Fintype.ofFinite J
  intro W hW hprop p
  have hpos : 0 < μ.real H := by
    have htotal : 0 < ∑ j, μ.real (Y ⁻¹' {j}) := by
      rw [sum_measureReal_preimage_singleton _ (fun j _ ↦ hY j), Finset.coe_univ,
        preimage_univ, probReal_univ]
      exact zero_lt_one
    obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ measureReal_nonneg)).mp htotal
    obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ ↦ hw i)).mp hW
    obtain ⟨c, hc, hcj⟩ := hprop j hj
    have hcell := (div_eq_iff hj.ne').mp (hcj i)
    refine lt_of_lt_of_le ?_ (measureReal_mono (s₁ := {x | X x = i} ∩ H ∩ {x | Y x = j})
      (fun _ hx ↦ hx.1.2))
    rw [hcell]
    exact mul_pos (mul_pos hc hi) hj
  -- First sum the proportional masses in one column, without dividing on a null fiber.
  have hcol (A : Set I) (j : J) : (μ.restrict (X ⁻¹' A ∩ H)).real (Y ⁻¹' {j}) =
      (∑ i ∈ A.toFinset, w i) / W * (μ.restrict H).real (Y ⁻¹' {j}) := by
    have hm : MeasurableSet (Y ⁻¹' {j}) := hY j
    rw [measureReal_restrict_apply hm, measureReal_restrict_apply hm]
    rcases (measureReal_nonneg (μ := μ) (s := Y ⁻¹' {j})).eq_or_lt with hj | hj
    · rw [measureReal_mono_null inter_subset_left hj.symm,
        measureReal_mono_null inter_subset_left hj.symm, mul_zero]
    obtain ⟨c, _, hc⟩ := hprop j hj
    have hsum (D : Finset I) : μ.real (X ⁻¹' ↑D ∩ (H ∩ Y ⁻¹' {j})) =
        (∑ i ∈ D, w i) * (c * μ.real (Y ⁻¹' {j})) := by
      rw [← measureReal_restrict_apply' (hH.inter hm),
        ← sum_measureReal_preimage_singleton D (f := X) (fun i _ ↦ hX i), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [measureReal_restrict_apply' (hH.inter hm), ← inter_assoc, ← mul_assoc, mul_comm (w i)]
      exact (div_eq_iff hj.ne').mp (hc i)
    have ht : μ.real (H ∩ Y ⁻¹' {j}) = W * (c * μ.real (Y ⁻¹' {j})) := by
      simpa only [Finset.coe_univ, preimage_univ, univ_inter] using hsum Finset.univ
    rw [inter_comm, inter_assoc, inter_comm (Y ⁻¹' {j}) H, ht, ← mul_assoc,
      div_mul_cancel₀ _ hW.ne']
    simpa only [Set.coe_toFinset] using hsum A.toFinset
  -- Summing columns over B gives the factorization with the conditional Y marginal.
  have hrect (A : Set I) (B : Set J) : p (X ⁻¹' A ∩ Y ⁻¹' B) =
      (∑ i ∈ A.toFinset, w i) / W * p (Y ⁻¹' B) := by
    let _ : MeasurableSpace J := ⊤
    have hm : MeasurableSet (Y ⁻¹' B) := (measurable_to_countable' (f := Y) hY) .of_discrete
    have he := Finset.sum_congr (s₁ := B.toFinset) rfl (fun j _ ↦ hcol A j)
    rw [← Finset.mul_sum, sum_measureReal_preimage_singleton _ (fun j _ ↦ hY j),
      sum_measureReal_preimage_singleton _ (fun j _ ↦ hY j), Set.coe_toFinset,
      measureReal_restrict_apply hm, measureReal_restrict_apply hm,
      inter_left_comm, ← inter_assoc] at he
    dsimp only [p]
    rw [he, mul_div_assoc]
  have hmass (A : Set I) : p (X ⁻¹' A) = (∑ i ∈ A.toFinset, w i) / W := by
    simpa only [preimage_univ, inter_univ, p, univ_inter, div_self hpos.ne', mul_one]
      using hrect A univ
  refine ⟨hpos, ?_, ?_, ?_⟩
  · intro i j
    simpa only [Set.toFinset_singleton, Finset.sum_singleton] using! hrect {i} {j}
  · intro i
    simpa only [Set.toFinset_singleton, Finset.sum_singleton] using! hmass {i}
  · intro A B
    rw [hmass A]
    exact hrect A B

open ProbabilityTheory in
/-- On a three-point probability space there are finite-valued variables `X`, `Y` and an event
`H` of positive probability such that, given any positive-mass value of `Y`, the probabilities
of `X = i` together with `H` are proportional by a positive factor to fixed nonnegative weights
of positive total. Nevertheless conditioning on `H` changes the mass of `Y = 0`. All sets in
the three-point space are measurable. -/
public theorem exists_proportional_fibers_changed_marginal :
    ∃ (μ : Measure (Fin 3)) (X : Fin 3 → Bool) (Y : Fin 3 → Fin 3) (H : Set (Fin 3))
      (w : Bool → ℝ), IsProbabilityMeasure μ ∧ (∀ i, 0 ≤ w i) ∧ 0 < ∑ i, w i ∧
      (∀ j, 0 < μ.real {x | Y x = j} → ∃ c : ℝ, 0 < c ∧ ∀ i,
        μ.real ({x | X x = i} ∩ H ∩ {x | Y x = j}) / μ.real {x | Y x = j} = c * w i) ∧
      0 < μ.real H ∧ μ.real ({x | Y x = 0} ∩ H) / μ.real H ≠ μ.real {x | Y x = 0} := by
  let μ := uniformOn (univ : Set (Fin 3))
  let X : Fin 3 → Bool := fun _ ↦ false
  let Y : Fin 3 → Fin 3 := fun k ↦ if k = 2 then 1 else 0
  let H : Set (Fin 3) := {0, 2}
  let w : Bool → ℝ := fun b ↦ if b then 0 else 1
  have hy0 : {x | Y x = 0} = {0, 1} := by ext x; fin_cases x <;> simp [Y]
  have hy1 : {x | Y x = 1} = {2} := by ext x; fin_cases x <;> simp [Y]
  have hy2 : {x | Y x = 2} = ∅ := by ext x; fin_cases x <;> simp [Y]
  have h0 : H ∩ {x | Y x = 0} = {0} := by ext x; fin_cases x <;> simp [Y, H]
  have h1 : H ∩ {x | Y x = 1} = {2} := by ext x; fin_cases x <;> simp [Y, H]
  have hpair (k : Fin 3) (hk : 0 ≠ k) : μ.real {0, k} = 2 / 3 := by
    rw [measureReal_def, uniformOn_univ, Measure.count_apply .of_discrete, encard_pair hk]
    norm_num [ENNReal.toReal_div]
  have hm : μ.real {x | Y x = 0} = 2 / 3 := by rw [hy0, hpair 1 (by decide)]
  have hm' : μ.real H = 2 / 3 := hpair 2 (by decide)
  have hs (i : Fin 3) : μ.real {i} = 1 / 3 := by
    norm_num [μ, measureReal_def, uniformOn_univ, ENNReal.toReal_div]
  refine ⟨μ, X, Y, H, w, inferInstance, ?_, ?_, ?_, by rw [hm']; norm_num, ?_⟩
  · rintro (_ | _) <;> simp [w]
  · simp [w]
  · intro j hj
    fin_cases j
    · refine ⟨1 / 2, by norm_num, ?_⟩
      rintro (_ | _) <;> norm_num [X, w, h0, hm, hs]
    · refine ⟨1, by norm_num, ?_⟩
      have hm1 : μ.real {x | Y x = 1} = 1 / 3 := by rw [hy1, hs]
      rintro (_ | _) <;> norm_num [X, w, h1, hm1, hs]
    · simp [hy2] at hj
  · rw [inter_comm, h0, hs, hm', hm]
    norm_num

end MathlibExt
