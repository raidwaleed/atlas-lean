/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.GameTheory.StrategicGame
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Compatible and incompatible components

Throughout: two firms, `0` and `1`, each produce the two components `0` and `1` of a system at no
cost. The consumers are the points `z` of the unit square with Lebesgue measure. Each consumer buys
one unit of each component, and a component of firm `i` costs the consumer `z` its price and `t`
times the distance of `z k` from `i`, where `t > 0` and `k` is the component. Prices are any real
numbers.

## Main definitions

* `compatibleGame`: each firm chooses a price for each of its components, and a consumer combines
  components of both firms at will.
* `incompatibleGame`: each firm chooses a price for its system, and a consumer buys a system of one
  firm.

## Main results

* `isNash_compatible_and_incompatible`: with compatible components the only pure-strategy Nash
  equilibrium has all prices `t`, and each firm earns `t`; with incompatible components the only
  one with equal prices has the system price `t`, and each firm earns `t / 2`.

## References

* C. Matutes and P. Regibeau, "Mix and Match: Product Compatibility without Network Externalities",
  RAND Journal of Economics 19 (1988) (not read; unverified).
-/

@[expose] public section

namespace Domains.Economics.MixAndMatch

open MeasureTheory Set MathlibExt.GameTheory

-- What the consumer `z` pays and loses with component `k` of firm `i` at the price `p`: the price
-- and `t` times the distance of `z k` from `i`.
noncomputable def componentCost (t p : ℝ) (z : Fin 2 → ℝ) (k i : Fin 2) : ℝ :=
  p + t * |z k - (i : ℕ)|

-- The consumers who buy component `k` of firm `i` when components are compatible and firm `j` sells
-- component `l` at the price `P j l`: some system `s`, which takes component `l` from the firm
-- `s l`, contains it and costs no more than any other system. Indifferent consumers count for each
-- firm. The definition is meant for `t > 0`.
def compatibleBuyers (t : ℝ) (P : Fin 2 → Fin 2 → ℝ) (i k : Fin 2) : Set (Fin 2 → ℝ) :=
  {z ∈ Icc 0 1 | ∃ s : Fin 2 → Fin 2, s k = i ∧ ∀ s' : Fin 2 → Fin 2,
    ∑ l, componentCost t (P (s l) l) z l (s l) ≤ ∑ l, componentCost t (P (s' l) l) z l (s' l)}

-- The consumers who buy the system of firm `i` when components are incompatible and firm `j` sells
-- its system at the price `Q j`: no system of one firm costs less. Indifferent consumers count for
-- each firm. The definition is meant for `t > 0`.
def incompatibleBuyers (t : ℝ) (Q : Fin 2 → ℝ) (i : Fin 2) : Set (Fin 2 → ℝ) :=
  {z ∈ Icc 0 1 | ∀ j, Q i + ∑ l, componentCost t 0 z l i ≤ Q j + ∑ l, componentCost t 0 z l j}

-- The game with compatible components: a strategy is a price for each component, and the payoff is
-- the revenue from both components.
noncomputable def compatibleGame (t : ℝ) : StrategicGame (Fin 2) fun _ => Fin 2 → ℝ where
  payoff i P := ∑ k, P i k * volume.real (compatibleBuyers t P i k)
  strategy_nonempty _ := inferInstance

-- The game with incompatible components: a strategy is a price for the system, and the payoff is
-- the revenue.
noncomputable def incompatibleGame (t : ℝ) : StrategicGame (Fin 2) fun _ => ℝ where
  payoff i Q := Q i * volume.real (incompatibleBuyers t Q i)
  strategy_nonempty _ := inferInstance

/-! ### Demand -/

-- The point of the interval `[0, 1]` that is nearest to `s`.
private noncomputable def cut (s : ℝ) : ℝ := max (min 1 s) 0

private theorem cut_of_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : cut s = s := by
  rw [cut, min_eq_right h1, max_eq_left h0]

private theorem cut_of_nonpos {s : ℝ} (h : s ≤ 0) : cut s = 0 :=
  max_eq_right ((min_le_right _ _).trans h)

private theorem cut_of_one_le {s : ℝ} (h : 1 ≤ s) : cut s = 1 := by
  rw [cut, min_eq_left h, max_eq_left zero_le_one]

private theorem cut_nonneg (s : ℝ) : 0 ≤ cut s := le_max_right _ _

private theorem cut_add (s : ℝ) : cut s + cut (1 - s) = 1 := by
  rcases le_total s 0 with h | h
  · rw [cut_of_nonpos h, cut_of_one_le (by linarith), zero_add]
  · rcases le_total s 1 with h1 | h1
    · rw [cut_of_mem h h1, cut_of_mem (by linarith) (by linarith), add_sub_cancel]
    · rw [cut_of_one_le h1, cut_of_nonpos (by linarith), add_zero]

-- The points of the unit square whose coordinate `k` is at most `s` have the measure `cut s`.
private theorem volume_coordinate_le (k : Fin 2) (s : ℝ) :
    volume.real {z : Fin 2 → ℝ | z ∈ Icc 0 1 ∧ z k ≤ s} = cut s := by
  have h : {z : Fin 2 → ℝ | z ∈ Icc 0 1 ∧ z k ≤ s} =
      univ.pi fun l => if l = k then Icc 0 (min 1 s) else Icc (0 : ℝ) 1 := by
    ext z
    constructor
    · rintro ⟨hz, hs⟩ l -
      dsimp only
      split_ifs with hl
      · subst hl
        exact ⟨hz.1 l, le_min (hz.2 l) hs⟩
      · exact ⟨hz.1 l, hz.2 l⟩
    · intro hz
      have h1 (l : Fin 2) : z l ∈ Icc (0 : ℝ) 1 := by
        have h2 := hz l (mem_univ l)
        dsimp only at h2
        split_ifs at h2
        · exact ⟨h2.1, h2.2.trans (min_le_left _ _)⟩
        · exact h2
      have h2 := hz k (mem_univ k)
      dsimp only at h2
      rw [ite_eq_left rfl] at h2
      exact ⟨⟨fun l => (h1 l).1, fun l => (h1 l).2⟩, h2.2.trans (min_le_right _ _)⟩
  have h1 : (volume (Icc (0 : ℝ) (min 1 s))).toReal = cut s := by
    rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal', cut]
  have h2 : (volume (Icc (0 : ℝ) 1)).toReal = 1 := by simp
  rw [h, Measure.real, volume_pi_pi, ENNReal.toReal_prod, Fin.prod_univ_two]
  rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_right one_ne_zero, h1, h2, mul_one]
  · rw [ite_eq_left rfl, ite_eq_right zero_ne_one, h1, h2, one_mul]

-- The reflection of the plane at the point `(1/2, 1/2)` preserves the measure.
private theorem volume_reflect (A : Set (Fin 2 → ℝ)) :
    volume.real ((fun z : Fin 2 → ℝ => 1 - z) ⁻¹' A) = volume.real A := by
  have h : MeasurePreserving (MeasurableEquiv.subLeft (1 : Fin 2 → ℝ)) volume volume :=
    Measure.measurePreserving_sub_left volume 1
  exact congrArg ENNReal.toReal (h.measure_preimage_equiv A)

private theorem reflect_mem {z : Fin 2 → ℝ} : 1 - z ∈ Icc (0 : Fin 2 → ℝ) 1 ↔ z ∈ Icc 0 1 := by
  simp [mem_Icc, and_comm]

-- The points of the unit square whose coordinates have a sum of at most `s` have the measure
-- `∫ cut (s - x)` over `x` in `[0, 1]`.
private theorem volume_sum_le_eq_integral (s : ℝ) :
    volume.real {z : Fin 2 → ℝ | z ∈ Icc 0 1 ∧ ∑ l, z l ≤ s} =
      ∫ x in (0 : ℝ)..1, cut (s - x) := by
  let B : Set (ℝ × ℝ) := {p | p.1 ∈ Icc 0 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ min 1 (s - p.1)}
  have hB : MeasurableSet B :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (by fun_prop)))
  have h1 : {z : Fin 2 → ℝ | z ∈ Icc 0 1 ∧ ∑ l, z l ≤ s} =
      MeasurableEquiv.finTwoArrow ⁻¹' B := by
    ext z
    change _ ↔ z 0 ∈ Icc 0 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ min 1 (s - z 0)
    simp only [mem_ofPred_eq, Fin.sum_univ_two, mem_Icc, Pi.le_def, Fin.forall_fin_two, le_min_iff,
      Pi.zero_apply, Pi.one_apply]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
      exact ⟨⟨h1, h3⟩, h2, h4, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      exact ⟨⟨⟨h1, h3⟩, h2, h4⟩, by linarith⟩
  have h2 (x : ℝ) : volume (Prod.mk x ⁻¹' B) =
      (Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (cut (s - x))) x := by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have h3 : Prod.mk x ⁻¹' B = Icc 0 (min 1 (s - x)) := by
        ext y
        exact and_iff_right hx
      rw [h3, indicator_of_mem hx, Real.volume_Icc, sub_zero, cut]
      rcases le_total 0 (min 1 (s - x)) with h4 | h4
      · rw [max_eq_left h4]
      · rw [max_eq_right h4, ENNReal.ofReal_of_nonpos h4, ENNReal.ofReal_zero]
    · have h3 : Prod.mk x ⁻¹' B = ∅ := eq_empty_of_forall_notMem fun y hy => hx hy.1
      rw [h3, indicator_of_notMem hx, measure_empty]
  have hcont : Continuous fun x => cut (s - x) :=
    (continuous_const.min (continuous_const.sub continuous_id)).max continuous_const
  rw [Measure.real, h1, (volume_preserving_finTwoArrow ℝ).measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_apply hB, lintegral_congr h2,
    lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc)
      (Filter.Eventually.of_forall fun x => cut_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun x => cut_nonneg _),
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

-- The points of the unit square whose coordinates have a sum of at most `s` have the measure
-- `s ^ 2 / 2` for `0 ≤ s ≤ 1` and `1 - (2 - s) ^ 2 / 2` for `1 ≤ s ≤ 2`.
private theorem volume_sum_le {s : ℝ} :
    (0 ≤ s → s ≤ 1 → volume.real {z : Fin 2 → ℝ | z ∈ Icc 0 1 ∧ ∑ l, z l ≤ s} = s ^ 2 / 2) ∧
    (1 ≤ s → s ≤ 2 →
      volume.real {z : Fin 2 → ℝ | z ∈ Icc 0 1 ∧ ∑ l, z l ≤ s} = 1 - (2 - s) ^ 2 / 2) := by
  have hcont : Continuous fun x => cut (s - x) :=
    (continuous_const.min (continuous_const.sub continuous_id)).max continuous_const
  have hint (a b : ℝ) : ∫ x in a..b, (s - x) = (b - a) * s - (b ^ 2 - a ^ 2) / 2 := by
    rw [intervalIntegral.integral_sub (by simp) (by simp), intervalIntegral.integral_const,
      integral_id, smul_eq_mul]
  rw [volume_sum_le_eq_integral]
  refine ⟨fun h0 h1 => ?_, fun h1 h2 => ?_⟩
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 s)
      (hcont.intervalIntegrable s 1),
      intervalIntegral.integral_congr (g := fun x => s - x) (a := 0) (b := s) fun x hx => ?_,
      intervalIntegral.integral_congr (g := fun _ => 0) (a := s) (b := 1) fun x hx => ?_, hint]
    · simp
      ring
    · rw [uIcc_of_le h1] at hx
      exact cut_of_nonpos (by linarith [hx.1])
    · rw [uIcc_of_le h0] at hx
      exact cut_of_mem (by linarith [hx.2]) (by linarith [hx.1])
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (s - 1))
      (hcont.intervalIntegrable (s - 1) 1),
      intervalIntegral.integral_congr (g := fun _ => 1) (a := 0) (b := s - 1) fun x hx => ?_,
      intervalIntegral.integral_congr (g := fun x => s - x) (a := s - 1) (b := 1) fun x hx => ?_,
      hint]
    · simp
      ring
    · rw [uIcc_of_le (by linarith)] at hx
      exact cut_of_mem (by linarith [hx.2]) (by linarith [hx.1])
    · rw [uIcc_of_le (by linarith)] at hx
      exact cut_of_one_le (by linarith [hx.2])

private theorem componentCost_zero (t p : ℝ) {z : Fin 2 → ℝ} (hz : z ∈ Icc 0 1) (k : Fin 2) :
    componentCost t p z k 0 = p + t * z k := by
  have h : (0 : ℝ) ≤ z k := hz.1 k
  simp [componentCost, abs_of_nonneg h]

private theorem componentCost_one (t p : ℝ) {z : Fin 2 → ℝ} (hz : z ∈ Icc 0 1) (k : Fin 2) :
    componentCost t p z k 1 = p + t * (1 - z k) := by
  have h : z k ≤ 1 := hz.2 k
  simp [componentCost, abs_of_nonpos (sub_nonpos.2 h)]

-- With compatible components a consumer in the unit square buys component `k` of firm `i` exactly
-- if its price and loss together are at most those of component `k` of each firm.
private theorem mem_compatibleBuyers {t : ℝ} {P : Fin 2 → Fin 2 → ℝ} {i k : Fin 2}
    {z : Fin 2 → ℝ} : z ∈ compatibleBuyers t P i k ↔
      z ∈ Icc 0 1 ∧ ∀ j, componentCost t (P i k) z k i ≤ componentCost t (P j k) z k j := by
  let F : Fin 2 → Fin 2 → ℝ := fun l j => componentCost t (P j l) z l j
  change (z ∈ Icc 0 1 ∧ ∃ s : Fin 2 → Fin 2, s k = i ∧ ∀ s' : Fin 2 → Fin 2,
    ∑ l, F l (s l) ≤ ∑ l, F l (s' l)) ↔ z ∈ Icc 0 1 ∧ ∀ j, F k i ≤ F k j
  refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨s, rfl, hs⟩ j
    have h1 := hs (Function.update s k j)
    have h2 : ∑ l ∈ Finset.univ.erase k, F l (Function.update s k j l) =
        ∑ l ∈ Finset.univ.erase k, F l (s l) := Finset.sum_congr rfl fun l hl => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ (fun l => F l (Function.update s k j l)) (Finset.mem_univ k),
      Function.update_self, h2] at h1
    exact le_of_add_le_add_right h1
  · choose m hm using fun l => Finite.exists_min (F l)
    refine ⟨Function.update m k i, Function.update_self .., fun s' =>
      Finset.sum_le_sum fun l _ => ?_⟩
    by_cases hl : l = k
    · subst hl
      rw [Function.update_self]
      exact h _
    · rw [Function.update_of_ne hl]
      exact hm l _

-- For `t > 0` the consumers who buy component `k` of firm `i` when components are compatible have
-- the measure `cut ((t + P (1 - i) k - P i k) / (2 t))`.
private theorem volume_compatibleBuyers {t : ℝ} (ht : 0 < t) (P : Fin 2 → Fin 2 → ℝ)
    (i k : Fin 2) : volume.real (compatibleBuyers t P i k) =
      cut ((t + P (1 - i) k - P i k) / (2 * t)) := by
  have ht2 : 0 < 2 * t := by linarith
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
  · rw [← volume_coordinate_le k]
    congr 1
    ext z
    rw [mem_compatibleBuyers]
    refine and_congr_right fun hz => ?_
    rw [Fin.forall_fin_two, componentCost_zero _ _ hz, componentCost_one _ _ hz, le_div_iff₀ ht2,
      sub_zero]
    constructor
    · rintro ⟨-, h⟩
      linarith
    · intro h
      exact ⟨le_rfl, by linarith⟩
  · rw [← volume_coordinate_le k, ← volume_reflect {z | _ ∧ _}]
    congr 1
    ext z
    rw [mem_compatibleBuyers]
    change _ ↔ 1 - z ∈ Icc 0 1 ∧ 1 - z k ≤ _
    rw [reflect_mem]
    refine and_congr_right fun hz => ?_
    rw [Fin.forall_fin_two, componentCost_zero _ _ hz, componentCost_one _ _ hz, le_div_iff₀ ht2,
      sub_self]
    constructor
    · rintro ⟨h, -⟩
      linarith
    · intro h
      exact ⟨by linarith, le_rfl⟩

-- For `t > 0` the consumers who buy the system of firm `i` when components are incompatible have
-- the measure of the points of the unit square whose coordinates have a sum of at most
-- `1 + (Q (1 - i) - Q i) / (2 t)`.
private theorem volume_incompatibleBuyers {t : ℝ} (ht : 0 < t) (Q : Fin 2 → ℝ) (i : Fin 2) :
    volume.real (incompatibleBuyers t Q i) = volume.real {z : Fin 2 → ℝ | z ∈ Icc 0 1 ∧
      ∑ l, z l ≤ 1 + (Q (1 - i) - Q i) / (2 * t)} := by
  have ht2 : 0 < 2 * t := by linarith
  have h1 (a b : ℝ) : a ≤ 1 + b / (2 * t) ↔ (a - 1) * (2 * t) ≤ b := by
    rw [← le_div_iff₀ ht2, sub_le_iff_le_add']
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
  · congr 1
    ext z
    refine and_congr_right fun hz => ?_
    simp only [Fin.forall_fin_two, componentCost_zero _ _ hz, componentCost_one _ _ hz, h1,
      Fin.sum_univ_two, sub_zero]
    constructor
    · rintro ⟨-, h⟩
      linarith
    · intro h
      exact ⟨le_rfl, by linarith⟩
  · rw [← volume_reflect {z | _ ∧ _}]
    congr 1
    ext z
    change _ ↔ 1 - z ∈ Icc 0 1 ∧ ∑ l, (1 - z l) ≤ _
    rw [reflect_mem]
    refine and_congr_right fun hz => ?_
    simp only [Fin.forall_fin_two, componentCost_zero _ _ hz, componentCost_one _ _ hz, h1,
      Fin.sum_univ_two, sub_self]
    constructor
    · rintro ⟨h, -⟩
      linarith
    · intro h
      exact ⟨by linarith, le_rfl⟩

/-! ### Equilibria -/

-- The revenue from one component at the own price `a` and the price `b` of the other firm, for
-- `t > 0`.
private noncomputable def revenue (t a b : ℝ) : ℝ := a * cut ((t + b - a) / (2 * t))

-- For `t > 0` the price `t` is a best reply to the price `t` in the market for one component.
private theorem revenue_le {t : ℝ} (ht : 0 < t) (a : ℝ) : revenue t a t ≤ revenue t t t := by
  have ht2 : 0 < 2 * t := by linarith
  have h1 : revenue t t t = t / 2 := by
    rw [revenue, add_sub_cancel_right, cut_of_mem (by positivity)
      ((div_le_one ht2).2 (by linarith))]
    field_simp
  rw [h1, revenue]
  rcases le_total a 0 with ha | ha
  · exact (mul_nonpos_of_nonpos_of_nonneg ha (cut_nonneg _)).trans (by linarith)
  · rcases le_total (2 * t) a with h2 | h2
    · rw [cut_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ht2.le), mul_zero]
      linarith
    · rw [cut_of_mem (div_nonneg (by linarith) ht2.le) ((div_le_one ht2).2 (by linarith)),
        mul_div_assoc', div_le_iff₀ ht2]
      nlinarith [sq_nonneg (a - t)]

-- For `t > 0`, two prices that are best replies to each other in the market for one component are
-- both `t`.
private theorem eq_of_best_replies {t : ℝ} (ht : 0 < t) {a b : ℝ}
    (ha : ∀ a', revenue t a' b ≤ revenue t a b) (hb : ∀ b', revenue t b' a ≤ revenue t b a) :
    a = t ∧ b = t := by
  have ht2 : 0 < 2 * t := by linarith
  -- The other price is above `-t`, since otherwise the other firm serves all consumers at a loss.
  have hlow {a b : ℝ} (ha : ∀ a', revenue t a' b ≤ revenue t a b)
      (hb : ∀ b', revenue t b' a ≤ revenue t b a) : 0 < b + t := by
    by_contra hcon
    push Not at hcon
    have h1 := hb 0
    have h2 := ha 0
    simp only [revenue, zero_mul] at h1 h2
    have h3 : cut ((t + a - b) / (2 * t)) = 0 :=
      le_antisymm (nonpos_of_mul_nonneg_right h1 (by linarith)) (cut_nonneg _)
    have h4 := cut_add ((t + a - b) / (2 * t))
    have h5 : 1 - (t + a - b) / (2 * t) = (t + b - a) / (2 * t) := by
      field_simp
      ring
    rw [h3, zero_add, h5] at h4
    rw [h4, mul_one] at h2
    rw [cut_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ht2.le)] at h4
    exact zero_ne_one h4
  -- So each firm has a positive price and a positive share.
  have hpos {a b : ℝ} (ha : ∀ a', revenue t a' b ≤ revenue t a b) (hbt : 0 < b + t) :
      0 < a ∧ 0 < t + b - a := by
    have h1 : 0 < revenue t ((b + t) / 2) b := by
      refine mul_pos (by linarith) ?_
      have h2 : 0 < (t + b - (b + t) / 2) / (2 * t) := div_pos (by linarith) ht2
      exact lt_max_of_lt_left (lt_min one_pos h2)
    have h3 := h1.trans_le (ha _)
    have h4 : 0 < cut ((t + b - a) / (2 * t)) := (cut_nonneg _).lt_of_ne fun h => by
      rw [revenue, ← h, mul_zero] at h3
      exact h3.false
    refine ⟨pos_of_mul_pos_left h3 h4.le, ?_⟩
    by_contra hcon
    push Not at hcon
    rw [cut_of_nonpos (div_nonpos_of_nonpos_of_nonneg hcon ht2.le)] at h4
    exact h4.false
  -- Between these bounds the best reply to `b` is `(b + t) / 2`.
  have hreply {a b : ℝ} (ha : ∀ a', revenue t a' b ≤ revenue t a b) (h0 : 0 < t + b - a)
      (h1 : 0 < t + a - b) (hbt : 0 < b + t) : a = (b + t) / 2 := by
    have h2 : revenue t a b = a * ((t + b - a) / (2 * t)) := by
      rw [revenue, cut_of_mem (div_pos h0 ht2).le ((div_le_one ht2).2 (by linarith))]
    rcases le_or_gt b (3 * t) with h3 | h3
    · have h4 := ha ((b + t) / 2)
      rw [h2, revenue, cut_of_mem (div_nonneg (by linarith) ht2.le)
        ((div_le_one ht2).2 (by linarith)), mul_div_assoc', mul_div_assoc',
        div_le_div_iff_of_pos_right ht2] at h4
      have h5 : (a - (b + t) / 2) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)
    · have h4 := ha (b - t)
      rw [h2, revenue, cut_of_one_le ((one_le_div ht2).2 (by linarith)), mul_one, mul_div_assoc',
        le_div_iff₀ ht2] at h4
      have h5 := mul_pos (show 0 < a - (b - t) by linarith) (show 0 < a - 2 * t by linarith)
      linarith
  have hbt := hlow ha hb
  have hat := hlow hb ha
  have h1 := (hpos ha hbt).2
  have h2 := (hpos hb hat).2
  have h3 := hreply ha h1 h2 hbt
  have h4 := hreply hb h2 h1 hat
  constructor <;> linarith

private theorem payoff_compatible {t : ℝ} (ht : 0 < t) (P : Fin 2 → Fin 2 → ℝ) (i : Fin 2) :
    (compatibleGame t).payoff i P = ∑ k, revenue t (P i k) (P (1 - i) k) := by
  simp only [compatibleGame, volume_compatibleBuyers ht, revenue]

private theorem one_sub_ne (i : Fin 2) : 1 - i ≠ i := by
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> decide

-- For `t > 0` the game with compatible components has the only Nash equilibrium `t` for all prices.
private theorem isNash_compatible {t : ℝ} (ht : 0 < t) (P : Fin 2 → Fin 2 → ℝ) :
    (compatibleGame t).IsNash P ↔ P = fun _ _ => t := by
  rw [StrategicGame.isNash_iff_update_le]
  constructor
  · intro h
    -- A firm that changes only the price of component `k` changes only the revenue from it.
    have h1 (i k : Fin 2) (a : ℝ) :
        revenue t a (P (1 - i) k) ≤ revenue t (P i k) (P (1 - i) k) := by
      have h2 := h i (Function.update (P i) k a)
      rw [payoff_compatible ht, payoff_compatible ht, Function.update_self,
        Function.update_of_ne (one_sub_ne i), ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase _ (fun l => revenue t (P i l) (P (1 - i) l)) (Finset.mem_univ k),
        Function.update_self] at h2
      have h3 : ∑ l ∈ Finset.univ.erase k, revenue t (Function.update (P i) k a l) (P (1 - i) l) =
          ∑ l ∈ Finset.univ.erase k, revenue t (P i l) (P (1 - i) l) :=
        Finset.sum_congr rfl fun l hl => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      rw [h3] at h2
      exact le_of_add_le_add_right h2
    ext i k
    have h4 := eq_of_best_replies ht (h1 0 k) (h1 1 k)
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · exact h4.1
    · exact h4.2
  · rintro rfl i a
    rw [payoff_compatible ht, payoff_compatible ht, Function.update_self,
      Function.update_of_ne (one_sub_ne i)]
    exact Finset.sum_le_sum fun k _ => revenue_le ht (a k)

private theorem payoff_incompatible {t : ℝ} (ht : 0 < t) (Q : Fin 2 → ℝ) (i : Fin 2) :
    (incompatibleGame t).payoff i Q = Q i * volume.real {z : Fin 2 → ℝ | z ∈ Icc 0 1 ∧
      ∑ l, z l ≤ 1 + (Q (1 - i) - Q i) / (2 * t)} := by
  rw [← volume_incompatibleBuyers ht]
  rfl

private theorem payoff_incompatible_self {t : ℝ} (ht : 0 < t) (q : ℝ) (i : Fin 2) :
    (incompatibleGame t).payoff i (fun _ => q) = q / 2 := by
  rw [payoff_incompatible ht, sub_self, zero_div, add_zero, (volume_sum_le).1 zero_le_one le_rfl]
  ring

-- For `t > 0` equal system prices are a Nash equilibrium of the game with incompatible components
-- exactly if they are `t`.
private theorem isNash_incompatible {t : ℝ} (ht : 0 < t) (q : ℝ) :
    (incompatibleGame t).IsNash (fun _ => q) ↔ q = t := by
  have ht2 : 0 < 2 * t := by linarith
  have hdev (i : Fin 2) (a : ℝ) : (incompatibleGame t).payoff i (Function.update (fun _ => q) i a) =
      a * volume.real {z : Fin 2 → ℝ | z ∈ Icc 0 1 ∧ ∑ l, z l ≤ 1 + (q - a) / (2 * t)} := by
    rw [payoff_incompatible ht, Function.update_self, Function.update_of_ne (one_sub_ne i)]
  rw [StrategicGame.isNash_iff_update_le]
  simp only [payoff_incompatible_self ht, hdev]
  constructor
  · intro h
    -- Compare with prices slightly below `q` and slightly above `q`.
    rcases lt_trichotomy q t with hq | hq | hq
    · exfalso
      have hd : 0 < 4 * t + |q| := by positivity
      let e := (t - q) / (4 * t + |q|)
      have he0 : 0 < e := div_pos (sub_pos.2 hq) hd
      have he1 : e ≤ 1 := (div_le_one hd).2 (by linarith [neg_abs_le q])
      have he2 : e * (4 * t + |q|) = t - q := div_mul_cancel₀ _ hd.ne'
      have h1 := h 0 (q + 2 * t * e)
      have h2 : 1 + (q - (q + 2 * t * e)) / (2 * t) = 1 - e := by
        field_simp
        ring
      rw [h2, volume_sum_le.1 (by linarith) (by linarith)] at h1
      have h3 : e * (t - q - e * (2 * t - q / 2) + t * e ^ 2) ≤ 0 := by linarith
      have h4 : 0 < t - q - e * (2 * t - q / 2) + t * e ^ 2 := by
        have h5 := mul_le_mul_of_nonneg_left (neg_abs_le q) he0.le
        have h6 : 0 < t * e ^ 2 := by positivity
        linarith
      exact (mul_pos he0 h4).not_ge h3
    · exact hq
    · exfalso
      have hq0 : 0 < q := ht.trans hq
      have hd : 0 < 4 * t + q := by linarith
      let e := (q - t) / (4 * t + q)
      have he0 : 0 < e := div_pos (sub_pos.2 hq) hd
      have he1 : e ≤ 1 := (div_le_one hd).2 (by linarith)
      have he2 : e * (4 * t + q) = q - t := div_mul_cancel₀ _ hd.ne'
      have h1 := h 0 (q - 2 * t * e)
      have h2 : 1 + (q - (q - 2 * t * e)) / (2 * t) = 1 + e := by
        field_simp
        ring
      rw [h2, volume_sum_le.2 (by linarith) (by linarith)] at h1
      have h3 : e * (q - t - e * (2 * t + q / 2) + t * e ^ 2) ≤ 0 := by linarith
      have h4 : 0 < q - t - e * (2 * t + q / 2) + t * e ^ 2 := by
        have h6 : 0 < t * e ^ 2 := by positivity
        linarith
      exact (mul_pos he0 h4).not_ge h3
  · rintro rfl i a
    rcases le_total a 0 with ha | ha
    · exact (mul_nonpos_of_nonpos_of_nonneg ha measureReal_nonneg).trans (by linarith)
    rcases le_total a q with ha1 | ha1
    · have h1 : 1 ≤ 1 + (q - a) / (2 * q) := by
        have := div_nonneg (sub_nonneg.2 ha1) ht2.le
        linarith
      have h2 : 1 + (q - a) / (2 * q) ≤ 2 := by
        have := (div_le_one ht2).2 (show q - a ≤ 2 * q by linarith)
        linarith
      have h3 : 2 - (1 + (q - a) / (2 * q)) = (q + a) / (2 * q) := by
        field_simp
        ring
      rw [volume_sum_le.2 h1 h2, h3, div_pow]
      have h4 : a * (1 - (q + a) ^ 2 / (2 * q) ^ 2 / 2) =
          q / 2 - (a - q) ^ 2 * (a + 4 * q) / (8 * q ^ 2) := by
        field_simp
        ring
      rw [h4]
      have h5 : 0 ≤ (a - q) ^ 2 * (a + 4 * q) / (8 * q ^ 2) := by positivity
      linarith
    · have h3 : 1 + (q - a) / (2 * q) = (3 * q - a) / (2 * q) := by
        field_simp
        ring
      rw [h3]
      rcases le_total a (3 * q) with ha2 | ha2
      · rw [volume_sum_le.1 (div_nonneg (sub_nonneg.2 ha2) ht2.le)
          ((div_le_one ht2).2 (by linarith)), div_pow]
        have h4 : a * ((3 * q - a) ^ 2 / (2 * q) ^ 2 / 2) =
            q / 2 - (a - q) ^ 2 * (4 * q - a) / (8 * q ^ 2) := by
          field_simp
          ring
        rw [h4]
        have h5 : 0 ≤ (a - q) ^ 2 * (4 * q - a) / (8 * q ^ 2) :=
          div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
        linarith
      · have h4 : volume.real {z : Fin 2 → ℝ | z ∈ Icc 0 1 ∧ ∑ l, z l ≤ (3 * q - a) / (2 * q)} ≤
            volume.real {z : Fin 2 → ℝ | z ∈ Icc 0 1 ∧ ∑ l, z l ≤ 0} := by
          have hsub : {z : Fin 2 → ℝ | z ∈ Icc 0 1 ∧ ∑ l, z l ≤ 0} ⊆ Icc 0 1 := fun z hz => hz.1
          refine measureReal_mono (fun z hz => ⟨hz.1, hz.2.trans ?_⟩)
            ((measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top).ne
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) ht2.le
        rw [volume_sum_le.1 le_rfl zero_le_one] at h4
        have h5 := le_antisymm (h4.trans_eq (by norm_num)) measureReal_nonneg
        rw [h5, mul_zero]
        linarith

/-- **Prices and profits of two firms with compatible and with incompatible components.** Two firms
$i \in \{0, 1\}$ each produce the two components $k \in \{0, 1\}$ of a system at no cost. The
consumers are the points $z = (z_0, z_1)$ of $[0, 1]^2$ with Lebesgue measure. Each consumer buys
one unit of each component, and component $k$ of firm $i$ causes the loss $t\, |z_k - i|$, where
$t > 0$. The firms choose real prices simultaneously, the payoff of a firm is its revenue, and a
consumer minimizes the sum of prices and losses.

1. If the components are compatible, a firm chooses a price for each component, and a consumer may
   combine components of both firms. The only pure-strategy Nash equilibrium has the price $t$ for
   every component, so that a system costs $2 t$, and each firm earns $t$.
2. If the components are incompatible, a firm chooses a price for its system, and a consumer buys a
   system of one firm. The only pure-strategy Nash equilibrium in which both prices are equal has
   the price $t$ for a system, and each firm earns $t / 2$.

So each firm earns more in the first equilibrium. Indifferent consumers are counted for both firms;
for $t > 0$ they have measure zero.

Source: C. Matutes and P. Regibeau, "Mix and Match: Product Compatibility without Network
Externalities", RAND Journal of Economics 19 (1988) (not read; unverified). -/
theorem isNash_compatible_and_incompatible {t : ℝ} (ht : 0 < t) :
    ((∀ P, (compatibleGame t).IsNash P ↔ P = fun _ _ => t) ∧
      ∀ i, (compatibleGame t).payoff i (fun _ _ => t) = t) ∧
    (∀ q, (incompatibleGame t).IsNash (fun _ => q) ↔ q = t) ∧
      ∀ i, (incompatibleGame t).payoff i (fun _ => t) = t / 2 := by
  refine ⟨⟨isNash_compatible ht, fun i => ?_⟩, isNash_incompatible ht,
    payoff_incompatible_self ht t⟩
  have ht2 : 0 < 2 * t := by linarith
  rw [payoff_compatible ht, Fin.sum_univ_two, revenue, add_sub_cancel_right,
    cut_of_mem (by positivity) ((div_le_one ht2).2 (by linarith))]
  field_simp
  ring

end Domains.Economics.MixAndMatch
