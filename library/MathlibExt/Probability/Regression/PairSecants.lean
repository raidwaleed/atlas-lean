/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted least squares and secants

`MathlibExt.weighted_secants_least_squares` expresses the fitted line as a weighted mean of
secants. `MathlibExt.weighted_secants_design_bias` gives its expectation and bias for fixed
and random designs.
-/

open MeasureTheory ProbabilityTheory

namespace MathlibExt

variable {n : ℕ}

private lemma pair_weights_pos (x w : Fin n → ℝ) (hx : ∃ i j, x i ≠ x j) (hw : ∀ i, 0 < w i) :
    let S := Finset.univ.filter (fun r : Fin n × Fin n ↦ r.1 < r.2 ∧ x r.1 ≠ x r.2)
    let P := fun r : Fin n × Fin n ↦ w r.1 * w r.2 * (x r.1 - x r.2) ^ 2
    (∀ r ∈ S, 0 < P r) ∧ 0 < ∑ r ∈ S, P r := by
  intro S P
  have hp (r) (hr : r ∈ S) : 0 < P r :=
    mul_pos (mul_pos (hw _) (hw _)) (sq_pos_of_ne_zero (sub_ne_zero.mpr
      (Finset.mem_filter.mp hr).2.2))
  refine ⟨hp, Finset.sum_pos hp ?_⟩
  obtain ⟨i, j, hij⟩ := hx
  rcases lt_or_gt_of_ne (ne_of_apply_ne x hij) with h | h
  · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hij⟩⟩
  · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hij.symm⟩⟩

-- Combine both orientations of each pair. Terms at equal abscissae are zero before division.
private lemma pair_determinant (x w u v : Fin n → ℝ) (f : Fin n × Fin n → ℝ)
    (hf : ∀ r : Fin n × Fin n, x r.1 ≠ x r.2 → f r =
      w r.1 * w r.2 * (x r.1 - x r.2) * (u r.1 * v r.2 - u r.2 * v r.1)) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin n × Fin n ↦ r.1 < r.2 ∧ x r.1 ≠ x r.2), f r) =
      (∑ i, w i * x i * u i) * (∑ i, w i * v i) -
      (∑ i, w i * u i) * (∑ i, w i * x i * v i) := by
  let g := fun r : Fin n × Fin n ↦ w r.1 * w r.2 * (x r.1 - x r.2) * u r.1 * v r.2
  let h := fun r : Fin n × Fin n ↦ if r.1 < r.2 ∧ x r.1 ≠ x r.2 then g r.swap else 0
  calc
    _ = (∑ r, if r.1 < r.2 ∧ x r.1 ≠ x r.2 then g r else 0) + ∑ r, h r := by
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      unfold h
      split
      · next hr => rw [hf r hr.2]; dsimp [g]; ring
      · simp
    _ = ∑ r, g r := by
      rw [← Equiv.sum_comp (Equiv.prodComm _ _) h, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
      by_cases he : x i = x j
      · simp [h, g, he]
      rcases lt_or_gt_of_ne (ne_of_apply_ne x he) with hl | hl <;>
        simp [h, he, Ne.symm he, hl, not_lt.mpr hl.le]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [g]
      ring

private lemma unique_fit_of_normal (x w y : Fin n → ℝ) (hx : ∃ i j, x i ≠ x j) (hw : ∀ i, 0 < w i)
    (a b : ℝ) (h₀ : ∑ i, w i * (y i - a - b * x i) = 0)
    (h₁ : ∑ i, w i * x i * (y i - a - b * x i) = 0) :
    let F := fun c : ℝ × ℝ ↦ ∑ i, w i * (y i - c.1 - c.2 * x i) ^ 2
    ∀ c, IsMinOn F Set.univ c ↔ c = (a, b) := by
  intro F
  let G := fun (c : ℝ × ℝ) i ↦ w i * ((a - c.1) + (b - c.2) * x i) ^ 2
  have hG (c) (i) : 0 ≤ G c i := mul_nonneg (hw i).le (sq_nonneg _)
  have gap (c) : F c = F (a, b) + ∑ i, G c i := by
    calc
      _ = F (a, b) + (∑ i, G c i) + 2 * (a - c.1) * (∑ i, w i * (y i - a - b * x i)) +
          2 * (b - c.2) * (∑ i, w i * x i * (y i - a - b * x i)) := by
        simp only [F, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [G]
        ring
      _ = _ := by rw [h₀, h₁]; ring
  have hmin : IsMinOn F Set.univ (a, b) := by
    refine isMinOn_univ_iff.mpr fun c ↦ ?_
    rw [gap c]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hG c i)
  intro c
  refine ⟨fun hc ↦ ?_, by rintro rfl; exact hmin⟩
  have he := le_antisymm (isMinOn_univ_iff.mp hc (a, b)) (isMinOn_univ_iff.mp hmin c)
  rw [gap c, add_eq_left] at he
  have zero (i) : a - c.1 + (b - c.2) * x i = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hG c i)).mp he i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left (hw i).ne')
  obtain ⟨i, j, hij⟩ := hx
  have hmul : (b - c.2) * (x i - x j) = 0 := by linarith only [zero i, zero j]
  have hb := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hij))
  have ha : a = c.1 :=
    sub_eq_zero.mp (by simpa only [hb, sub_self, zero_mul, add_zero] using zero i)
  exact Prod.ext ha.symm hb.symm

/-- For at least two real data points with positive weights and not all abscissae equal,
the weighted least-squares line is unique. Its slope and its value at every real argument
are the means of the secant slopes and values with weights $w_iw_j(x_i-x_j)^2$, taken over
$i<j$ with $x_i\ne x_j$. Its value at $t$ is also the mean of $y_i-\hat b(x_i-t)$ with
weights $w_i$, where $\hat b$ is the fitted slope. -/
public theorem weighted_secants_least_squares (n : ℕ) (x w y : Fin n → ℝ) (hn : 2 ≤ n)
    (hx : ∃ i j, x i ≠ x j) (hw : ∀ i, 0 < w i) :
    let S := Finset.univ.filter (fun r : Fin n × Fin n ↦ r.1 < r.2 ∧ x r.1 ≠ x r.2)
    let P := fun r : Fin n × Fin n ↦ w r.1 * w r.2 * (x r.1 - x r.2) ^ 2
    let B := fun r : Fin n × Fin n ↦ (y r.1 - y r.2) / (x r.1 - x r.2)
    let L := fun r t ↦ y r.1 + B r * (t - x r.1)
    let F := fun c : ℝ × ℝ ↦ ∑ i, w i * (y i - c.1 - c.2 * x i) ^ 2
    (∀ r ∈ S, 0 < P r) ∧ (∃! c, IsMinOn F Set.univ c) ∧ ∀ c, IsMinOn F Set.univ c →
      c.2 = (∑ r ∈ S, P r * B r) / (∑ r ∈ S, P r) ∧ ∀ t : ℝ,
        c.1 + c.2 * t = (∑ r ∈ S, P r * L r t) / (∑ r ∈ S, P r) ∧
        c.1 + c.2 * t = (∑ i, w i * (y i - c.2 * (x i - t))) / (∑ i, w i) := by
  intro S P B L F
  let D := ∑ r ∈ S, P r
  obtain ⟨hp, hD⟩ : (∀ r ∈ S, 0 < P r) ∧ 0 < D := pair_weights_pos x w hx hw
  have hW : 0 < ∑ i, w i := Finset.sum_pos (fun i _ ↦ hw i)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have det : D = (∑ i, w i * x i * x i) * (∑ i, w i) - (∑ i, w i * x i) * (∑ i, w i * x i) := by
    simpa only [mul_one] using pair_determinant x w x (fun _ ↦ 1) P
      (fun r _ ↦ by dsimp [P]; ring)
  let a := (∑ r ∈ S, P r * L r 0) / D
  let b := (∑ r ∈ S, P r * B r) / D
  have ha : a * D = (∑ i, w i * x i * x i) * (∑ i, w i * y i) -
      (∑ i, w i * x i) * (∑ i, w i * x i * y i) := by
    unfold a
    rw [div_mul_cancel₀ _ hD.ne']
    apply pair_determinant x w x y
    intro r hr
    have hne := sub_ne_zero.mpr hr
    dsimp [P, L, B]
    field_simp
    ring
  have hb : b * D = (∑ i, w i * x i * y i) * (∑ i, w i) -
      (∑ i, w i * y i) * (∑ i, w i * x i) := by
    unfold b
    rw [div_mul_cancel₀ _ hD.ne']
    have h := pair_determinant x w y (fun _ ↦ 1) (fun r ↦ P r * B r) (by
      intro r hr
      have hne := sub_ne_zero.mpr hr
      dsimp [P, B]
      field_simp)
    simpa only [mul_one] using h
  have normal (u : Fin n → ℝ) : (∑ i, w i * u i * (y i - a - b * x i)) =
      (∑ i, w i * u i * y i) - (∑ i, w i * u i) * a - (∑ i, w i * u i * x i) * b := by
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h₀ : ∑ i, w i * (y i - a - b * x i) = 0 := by
    have h := normal (fun _ ↦ 1)
    simp only [mul_one] at h
    rw [h]
    apply mul_right_cancel₀ hD.ne'
    rw [zero_mul, sub_mul, sub_mul, mul_assoc _ a D, mul_assoc _ b D, ha, hb, det]
    ring
  have h₁ : ∑ i, w i * x i * (y i - a - b * x i) = 0 := by
    rw [normal x]
    apply mul_right_cancel₀ hD.ne'
    rw [zero_mul, sub_mul, sub_mul, mul_assoc _ a D, mul_assoc _ b D, ha, hb, det]
    ring
  have fit := unique_fit_of_normal x w y hx hw a b h₀ h₁
  refine ⟨hp, ⟨(a, b), (fit _).mpr rfl, fun c hc ↦ (fit c).mp hc⟩, ?_⟩
  intro c hc
  rw [(fit c).mp hc]
  refine ⟨rfl, fun t ↦ ⟨?_, ?_⟩⟩
  · apply (eq_div_iff hD.ne').mpr
    change (a + b * t) * D = _
    rw [add_mul, mul_right_comm b t D, show a * D = _ from div_mul_cancel₀ _ hD.ne',
      show b * D = _ from div_mul_cancel₀ _ hD.ne', Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by dsimp [L]; ring
  · apply (eq_div_iff hW.ne').mpr
    calc
      _ = ∑ i, w i * (y i - b * (x i - t)) - ∑ i, w i * (y i - a - b * x i) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := by rw [h₀, sub_zero]

variable {Ω : Type*} [MeasurableSpace Ω]

-- Restrict every factor to its own design event before applying independence.
private lemma design_product {μ : Measure Ω} {ν : Measure (ℝ × ℝ)} (Z : Fin n → Ω → ℝ × ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hi : iIndepFun Z μ) (hlaw : ∀ i, μ.map (Z i) = ν)
    (A : Fin n → Set (ℝ × ℝ)) (hA : ∀ i, MeasurableSet (A i))
    (f : Fin n → ℝ × ℝ → ℝ) (hf : ∀ i, Measurable (f i)) :
    (∫ o in {o | ∀ i, Z i o ∈ A i}, ∏ i, f i (Z i o) ∂μ) =
      ∏ i, ∫ z in A i, f i z ∂ν := by
  classical
  let H := {o | ∀ i, Z i o ∈ A i}
  have hH : MeasurableSet H := by
    rw [show H = ⋂ i, Z i ⁻¹' A i by ext; simp [H]]
    exact MeasurableSet.iInter fun i ↦ (hA i).preimage (hZ i)
  let g := fun i ↦ (A i).indicator (f i)
  have hg (i) : Measurable (g i) := (hf i).indicator (hA i)
  have hprod : H.indicator (fun o ↦ ∏ i, f i (Z i o)) = fun o ↦ ∏ i, g i (Z i o) := by
    funext o
    simp only [H, g, Set.indicator, Set.mem_ofPred_eq, Fintype.prod_ite_zero]
    by_cases ho : ∀ i, Z i o ∈ A i <;> simp [ho]
  rw [← integral_indicator hH, hprod, hi.integral_fun_prod_comp (f := g)
    (fun i ↦ (hZ i).aemeasurable) (fun i ↦ (hg i).aestronglyMeasurable)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← integral_map (hZ i).aemeasurable (hg i).aestronglyMeasurable, hlaw]
  exact integral_indicator (hA i)

private lemma design_means {μ : Measure Ω}
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] (x m : Fin n → ℝ)
    (Z : Fin n → Ω → ℝ × ℝ) (hZ : ∀ i, Measurable (Z i)) (hi : iIndepFun Z μ)
    (hlaw : ∀ i, μ.map (Z i) = ν) (hint : Integrable Prod.snd ν)
    (hatom : ∀ i, 0 < ν {z | z.1 = x i} ∧ m i =
      (∫ z in {z | z.1 = x i}, z.2 ∂ν) / ν.real {z | z.1 = x i}) :
    let H := {o | ∀ i, (Z i o).1 = x i}
    let ρ := (μ H)⁻¹ • μ.restrict H
    0 < μ H ∧ (∀ᵐ o ∂ρ, o ∈ H) ∧ ∀ i, Integrable (fun o ↦ (Z i o).2) ρ ∧
      (∫ o, (Z i o).2 ∂ρ) = m i := by
  intro H ρ
  let A := fun i ↦ {z : ℝ × ℝ | z.1 = x i}
  have hA (i) : MeasurableSet (A i) := measurableSet_eq_fun measurable_fst measurable_const
  have hH : MeasurableSet H := by
    rw [show H = ⋂ i, Z i ⁻¹' A i by ext; simp [H, A]]
    exact MeasurableSet.iInter fun i ↦ (hA i).preimage (hZ i)
  have hp := design_product Z hZ hi hlaw A hA
  have hset : {o | ∀ i, Z i o ∈ A i} = H := rfl
  simp only [hset] at hp
  have mass : μ.real H = ∏ j, ν.real (A j) := by
    simpa only [Finset.prod_const_one, setIntegral_one_eq_measureReal] using
      hp (fun _ _ ↦ 1) (fun _ ↦ measurable_const)
  have pos (i) : 0 < ν.real (A i) := ENNReal.toReal_pos (hatom i).1.ne' (measure_ne_top _ _)
  have hreal : 0 < μ.real H := mass.symm ▸ Finset.prod_pos (fun i _ ↦ pos i)
  have hμ : 0 < μ H := (ENNReal.toReal_pos_iff.mp hreal).1
  refine ⟨hμ, Measure.ae_smul_measure (ae_restrict_mem hH) _, fun i ↦ ⟨?_, ?_⟩⟩
  · have h : Integrable Prod.snd (μ.map (Z i)) := by rw [hlaw]; exact hint
    exact (h.comp_measurable (hZ i)).restrict.smul_measure (ENNReal.inv_ne_top.mpr hμ.ne')
  · have one (j : Fin n) : (∫ z in A j, if j = i then z.2 else 1 ∂ν) =
        (if j = i then m j else 1) * ν.real (A j) := by
      by_cases hj : j = i
      · simp only [ite_eq_left hj]
        exact ((eq_div_iff (pos j).ne').mp (hatom j).2).symm
      · simp only [ite_eq_right hj, setIntegral_one_eq_measureReal, one_mul]
    have he := hp (fun j z ↦ if j = i then z.2 else 1) (by
      intro j
      by_cases hj : j = i <;> simp [hj, measurable_snd])
    simp only [Fintype.prod_ite_eq', one, Finset.prod_mul_distrib, ← mass] at he
    unfold ρ
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    change (μ.real H)⁻¹ * (∫ o in H, (Z i o).2 ∂μ) = _
    rw [he, mul_comm (m i), inv_mul_cancel_left₀ hreal.ne']

/-- Suppose at least two design points have different abscissae and all weights are positive.
The function $m$ is defined on $D$ containing the design, and $M$ is any extension to the real
line. For integrable responses with means $m(x_i)$, the expectation of the fitted value at
any real $t$ is the mean of the secant values of $m$ with weights $w_iw_j(x_i-x_j)^2$ over
$i<j$ with $x_i\ne x_j$. For $t\in D$ the bias is the same mean of the secant errors, and
any pair with an endpoint at $t$ has zero error there.

No independence is required for fixed design. The probability assumption on $\mu$ makes the
integrals expectations; the fixed-design calculation itself only needs integrability.
For independent measurable pairs with common probability law $\nu$,
integrable second coordinate, positive masses at the specified abscissae and the given
conditional means there, the full design event has positive probability. The same conclusions
hold under the normalized restriction to that event. The weights are their fixed values on
the event and may thus depend on the design. -/
public theorem weighted_secants_design_bias (μ : Measure Ω) [_hμ : IsProbabilityMeasure μ]
    (n : ℕ) (x w : Fin n → ℝ) (hn : 2 ≤ n) (hx : ∃ i j, x i ≠ x j) (hw : ∀ i, 0 < w i)
    (D : Set ℝ) (hD : ∀ i, x i ∈ D) (m : D → ℝ) (M : ℝ → ℝ)
    (hM : ∀ t (ht : t ∈ D), M t = m ⟨t, ht⟩) :
    let S := Finset.univ.filter (fun r : Fin n × Fin n ↦ r.1 < r.2 ∧ x r.1 ≠ x r.2)
    let P := fun r : Fin n × Fin n ↦ w r.1 * w r.2 * (x r.1 - x r.2) ^ 2
    let L := fun (r : Fin n × Fin n) (t : ℝ) ↦ M (x r.1) +
      (M (x r.1) - M (x r.2)) / (x r.1 - x r.2) * (t - x r.1)
    let formula := fun (ρ : Measure Ω) (X Y : Fin n → Ω → ℝ) ↦ ∀ c : Ω → ℝ × ℝ,
      (∀ᵐ o ∂ρ, IsMinOn (fun a : ℝ × ℝ ↦ ∑ i, w i * (Y i o - a.1 - a.2 * X i o) ^ 2)
        Set.univ (c o)) →
      ∀ t : ℝ, let e := ∫ o, ((c o).1 + (c o).2 * t) ∂ρ
        Integrable (fun o ↦ (c o).1 + (c o).2 * t) ρ ∧
        e = (∑ r ∈ S, P r * L r t) / (∑ r ∈ S, P r) ∧
        ∀ ht : t ∈ D, e - m ⟨t, ht⟩ = (∑ r ∈ S, P r * (L r t - m ⟨t, ht⟩)) / (∑ r ∈ S, P r) ∧
          (∀ r ∈ S, x r.1 = t ∨ x r.2 = t → L r t - m ⟨t, ht⟩ = 0)
    (∀ Y : Fin n → Ω → ℝ, (∀ i, Integrable (Y i) μ) →
      (∀ i, (∫ o, Y i o ∂μ) = m ⟨x i, hD i⟩) → formula μ (fun i _ ↦ x i) Y) ∧
    ∀ (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] (X Y : Fin n → Ω → ℝ),
      Integrable Prod.snd ν → (∀ i, Measurable (fun o ↦ (X i o, Y i o))) →
      iIndepFun (fun i o ↦ (X i o, Y i o)) μ →
      (∀ i, μ.map (fun o ↦ (X i o, Y i o)) = ν) →
      (∀ i, 0 < ν {z | z.1 = x i} ∧ m ⟨x i, hD i⟩ =
        (∫ z in {z | z.1 = x i}, z.2 ∂ν) / ν.real {z | z.1 = x i}) →
      let H := {o | ∀ i, X i o = x i}
      0 < μ H ∧ formula ((μ H)⁻¹ • μ.restrict H) X Y := by
  intro S P L formula
  have total : 0 < ∑ r ∈ S, P r := (pair_weights_pos x w hx hw).2
  have fixed (ρ : Measure Ω) (X Y : Fin n → Ω → ℝ) (hX : ∀ᵐ o ∂ρ, ∀ i, X i o = x i)
      (hY : ∀ i, Integrable (Y i) ρ) (hm : ∀ i, (∫ o, Y i o ∂ρ) = m ⟨x i, hD i⟩) :
      formula ρ X Y := by
    intro c hc t e
    let f := fun (r : Fin n × Fin n) o ↦ P r * (Y r.1 o +
      (Y r.1 o - Y r.2 o) / (x r.1 - x r.2) * (t - x r.1))
    have hint (r) (_ : r ∈ S) : Integrable (f r) ρ :=
      ((hY r.1).add ((((hY r.1).sub (hY r.2)).div_const _).mul_const _)).const_mul _
    have heq : (fun o ↦ (c o).1 + (c o).2 * t) =ᵐ[ρ]
        fun o ↦ (∑ r ∈ S, f r o) / (∑ r ∈ S, P r) := by
      filter_upwards [hc, hX] with o ho hxo
      simp only [hxo] at ho
      exact ((weighted_secants_least_squares n x w (fun i ↦ Y i o) hn hx hw).2.2 (c o) ho).2 t |>.1
    have he : e = (∑ r ∈ S, P r * L r t) / (∑ r ∈ S, P r) := by
      unfold e
      rw [integral_congr_ae heq, integral_div, integral_finsetSum S hint]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsub : Integrable (fun o ↦ Y r.1 o - Y r.2 o) ρ := (hY r.1).sub (hY r.2)
      unfold f L
      rw [integral_const_mul, integral_add (hY r.1) ((hsub.div_const _).mul_const _),
        integral_mul_const, integral_div, integral_sub (hY r.1) (hY r.2), hm, hm,
        hM _ (hD r.1), hM _ (hD r.2)]
    refine ⟨((integrable_finsetSum S hint).div_const _).congr heq.symm, he, fun ht ↦ ⟨?_, ?_⟩⟩
    · simp only [he, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      field_simp
    · intro r hr ht'
      have hne := sub_ne_zero.mpr (Finset.mem_filter.mp hr).2.2
      rw [← hM _ ht]
      unfold L
      rcases ht' with ht' | ht'
      · rw [← ht']; ring
      · rw [← ht']
        field_simp
        ring
  constructor
  · exact fun Y hY hm ↦ fixed μ _ Y (ae_of_all _ fun _ _ ↦ rfl) hY hm
  intro ν _ X Y hint hZ hi hlaw hatom H
  obtain ⟨hpos, hX, hY⟩ := design_means ν x (fun i ↦ m ⟨x i, hD i⟩)
    (fun i o ↦ (X i o, Y i o)) hZ hi hlaw hint hatom
  exact ⟨hpos, fixed _ X Y hX (fun i ↦ (hY i).1) (fun i ↦ (hY i).2)⟩

end MathlibExt
