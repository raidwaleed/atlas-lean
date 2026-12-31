/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SemialgebraicSets
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Kozyakin's matrix pair as a function of one parameter
-/

open MvPolynomial Set TauCeti

namespace MathlibExt

/- A single square root remains after substituting the eight entries. The denominator
is chosen positive on the admissible domain, so it preserves strict inequalities. -/
private abbrev Param := Fin 1 → ℝ
private abbrev Poly := MvPolynomial (Fin 1) ℝ
private noncomputable def radicand : Poly := 1 - X 0 ^ 2
private noncomputable def denom : Poly := 2 - 3 * C Real.pi * X 0 ^ 3
private noncomputable def domain : Set Param := {z | 0 ≤ eval z radicand ∧ eval z denom ≠ 0}

private def Radical (f : Param → ℝ) : Prop :=
  ∃ A B D : Poly, ∀ z ∈ domain, 0 < eval z D ∧
    f z * eval z D = eval z A + eval z B * Real.sqrt (eval z radicand)

private lemma Radical.add {f g : Param → ℝ} (hf : Radical f) (hg : Radical g) :
    Radical (fun z => f z + g z) := by
  obtain ⟨A, B, D, h⟩ := hf
  obtain ⟨P, Q, E, k⟩ := hg
  refine ⟨A * E + P * D, B * E + Q * D, D * E, fun z hz => ?_⟩
  simp only [map_mul, map_add]
  refine ⟨mul_pos (h z hz).1 (k z hz).1, ?_⟩
  linear_combination eval z E * (h z hz).2 + eval z D * (k z hz).2

private lemma Radical.mul {f g : Param → ℝ} (hf : Radical f) (hg : Radical g) :
    Radical (fun z => f z * g z) := by
  obtain ⟨A, B, D, h⟩ := hf
  obtain ⟨P, Q, E, k⟩ := hg
  refine ⟨A * P + B * Q * radicand, A * Q + B * P, D * E, fun z hz => ?_⟩
  simp only [map_mul, map_add]
  refine ⟨mul_pos (h z hz).1 (k z hz).1, ?_⟩
  rw [mul_mul_mul_comm, (h z hz).2, (k z hz).2]
  linear_combination eval z B * eval z Q * Real.sq_sqrt hz.1

private lemma radical_pos_iff (a b v : ℝ) (hv : 0 ≤ v) :
    0 < a + b * Real.sqrt v ↔ (0 < a ∧ (0 ≤ b ∨ b ^ 2 * v < a ^ 2)) ∨
      (0 < b ∧ a ^ 2 < b ^ 2 * v) := by
  have he : (b * Real.sqrt v) ^ 2 = b ^ 2 * v := by rw [mul_pow, Real.sq_sqrt hv]
  rw [← he, sq_lt_sq, sq_lt_sq, abs_eq_max_neg, abs_eq_max_neg]
  have hp (h : 0 ≤ b) := mul_nonneg h (Real.sqrt_nonneg v)
  have hn (h : b ≤ 0) := mul_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg v)
  grind

private lemma domain_semi : IsSemialgebraic domain :=
  (isSemialgebraic_eval_nonneg radicand).inter (isSemialgebraic_eval_ne_zero denom)

private lemma Radical.pos_set {f : Param → ℝ} (hf : Radical f) :
    IsSemialgebraic {z ∈ domain | 0 < f z} := by
  obtain ⟨A, B, D, h⟩ := hf
  let P := B ^ 2 * radicand
  have hs := domain_semi.inter (((isSemialgebraic_eval_pos A).inter
    ((isSemialgebraic_eval_nonneg B).union (isSemialgebraic_eval_lt P (A ^ 2)))).union
      ((isSemialgebraic_eval_pos B).inter (isSemialgebraic_eval_lt (A ^ 2) P)))
  convert hs using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, mem_union, P, map_mul, map_pow]
  refine and_congr_right fun hz => ?_
  rw [← mul_pos_iff_of_pos_right (h z hz).1, (h z hz).2, radical_pos_iff _ _ _ hz.1]

private lemma radical_preimage {x : Param → Fin 8 → ℝ} (hx : ∀ i, Radical (fun z => x z i))
    {U : Set (Fin 8 → ℝ)} (hU : IsSemialgebraic U) : IsSemialgebraic {z ∈ domain | x z ∈ U} := by
  have pos (p : MvPolynomial (Fin 8) ℝ) : IsSemialgebraic {z ∈ domain | 0 < eval (x z) p} := by
    apply Radical.pos_set
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨C c, 0, 1, fun z _ => by simp⟩
    | add p q hp hq => simpa only [map_add] using hp.add hq
    | mul_X p i hp => simpa only [map_mul, eval_X] using hp.mul (hx i)
  refine IsSemialgebraic.induction (motive := fun s => IsSemialgebraic {z ∈ domain | x z ∈ s})
    (fun p => ?_) pos (fun s _ ih => ?_) (fun s t _ _ hs ht => ?_) hU
  · convert domain_semi.sdiff ((pos p).union (pos (-p))) using 1
    ext z
    simp only [mem_ofPred_eq, mem_sdiff, mem_union, map_neg]
    grind
  · convert domain_semi.sdiff ih using 1
    ext z
    simp only [mem_ofPred_eq, mem_sdiff, mem_compl_iff]
    tauto
  · convert hs.union ht using 1
    ext z
    simp only [mem_ofPred_eq, mem_union, and_or_left]

/-- Kozyakin's polynomial lift in the coordinates `t,c,A,B`, with `A` and `B` in row order.
Here `c ≥ 0` and `c² = 1 - t²`. For `d = 2 - 3πt³ ≠ 0` and `u = 1 - t⁴`, the first row of
`dA` is `2u(c,-t)` and the second is zero. The rows of `B` are `u(c,-t)` and `u(t,c)`. -/
@[expose] public def kozyakinLift (t c : ℝ) (x : Fin 8 → ℝ) : Prop :=
  let d := 2 - 3 * Real.pi * t ^ 3
  let u := 1 - t ^ 4
  0 ≤ 1 - t ^ 2 ∧ d ≠ 0 ∧ 0 ≤ c ∧ c ^ 2 = 1 - t ^ 2 ∧
    d * x 0 = 2 * u * c ∧ d * x 1 = -2 * u * t ∧ d * x 2 = 0 ∧ d * x 3 = 0 ∧
    x 4 = u * c ∧ x 5 = -u * t ∧ x 6 = u * t ∧ x 7 = u * c

private lemma lift_semi : IsSemialgebraic
    {y : Fin 10 → ℝ | kozyakinLift (y 0) (y 1) (fun i => y i.succ.succ)} := by
  let t : MvPolynomial (Fin 10) ℝ := X 0
  let c : MvPolynomial (Fin 10) ℝ := X 1
  let v := 1 - t ^ 2
  let d := 2 - 3 * C Real.pi * t ^ 3
  let u := 1 - t ^ 4
  let x (i : Fin 8) : MvPolynomial (Fin 10) ℝ := X i.succ.succ
  have hB := (isSemialgebraic_eval_eq (x 4) (u * c)).inter <|
    (isSemialgebraic_eval_eq (x 5) (-u * t)).inter <|
    (isSemialgebraic_eval_eq (x 6) (u * t)).inter (isSemialgebraic_eval_eq (x 7) (u * c))
  have hA := (isSemialgebraic_eval_eq (d * x 0) (2 * u * c)).inter <|
    (isSemialgebraic_eval_eq (d * x 1) (-2 * u * t)).inter <|
    (isSemialgebraic_eval_eq_zero (d * x 2)).inter <|
    (isSemialgebraic_eval_eq_zero (d * x 3)).inter hB
  have hs := (isSemialgebraic_eval_nonneg v).inter <| (isSemialgebraic_eval_ne_zero d).inter <|
    (isSemialgebraic_eval_nonneg c).inter <| (isSemialgebraic_eval_eq (c ^ 2) v).inter hA
  convert hs using 1
  ext y
  simp only [mem_ofPred_eq, kozyakinLift, mem_inter_iff, x, t, c, d, u, v, map_mul, map_sub,
    map_neg, map_one, map_ofNat, map_pow, eval_X, eval_C]

private lemma interval_iff (t : ℝ) : t ∈ Icc (-1) 1 ↔ 0 ≤ 1 - t ^ 2 := by
  rw [sub_nonneg, sq_le_one_iff_abs_le_one, abs_le, mem_Icc]

/-- Kozyakin's lift is semialgebraic in ten coordinates. The fiber over `t` is the
specified singleton for `-1 ≤ t ≤ 1` and `2 - 3πt³ ≠ 0`, and is empty otherwise. -/
public theorem kozyakin_lift_fibres :
    let d := fun t : ℝ => 2 - 3 * Real.pi * t ^ 3
    let u := fun t : ℝ => 1 - t ^ 4
    IsSemialgebraic {y : Fin 10 → ℝ | kozyakinLift (y 0) (y 1) (fun i => y i.succ.succ)} ∧
    ∀ t : ℝ, (t ∈ Icc (-1) 1 ∧ d t ≠ 0 →
      let c := Real.sqrt (1 - t ^ 2)
      ∀ h x, kozyakinLift t h x ↔ h = c ∧ x =
        ![2 * u t * c / d t, -2 * u t * t / d t, 0, 0, u t * c, -u t * t, u t * t, u t * c]) ∧
      (¬ (t ∈ Icc (-1) 1 ∧ d t ≠ 0) → ¬ ∃ h x, kozyakinLift t h x) := by
  intro d u
  refine ⟨lift_semi, fun t => ⟨?_, ?_⟩⟩
  · rintro ⟨ht, hd⟩ c h x
    have hv := (interval_iff t).mp ht
    constructor
    · rintro ⟨_, _, hh, hh2, h0, h1, h2, h3, h4, h5, h6, h7⟩
      have he : h = c := ((Real.sqrt_eq_iff_eq_sq hv hh).mpr hh2.symm).symm
      refine ⟨he, ?_⟩
      subst h
      funext i
      fin_cases i
      · exact (eq_div_iff hd).mpr ((mul_comm _ _).trans h0)
      · exact (eq_div_iff hd).mpr ((mul_comm _ _).trans h1)
      · exact (mul_eq_zero_iff_left hd).mp h2
      · exact (mul_eq_zero_iff_left hd).mp h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
    · rintro ⟨rfl, rfl⟩
      exact ⟨hv, hd, Real.sqrt_nonneg _, Real.sq_sqrt hv, mul_div_cancel₀ _ hd,
        mul_div_cancel₀ _ hd, mul_zero _, mul_zero _, rfl, rfl, rfl, rfl⟩
  · rintro hn ⟨h, x, hv, hd, _⟩
    exact hn ⟨(interval_iff t).mpr hv, hd⟩

private noncomputable def pair (t : ℝ) : Fin 8 → ℝ :=
  let d := 2 - 3 * Real.pi * t ^ 3
  let u := 1 - t ^ 4
  let c := Real.sqrt (1 - t ^ 2)
  ![2 * u * c / d, -2 * u * t / d, 0, 0, u * c, -u * t, u * t, u * c]

-- Using d² as the common denominator works on both sides of the excluded parameter.
private lemma pair_radical (i : Fin 8) : Radical (fun z => pair (z 0) i) := by
  let t : Poly := X 0
  let u := 1 - t ^ 4
  let D := denom ^ 2
  let A : Fin 8 → Poly := ![0, -2 * u * t * denom, 0, 0, 0, -u * t * D, u * t * D, 0]
  let B : Fin 8 → Poly := ![2 * u * denom, 0, 0, 0, u * D, 0, 0, u * D]
  refine ⟨A i, B i, D, fun z hz => ⟨?_, ?_⟩⟩
  · simp only [D, map_pow]
    exact sq_pos_of_ne_zero hz.2
  · have hd : 2 - 3 * Real.pi * z 0 ^ 3 ≠ 0 := by simpa [denom] using hz.2
    fin_cases i <;> simp [A, B, D, u, t, pair, denom, radicand] <;> field_simp

private lemma parameter_semi (U : Set (Fin 8 → ℝ)) (hU : IsSemialgebraic U) :
    IsSemialgebraic {z : Fin 1 → ℝ | ∃ x ∈ U, ∃ h, kozyakinLift (z 0) h x} := by
  convert radical_preimage (x := fun z => pair (z 0)) pair_radical hU using 1
  ext z
  have hd : z ∈ domain ↔ z 0 ∈ Icc (-1) 1 ∧ 2 - 3 * Real.pi * z 0 ^ 3 ≠ 0 := by
    simp only [domain, mem_ofPred_eq, interval_iff, radicand, denom, map_sub, map_one, map_pow,
      map_mul, map_ofNat, eval_C, eval_X]
  constructor
  · rintro ⟨x, hx, h, hL⟩
    have ht := And.intro ((interval_iff _).mpr hL.1) hL.2.1
    have he : x = pair (z 0) := (((kozyakin_lift_fibres.2 _).1 ht h x).mp hL).2
    exact ⟨hd.mpr ht, he ▸ hx⟩
  · rintro ⟨hz, hu⟩
    exact ⟨pair (z 0), hu, _, ((kozyakin_lift_fibres.2 _).1 (hd.mp hz) _ _).mpr ⟨rfl, rfl⟩⟩

/-- Forgetting the square-root coordinate in Kozyakin's lift gives the following tests on
`t` and the eight matrix entries, including the two endpoints. For any semialgebraic set of
ordered matrix pairs, the parameters admitting a pair in that set form a semialgebraic set. -/
public theorem kozyakin_parameter_preimage :
    let d := fun t : ℝ => 2 - 3 * Real.pi * t ^ 3
    let u := fun t : ℝ => 1 - t ^ 4
    let G := fun t x => ∃ h, kozyakinLift t h x
    (∀ t x, G t x ↔ 0 ≤ 1 - t ^ 2 ∧ d t ≠ 0 ∧ 0 ≤ x 4 ∧ x 4 ^ 2 = (u t) ^ 2 * (1 - t ^ 2) ∧
      x 7 = x 4 ∧ x 6 = u t * t ∧ x 5 = -u t * t ∧ d t * x 0 = 2 * x 4 ∧
      d t * x 1 = -2 * u t * t ∧ x 2 = 0 ∧ x 3 = 0) ∧
    ∀ U : Set (Fin 8 → ℝ), IsSemialgebraic U →
      IsSemialgebraic {z : Fin 1 → ℝ | ∃ x ∈ U, G (z 0) x} := by
  intro d u G
  refine ⟨fun t x => ?_, parameter_semi⟩
  have hu (hv : 0 ≤ 1 - t ^ 2) : 0 ≤ u t := by
    change 0 ≤ 1 - t ^ 4
    rw [sub_nonneg, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_le_one_iff₀ (sq_nonneg _)]
    exact sub_nonneg.mp hv
  constructor
  · rintro ⟨h, hv, hd, hh, hh2, h0, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨hv, hd, h4.symm ▸ mul_nonneg (hu hv) hh, ?_, h7.trans h4.symm, h6, h5, ?_, h1,
      (mul_eq_zero_iff_left hd).mp h2, (mul_eq_zero_iff_left hd).mp h3⟩
    · rw [h4, mul_pow, hh2]
    · rw [h0, h4, mul_assoc]
  · rintro ⟨hv, hd, hx, hx2, h7, h6, h5, h0, h1, h2, h3⟩
    have h4 : x 4 = u t * Real.sqrt (1 - t ^ 2) := by
      apply (sq_eq_sq₀ hx (mul_nonneg (hu hv) (Real.sqrt_nonneg _))).mp
      rw [hx2, mul_pow, Real.sq_sqrt hv]
    exact ⟨_, hv, hd, Real.sqrt_nonneg _, Real.sq_sqrt hv,
      h0.trans (by rw [h4, mul_assoc]), h1, by rw [h2, mul_zero], by rw [h3, mul_zero],
      h4, h5, h6, h7.trans h4⟩

end MathlibExt
