/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallPhase
public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallSplitMono
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.GeneralNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset NumberField

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Small

private lemma inverse_gap {u : ℂ} (hu : ‖u‖ = 1) : ‖1 - u⁻¹‖ = ‖1 - u‖ := by
  have h : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  rw [show 1 - u⁻¹ = (u - 1) / u by rw [sub_div, div_self h, one_div], norm_div, hu,
    div_one, norm_sub_rev]

private lemma signed_gap {u : ℂ} (hu : ‖u‖ = 1) (a : ℤ) :
    ‖1 - u ^ a‖ ≤ a.natAbs * ‖1 - u‖ := by
  cases a with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast]
    exact unit_pow_gap hu n
  | negSucc n =>
    rw [zpow_negSucc, Int.natAbs_negSucc, inverse_gap (by rw [norm_pow, hu, one_pow])]
    exact unit_pow_gap hu _

private lemma prod_gap {S : Finset ℕ} (f : ℕ → ℂ) (hf : ∀ i ∈ S, ‖f i‖ = 1) :
    ‖1 - ∏ i ∈ S, f i‖ ≤ ∑ i ∈ S, ‖1 - f i‖ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi,
      show 1 - f i * ∏ j ∈ S, f j = (1 - f i) + f i * (1 - ∏ j ∈ S, f j) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hf i (mem_insert_self _ _), one_mul]
    exact add_le_add le_rfl (ih fun j hj => hf j (mem_insert_of_mem hj))

private lemma phase_error {S : Finset ℕ} {u ω : ℕ → ℂ} {ε : ℝ}
    (hu : ∀ i ∈ S, ‖u i‖ = 1) (hω : ∀ i ∈ S, ‖ω i‖ = 1 ∧ ‖u i - ω i‖ ≤ ε)
    (a : ℕ → ℤ) (hprod : ∏ i ∈ S, ω i ^ a i = 1) :
    ‖1 - ∏ i ∈ S, u i ^ a i‖ ≤ ((∑ i ∈ S, (a i).natAbs : ℕ) : ℝ) * ε := by
  let v i := u i / ω i
  have hv (i) (hi : i ∈ S) : ‖v i‖ = 1 := by rw [show v i = _ from rfl, norm_div,
    hu i hi, (hω i hi).1, div_one]
  have hprod' : ∏ i ∈ S, v i ^ a i = ∏ i ∈ S, u i ^ a i := by
    simp only [v, div_zpow, prod_div_distrib, hprod, div_one]
  rw [← hprod', Nat.cast_sum, sum_mul]
  refine (prod_gap (fun i => v i ^ a i) fun i hi => ?_).trans (sum_le_sum fun i hi => ?_)
  · rw [norm_zpow, hv i hi, one_zpow]
  · have hn := (hω i hi).1
    have hnz : ω i ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
    refine (signed_gap (hv i hi) _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold v
    rw [show 1 - u i / ω i = (ω i - u i) / ω i by rw [sub_div, div_self hnz],
      norm_div, hn, div_one, norm_sub_rev]
    exact (hω i hi).2

variable {r X W c l : ℕ} {L : Type*} [Field L]

private lemma phase_at (hr : r.Prime) (hx : 256 ≤ X) (hl : 0 < l) {ζ : L}
    (hz : IsPrimitiveRoot ζ r) (φ : L →+* ℂ) {i : ℕ} {v : L}
    (hv : v ^ l = ((X : L) - ζ ^ i) / ((X : L) - (ζ ^ i)⁻¹)) :
    ‖φ v‖ = 1 ∧ ∃ w : ℂ, w ^ l = 1 ∧ ‖φ v - w‖ ≤ 21 / (10 * (l : ℝ) * X) := by
  have h1 : ‖φ ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (by rw [← map_pow, hz.pow_eq_one, map_one]) hr.ne_zero
  apply close_root (z := φ (ζ ^ i)) hx hl (by rw [map_pow, norm_pow, h1, one_pow])
  rw [← map_pow, hv, map_div₀, map_sub, map_sub, map_natCast, map_inv₀]

variable [NumberField L] [IsCyclotomicExtension {r} ℚ L] {ζ : L}

public theorem pack_of_relation (hr : r.Prime) (hr5 : 5 ≤ r) (hx : 256 ≤ X) (hw : 1 ≤ W)
    (hc : c = 1 ∨ c = r) (hl : l.Prime) (hl3 : 3 ≤ l)
    (he : (X ^ r - 1) / (X - 1) = c * W ^ l) (hz : IsPrimitiveRoot ζ r) (φ : L →+* ℂ)
    (U : ℕ → L) (hU : ∀ i ∈ Icc 1 (r / 2), U i ^ l = ((X : L) - ζ ^ i) / ((X : L) - (ζ ^ i)⁻¹))
    (s : ℕ) (ω : ℕ → ℂ) (hω : ∀ i ∈ Icc 1 (r / 2), ω i ^ l = 1 ∧
      ‖φ (U i) - ω i‖ ≤ 21 / (10 * (l : ℝ) * X)) (a : ℕ → ℤ)
    (ha : ∃ i ∈ Icc 1 (r / 2), a i ≠ 0) (hweight : ∑ i ∈ Icc 1 (r / 2), (a i).natAbs ≤ 2 * s)
    (hprod : ∏ i ∈ Icc 1 (r / 2), ω i ^ a i = 1) :
    1 ≤ (W : ℝ) ^ (2 * s) * (42 * s / (10 * (l : ℝ) * X)) ^ 2 * 2 ^ (r - 3) ∧
    (c = 1 → (r : ℝ) ≤ (W : ℝ) ^ (2 * s) * (42 * s / (10 * (l : ℝ) * X)) ^ 2 * 2 ^ (r - 3)) := by
  let T := Icc 1 (r / 2)
  let k := ∑ i ∈ T, (a i).natAbs
  let H := 1 - ∏ i ∈ T, U i ^ a i
  have hs (i) (hi : i ∈ T) : 0 < i ∧ 2 * i < r := by
    have ho := hr.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := ho
    obtain ⟨_, _⟩ := mem_Icc.mp hi
    omega
  have hunit (ψ : L →+* ℂ) (i) (hi : i ∈ T) : ‖ψ (U i)‖ = 1 :=
    (phase_at hr hx hl.pos hz ψ (hU i hi)).1
  have hfar (ψ : L →+* ℂ) : ‖ψ H‖ ≤ 2 := by
    simp only [H, map_sub, map_one, map_prod, map_zpow₀]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_prod, prod_eq_one (fun i hi => by rw [norm_zpow, hunit ψ i hi,
      one_zpow]), one_add_one_eq_two]
  have hnear : ‖φ H‖ ≤ 42 * s / (10 * (l : ℝ) * X) := by
    simp only [H, map_sub, map_one, map_prod, map_zpow₀]
    have hphase (i) (hi : i ∈ T) : ‖ω i‖ = 1 ∧ ‖φ (U i) - ω i‖ ≤ 21 / (10 * (l : ℝ) * X) :=
      ⟨Complex.norm_eq_one_of_pow_eq_one (hω i hi).1 hl.ne_zero, (hω i hi).2⟩
    refine (phase_error (u := fun i => φ (U i)) (ω := ω) (hunit φ) hphase a hprod).trans ?_
    have hk : (k : ℝ) ≤ 2 * s := by exact_mod_cast hweight
    exact (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 21 / (10 * (l : ℝ) * X))).trans_eq
      (by ring)
  have hupper : (((W : ℚ) ^ k * |Algebra.norm ℚ H| : ℚ) : ℝ) ≤
      (W : ℝ) ^ (2 * s) * (42 * s / (10 * (l : ℝ) * X)) ^ 2 * 2 ^ (r - 3) := by
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, ← InfinitePlace.prod_eq_abs_norm,
      mul_assoc ((W : ℝ) ^ (2 * s))]
    refine mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast hw) hweight) ?_ ?_ (by positivity)
    · exact (cyclotomic_prod_le hr5 L φ H hfar).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnear 2) (by positivity))
    · rw [InfinitePlace.prod_eq_abs_norm]
      positivity
  have hlow := split_mono_bound_twist hr hr5 (by omega) hc hl he L hz T hs 0 0 U
    (fun i hi => by simpa using hU i hi) a ha
  simp only [pow_zero, one_mul] at hlow
  change 1 ≤ (W : ℚ) ^ k * |Algebra.norm ℚ H| ∧
    (c = 1 → 3 ≤ l → (r : ℚ) ≤ (W : ℚ) ^ k * |Algebra.norm ℚ H|) at hlow
  refine ⟨le_trans ?_ hupper, fun hc1 => le_trans ?_ hupper⟩
  · exact_mod_cast hlow.1
  · exact_mod_cast hlow.2 hc1 hl3

omit [NumberField L] [IsCyclotomicExtension {r} ℚ L] in
public lemma choose_phases (hr : r.Prime) (hx : 256 ≤ X) (hl : 0 < l)
    (hz : IsPrimitiveRoot ζ r) (φ : L →+* ℂ) (U : ℕ → L)
    (hU : ∀ i ∈ Icc 1 (r / 2), U i ^ l = ((X : L) - ζ ^ i) / ((X : L) - (ζ ^ i)⁻¹)) :
    ∃ ω : ℕ → ℂ, ∀ i ∈ Icc 1 (r / 2), ω i ^ l = 1 ∧
      ‖φ (U i) - ω i‖ ≤ 21 / (10 * (l : ℝ) * X) := by
  have h (i) (hi : i ∈ Icc 1 (r / 2)) := (phase_at hr hx hl hz φ (hU i hi)).2
  choose! ω hω using h
  exact ⟨ω, hω⟩

private lemma pair_relation {S : Finset ℕ} {ω : ℕ → ℂ} (hnz : ∀ i ∈ S, ω i ≠ 0)
    (hcol : (∃ i ∈ S, ω i = 1) ∨ (∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ω i = ω j) ∨
      (∃ i ∈ S, ∃ j ∈ S, ω i * ω j = 1)) :
    ∃ a : ℕ → ℤ, (∃ i ∈ S, a i ≠ 0) ∧ (∑ i ∈ S, (a i).natAbs) ≤ 2 ∧
      ∏ i ∈ S, ω i ^ a i = 1 := by
  let e (i k : ℕ) : ℤ := if k = i then 1 else 0
  have weight (i) (hi : i ∈ S) : ∑ k ∈ S, (e i k).natAbs = 1 := by
    rw [sum_eq_single_of_mem i hi]
    · simp [e]
    · intro j _ hj
      simp [e, hj]
  have eval (i) (hi : i ∈ S) : ∏ k ∈ S, ω k ^ e i k = ω i := by
    rw [prod_eq_single_of_mem i hi]
    · simp [e]
    · intro j _ hj
      simp [e, hj]
  rcases hcol with ⟨i, hi, he⟩ | ⟨i, hi, j, hj, hne, he⟩ | ⟨i, hi, j, hj, he⟩
  · exact ⟨e i, ⟨i, hi, by simp [e]⟩, by rw [weight i hi]; decide, (eval i hi).trans he⟩
  · refine ⟨fun k => e i k - e j k, ⟨i, hi, by simp [e, hne]⟩, ?_, ?_⟩
    · exact (sum_le_sum (s := S) fun k _ => Int.natAbs_sub_le (e i k) (e j k)).trans_eq
        (by rw [sum_add_distrib, weight i hi, weight j hj])
    · rw [prod_congr rfl (fun k hk => zpow_sub₀ (hnz k hk) (e i k) (e j k)),
        prod_div_distrib, eval i hi, eval j hj, he, div_self (hnz j hj)]
  · refine ⟨fun k => e i k + e j k, ⟨i, hi, ?_⟩, ?_, ?_⟩
    · by_cases hij : i = j <;> simp [e, hij]
    · exact (sum_le_sum (s := S) fun k _ => Int.natAbs_add_le (e i k) (e j k)).trans_eq
        (by rw [sum_add_distrib, weight i hi, weight j hj])
    · rw [prod_congr rfl (fun k hk => zpow_add₀ (hnz k hk) (e i k) (e j k)),
        prod_mul_distrib, eval i hi, eval j hj, he]

public theorem pack_collision (hr : r.Prime) (hr5 : 5 ≤ r) (hx : 256 ≤ X) (hw : 1 ≤ W)
    (hc : c = 1 ∨ c = r) (hl : l.Prime) (hl3 : 3 ≤ l)
    (he : (X ^ r - 1) / (X - 1) = c * W ^ l) (hz : IsPrimitiveRoot ζ r) (φ : L →+* ℂ)
    (U : ℕ → L) (hU : ∀ i ∈ Icc 1 (r / 2), U i ^ l = ((X : L) - ζ ^ i) / ((X : L) - (ζ ^ i)⁻¹))
    (ω : ℕ → ℂ) (hω : ∀ i ∈ Icc 1 (r / 2), ω i ^ l = 1 ∧
      ‖φ (U i) - ω i‖ ≤ 21 / (10 * (l : ℝ) * X))
    (hcol : (∃ i ∈ Icc 1 (r / 2), ω i = 1) ∨
      (∃ i ∈ Icc 1 (r / 2), ∃ j ∈ Icc 1 (r / 2), i ≠ j ∧ ω i = ω j) ∨
      (∃ i ∈ Icc 1 (r / 2), ∃ j ∈ Icc 1 (r / 2), ω i * ω j = 1)) :
    1 ≤ (W : ℝ) ^ 2 * (42 / (10 * (l : ℝ) * X)) ^ 2 * 2 ^ (r - 3) ∧
    (c = 1 → (r : ℝ) ≤ (W : ℝ) ^ 2 * (42 / (10 * (l : ℝ) * X)) ^ 2 * 2 ^ (r - 3)) := by
  obtain ⟨a, ha, hw', hp⟩ := pair_relation (S := Icc 1 (r / 2)) (ω := ω)
    (fun i hi => norm_ne_zero_iff.mp ((Complex.norm_eq_one_of_pow_eq_one (hω i hi).1
      hl.ne_zero).trans_ne one_ne_zero)) hcol
  simpa using pack_of_relation hr hr5 hx hw hc hl hl3 he hz φ U hU 1 ω hω a ha hw' hp

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Small
