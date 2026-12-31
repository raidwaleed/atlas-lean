/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.DirichletCharacter.Basic
import MathlibExt.NumberTheory.LSeries.Burgess.BurgessCentral
import MathlibExt.NumberTheory.DivisorCountRpow

/-!
# Burgess's bound for every nonprincipal character

`DirichletCharacter.eventually_burgess` bounds sums of a primitive character. A nonprincipal
character `χ` modulo `q` agrees with its primitive character `χ*` at the integers prime to `q`
and vanishes elsewhere, so Möbius inversion over the divisors `e` of `q` writes a sum of `χ`
over `(a, b]` as a combination of sums of `χ*` over the intervals `(a / e, b / e]`. Each of
these is bounded by Burgess's estimate when the conductor is large and by the Pólya–Vinogradov
estimate when it is small; the number of divisors of `q` is absorbed into `q ^ ε`.
-/

open Filter Finset ArithmeticFunction

namespace DirichletCharacter

/- A sum over the interval `(u, v]` of natural numbers as a sum over `range (v - u)`. -/
private lemma sum_Ioc_eq_sum_range {r : ℕ} (ψ : DirichletCharacter ℂ r) (u v : ℕ) :
    ∑ j ∈ Ioc u v, ψ j = ∑ i ∈ range (v - u), ψ (((u + 1 : ℕ) : ZMod r) + i) := by
  rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_add_right]
  refine sum_congr rfl fun i _ ↦ ?_
  congr 1
  push_cast
  ring

/- Burgess's bound for large conductors and the Pólya–Vinogradov bound for small ones: sums
of a nontrivial primitive character of level `r ≤ q` over intervals `(u, v]`. -/
private lemma exists_primitive_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (q r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r), ψ.IsPrimitive →
      ψ ≠ 1 → r ≤ q → ∀ u v : ℕ,
        ‖∑ j ∈ Ioc u v, ψ j‖ ≤ max (2 * (q : ℝ) ^ (3 / 16 + δ)) C₀ * Real.sqrt (v - u : ℕ) := by
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (eventually_burgess hδ)
  have hlog : 0 ≤ 1 + Real.log Q₀ := by linarith [Real.log_natCast_nonneg Q₀]
  refine ⟨Real.sqrt Q₀ * (1 + Real.log Q₀), mul_nonneg (Real.sqrt_nonneg _) hlog, ?_⟩
  intro q r _ ψ hψ hne hrq u v
  rw [sum_Ioc_eq_sum_range]
  rcases Nat.eq_zero_or_pos (v - u) with h0 | hpos
  · simp [h0]
  have hH : (1 : ℝ) ≤ Real.sqrt (v - u : ℕ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hpos
  by_cases hr : Q₀ ≤ r
  · refine (hQ₀ r hr ψ hψ (v - u) _).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply le_max_of_le_left
    have hrq' : (r : ℝ) ≤ q := by exact_mod_cast hrq
    gcongr
  · refine (hψ.norm_interval_le hne _ _).trans ?_
    have hr0 : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
    have hrQ : (r : ℝ) ≤ Q₀ := by exact_mod_cast (not_le.mp hr).le
    calc Real.sqrt r * (1 + Real.log r) ≤ Real.sqrt Q₀ * (1 + Real.log Q₀) := by
          have hsq : Real.sqrt r ≤ Real.sqrt Q₀ := Real.sqrt_le_sqrt hrQ
          have hlr : 1 + Real.log r ≤ 1 + Real.log Q₀ := by
            linarith [Real.log_le_log hr0 hrQ]
          have hl0 : 0 ≤ 1 + Real.log r := by linarith [Real.log_natCast_nonneg r]
          exact mul_le_mul hsq hlr hl0 (Real.sqrt_nonneg _)
      _ ≤ max (2 * (q : ℝ) ^ (3 / 16 + δ)) (Real.sqrt Q₀ * (1 + Real.log Q₀)) := le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_right (le_max_of_le_right
          (mul_nonneg (Real.sqrt_nonneg _) hlog)) hH

/- The Möbius sum over the divisors of `g`. -/
private lemma sum_divisors_moebius (g : ℕ) :
    ∑ e ∈ g.divisors, (moebius e : ℂ) = if g = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f g) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply] at h
  rw [show (∑ e ∈ g.divisors, (moebius e : ℂ)) = ((∑ e ∈ g.divisors, moebius e : ℤ) : ℂ) by
    push_cast; rfl, h]
  split_ifs with hg
  · subst hg
    simp
  · simp [ArithmeticFunction.one_apply_ne hg]

/- The multiples of `e > 0` in `(a, b]` are the numbers `e j` with `j ∈ (a / e, b / e]`. -/
private lemma filter_dvd_Ioc_eq_image {e : ℕ} (he : 0 < e) (a b : ℕ) :
    (Ioc a b).filter (e ∣ ·) = (Ioc (a / e) (b / e)).image (e * ·) := by
  ext m
  simp only [mem_filter, mem_Ioc, mem_image]
  constructor
  · rintro ⟨⟨ham, hmb⟩, j, rfl⟩
    refine ⟨j, ⟨?_, ?_⟩, rfl⟩
    · rw [Nat.div_lt_iff_lt_mul he, mul_comm]
      exact ham
    · rw [Nat.le_div_iff_mul_le he, mul_comm]
      exact hmb
  · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, dvd_mul_right e j⟩
    · rw [Nat.div_lt_iff_lt_mul he, mul_comm] at hj1
      exact hj1
    · rw [Nat.le_div_iff_mul_le he, mul_comm] at hj2
      exact hj2

/-- **Burgess's bound for every nonprincipal character.** For every positive `ε` and all
sufficiently large levels `q`, every complex Dirichlet character `χ ≠ 1` modulo `q`, primitive
or not, satisfies `‖∑_{a < m ≤ b} χ m‖ ≤ q ^ (3/16 + ε) * √(b - a)` for all natural numbers `a`
and `b` (for `b ≤ a` both sides are `0`). -/
public theorem eventually_norm_sum_Ioc_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ a b : ℕ, ‖∑ m ∈ Ioc a b, χ m‖ ≤ (q : ℝ) ^ (3 / 16 + ε) * Real.sqrt ((b : ℝ) - a) := by
  set δ := ε / 3 with hδ_def
  have hδ : 0 < δ := by positivity
  obtain ⟨C₀, hC₀, hprim⟩ := exists_primitive_bound hδ
  obtain ⟨C, hC, hdiv⟩ := MetaMathlibExt.exists_card_divisors_le_mul_rpow hδ
  have ht : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (max (2 * C) (max (C * C₀) 1))] with q hq
  intro _ χ hχ a b
  rcases lt_or_ge b a with hba | hab
  · rw [Ioc_eq_empty (by omega), sum_empty, norm_zero]
    positivity
  rw [show ((b : ℝ) - a) = ((b - a : ℕ) : ℝ) by push_cast [hab]; ring]
  -- the primitive character `ψ` of `χ`
  set ψ := χ.primitiveCharacter with hψ_def
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hψ : ψ.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hψ1 : ψ ≠ 1 := by
    intro h
    have h1 : χ.conductor = 1 := by
      have := (isPrimitive_def ψ).mp hψ
      rw [h, conductor_one] at this
      exact this.symm
    exact hχ ((eq_one_iff_conductor_eq_one (χ := χ)).mpr h1)
  have hrq : χ.conductor ≤ q := Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  -- Möbius inversion over the divisors of `q`
  have hpoint (m : ℕ) : χ m = ∑ e ∈ q.divisors, if e ∣ m then (moebius e : ℂ) * ψ m else 0 := by
    rw [← sum_filter, ← sum_mul]
    have hfilt : q.divisors.filter (· ∣ m) = (m.gcd q).divisors := by
      ext e
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨heq, hq0⟩, hem⟩
        exact ⟨⟨hem, heq⟩, Nat.gcd_ne_zero_right hq0⟩
      · rintro ⟨⟨hem, heq⟩, -⟩
        exact ⟨⟨heq, NeZero.ne q⟩, hem⟩
    rw [hfilt, sum_divisors_moebius]
    by_cases hc : m.Coprime q
    · simp only [hc, ↓reduceIte, one_mul]
      have := χ.primitiveCharacter_apply_of_isCoprime (a := (m : ℤ))
        (Nat.isCoprime_iff_coprime.mpr hc)
      simpa using this.symm
    · simp only [hc, ↓reduceIte, zero_mul]
      exact MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])
  have hdecomp : ∑ m ∈ Ioc a b, χ m =
      ∑ e ∈ q.divisors, (moebius e : ℂ) * (ψ e * ∑ j ∈ Ioc (a / e) (b / e), ψ j) := by
    simp_rw [hpoint]
    rw [sum_comm]
    refine sum_congr rfl fun e he ↦ ?_
    have he0 : 0 < e := Nat.pos_of_mem_divisors he
    rw [← sum_filter, filter_dvd_Ioc_eq_image he0,
      sum_image (fun x _ y _ h ↦ Nat.eq_of_mul_eq_mul_left he0 h), mul_sum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    push_cast
    rw [map_mul]
  -- each inner sum is short
  have hlen (e : ℕ) (he : 0 < e) : b / e - a / e ≤ b - a := by
    have h1 := card_le_card (filter_subset (e ∣ ·) (Ioc a b))
    rw [filter_dvd_Ioc_eq_image he, card_image_of_injective _ (mul_right_injective₀ he.ne'),
      Nat.card_Ioc, Nat.card_Ioc] at h1
    exact h1
  set K := max (2 * (q : ℝ) ^ (3 / 16 + δ)) C₀ with hK_def
  have hinner (e : ℕ) (he : e ∈ q.divisors) :
      ‖(moebius e : ℂ) * (ψ e * ∑ j ∈ Ioc (a / e) (b / e), ψ j)‖ ≤ K * Real.sqrt (b - a : ℕ) := by
    have he0 := Nat.pos_of_mem_divisors he
    rw [norm_mul, norm_mul]
    have hμ : ‖(moebius e : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast abs_moebius_le_one
    have hψe : ‖ψ e‖ ≤ 1 := ψ.norm_le_one _
    have hs := hprim q χ.conductor ψ hψ hψ1 hrq (a / e) (b / e)
    have hsq : Real.sqrt (b / e - a / e : ℕ) ≤ Real.sqrt (b - a : ℕ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hlen e he0)
    have hK0 : 0 ≤ K := le_max_of_le_right hC₀
    calc ‖(moebius e : ℂ)‖ * (‖ψ e‖ * ‖∑ j ∈ Ioc (a / e) (b / e), ψ j‖)
        ≤ 1 * (1 * (K * Real.sqrt (b / e - a / e : ℕ))) := by gcongr
      _ ≤ K * Real.sqrt (b - a : ℕ) := by
        rw [one_mul, one_mul]
        gcongr
  rw [hdecomp]
  refine (norm_sum_le _ _).trans ((sum_le_sum hinner).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  -- `τ(q) K ≤ q ^ (3/16 + ε)`
  have hτ : (q.divisors.card : ℝ) ≤ C * (q : ℝ) ^ δ := hdiv q
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le
  have hqδ : 0 < (q : ℝ) ^ δ := by positivity
  have hfinal : (q.divisors.card : ℝ) * K ≤ (q : ℝ) ^ (3 / 16 + ε) := by
    have hsplit :
        (q : ℝ) ^ (3 / 16 + ε) = (q : ℝ) ^ δ * ((q : ℝ) ^ δ * (q : ℝ) ^ (3 / 16 + δ)) := by
      rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
      congr 1
      rw [hδ_def]
      ring
    have hK0 : 0 ≤ K := le_max_of_le_right hC₀
    calc (q.divisors.card : ℝ) * K ≤ C * (q : ℝ) ^ δ * K := by gcongr
      _ ≤ (q : ℝ) ^ (3 / 16 + ε) := by
        rw [hsplit, hK_def]
        have h2C : 2 * C ≤ (q : ℝ) ^ δ := le_trans (le_max_left _ _) hq
        have hCC : C * C₀ ≤ (q : ℝ) ^ δ :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq
        have hone : 1 ≤ (q : ℝ) ^ (3 / 16 + δ) := Real.one_le_rpow hq1 (by positivity)
        rcases le_total (2 * (q : ℝ) ^ (3 / 16 + δ)) C₀ with hm | hm
        · rw [max_eq_right hm]
          calc C * (q : ℝ) ^ δ * C₀ = (q : ℝ) ^ δ * (C * C₀) := by ring
            _ ≤ (q : ℝ) ^ δ * ((q : ℝ) ^ δ * (q : ℝ) ^ (3 / 16 + δ)) :=
              mul_le_mul_of_nonneg_left (hCC.trans (le_mul_of_one_le_right hqδ.le hone)) hqδ.le
        · rw [max_eq_left hm]
          calc C * (q : ℝ) ^ δ * (2 * (q : ℝ) ^ (3 / 16 + δ))
              = (q : ℝ) ^ δ * ((2 * C) * (q : ℝ) ^ (3 / 16 + δ)) := by ring
            _ ≤ (q : ℝ) ^ δ * ((q : ℝ) ^ δ * (q : ℝ) ^ (3 / 16 + δ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2C (by positivity)) hqδ.le
  calc (q.divisors.card : ℝ) * (K * Real.sqrt (b - a : ℕ))
      = ((q.divisors.card : ℝ) * K) * Real.sqrt (b - a : ℕ) := by ring
    _ ≤ (q : ℝ) ^ (3 / 16 + ε) * Real.sqrt (b - a : ℕ) := by gcongr

end DirichletCharacter
