/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.Blocks
import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.LargeValuesCount

/-!
# Twelfth moment of a short block from its large values

Sample the block at one point of largest modulus on each unit interval. Split the samples by the
parity of the interval, so that each class is `1`-separated, and count, for each `j`, the samples
at least `2^j`. For `ε > 0`, `M ≥ 1` and `16 M² ≤ U`, the large values count `card_large_le` (at
`δ = ε/2`) bounds each count by a constant times
`U^(ε/2) (M^(8/7) 2^(-4j) + U M^(-4/7) 2^(-12j))`. Given `V > 0` bounding the modulus of the
block on `[U/2 - 1, U + 1]`, only levels with `2^j ≤ min(V, 4M)` are nonempty, and `j` runs up to
`J₀ + 1`, where `2^J₀ ≤ U < 2^(J₀+1)`.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

open Finset Complex
open MathlibExt.NumberTheory.DirichletPolynomial.LargeValues (Separated)

private lemma continuous_block_norm (M : ℝ) : Continuous fun t => ‖block (5 / 7) M t‖ := by
  have : Continuous (block (5 / 7) M) := by unfold block; fun_prop
  exact this.norm

/- Layer-cake bound for a twelfth power. -/
private lemma pow12_le_layers {x : ℝ} (hx0 : 0 ≤ x) {J : ℕ} (hxJ : x ≤ 2 ^ J) :
    x ^ 12 ≤ 1 + ∑ j ∈ range (J + 1), if (2 : ℝ) ^ j ≤ x then (2 : ℝ) ^ (12 * (j + 1)) else 0 := by
  have hnn : 0 ≤ ∑ j ∈ range (J + 1), (if (2 : ℝ) ^ j ≤ x then (2 : ℝ) ^ (12 * (j + 1)) else 0) :=
    sum_nonneg fun j _ => by split_ifs <;> positivity
  by_cases h1 : x ≤ 1
  · have : x ^ 12 ≤ 1 := pow_le_one₀ hx0 h1
    linarith
  · push Not at h1
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h1.le (by norm_num : (1 : ℝ) < 2)
    have hnJ : n ≤ J := by
      by_contra hc
      have : (2 : ℝ) ^ (J + 1) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      have : (2 : ℝ) ^ J < 2 ^ (J + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
      linarith
    have hterm : x ^ 12 ≤ (if (2 : ℝ) ^ n ≤ x then (2 : ℝ) ^ (12 * (n + 1)) else 0) := by
      rw [if_pos hn1, pow_mul']
      exact pow_le_pow_left₀ hx0 hn2.le 12
    have hle : (if (2 : ℝ) ^ n ≤ x then (2 : ℝ) ^ (12 * (n + 1)) else 0) ≤
        ∑ j ∈ range (J + 1), (if (2 : ℝ) ^ j ≤ x then (2 : ℝ) ^ (12 * (j + 1)) else 0) :=
      single_le_sum (f := fun j => if (2 : ℝ) ^ j ≤ x then (2 : ℝ) ^ (12 * (j + 1)) else 0)
        (fun j _ => by split_ifs <;> positivity) (mem_range.mpr (by omega))
    linarith

/- For continuous nonnegative `F` and `a ≤ b`, the integral of `F^12` over `[a, b]` is at most the
sum of `F(p_i)^12` over unit cells covering it, when `F(p_i)` bounds `F` on the `i`-th cell. -/
private lemma integral_le_cells {F : ℝ → ℝ} (hFc : Continuous F) (hF0 : ∀ t, 0 ≤ F t)
    {a b : ℝ} (hab : a ≤ b) {k₀ n : ℕ} (hk₀ : (k₀ : ℝ) ≤ a) (hkn : b ≤ (k₀ : ℝ) + n)
    (p : ℕ → ℝ) (hmax : ∀ i, ∀ y ∈ Set.Icc ((k₀ + i : ℕ) : ℝ) ((k₀ + i : ℕ) + 1), F y ≤ F (p i)) :
    ∫ t in a..b, F t ^ 12 ≤ ∑ i ∈ range n, F (p i) ^ 12 := by
  have hint : ∀ x y : ℝ, IntervalIntegrable (fun t => F t ^ 12) MeasureTheory.volume x y :=
    fun x y => (hFc.pow 12).intervalIntegrable x y
  have h1 : ∫ t in a..b, F t ^ 12 ≤ ∫ t in (k₀ : ℝ)..((k₀ + n : ℕ) : ℝ), F t ^ 12 := by
    refine intervalIntegral.integral_mono_interval hk₀ hab (by push_cast; exact hkn)
      (Filter.Eventually.of_forall fun t => by positivity) (hint _ _)
  have h2 : ∫ t in (k₀ : ℝ)..((k₀ + n : ℕ) : ℝ), F t ^ 12 =
      ∑ i ∈ range n, ∫ t in ((k₀ + i : ℕ) : ℝ)..((k₀ + (i + 1) : ℕ) : ℝ), F t ^ 12 := by
    have := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun i : ℕ => ((k₀ + i : ℕ) : ℝ)) (f := fun t => F t ^ 12)
      (μ := MeasureTheory.volume) (n := n) (fun k _ => hint _ _)
    simp only [add_zero] at this
    rw [← this]
  have h3 : ∀ i ∈ range n, ∫ t in ((k₀ + i : ℕ) : ℝ)..((k₀ + (i + 1) : ℕ) : ℝ), F t ^ 12 ≤
      F (p i) ^ 12 := by
    intro i _
    have hle : ((k₀ + i : ℕ) : ℝ) ≤ ((k₀ + (i + 1) : ℕ) : ℝ) := by push_cast; linarith
    have h := intervalIntegral.integral_mono_on hle (hint _ _) intervalIntegrable_const
      (fun t ht => pow_le_pow_left₀ (hF0 t) (hmax i t (by
        refine ⟨ht.1, ?_⟩; have := ht.2; push_cast at this ⊢; linarith)) 12)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    have e : ((k₀ + (i + 1) : ℕ) : ℝ) - ((k₀ + i : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [e, one_mul] at h
    exact h
  rw [h2] at h1
  exact h1.trans (sum_le_sum h3)

/- For one chosen point `p_i` in each unit cell, the points of one parity class with
`F(p_i) ≥ W` are `1`-separated, and their number is the number of such indices. -/
private lemma card_parity_le {F : ℝ → ℝ} {k₀ n : ℕ} (p : ℕ → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc ((k₀ + i : ℕ) : ℝ) ((k₀ + i : ℕ) + 1)) (c : ℕ) (Wl : ℝ) :
    let S := (((range n).filter fun i => Wl ≤ F (p i)).filter fun i => i % 2 = c).image p
    Separated S 1 ∧ S.card = (((range n).filter fun i => Wl ≤ F (p i)).filter
      fun i => i % 2 = c).card := by
  intro S
  have key : ∀ i ∈ ((range n).filter fun i => Wl ≤ F (p i)).filter (fun i => i % 2 = c),
      ∀ j ∈ ((range n).filter fun i => Wl ≤ F (p i)).filter (fun i => i % 2 = c),
      i ≠ j → 1 ≤ |p i - p j| := by
    intro i hi j hj hij
    have hi2 := (mem_filter.mp hi).2
    have hj2 := (mem_filter.mp hj).2
    have hpi := hp i
    have hpj := hp j
    push_cast at hpi hpj
    rcases lt_or_gt_of_ne hij with h | h
    · have h2 : i + 2 ≤ j := by omega
      have h2' : (i : ℝ) + 2 ≤ j := by exact_mod_cast h2
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hpi.2, hpj.1])]
      linarith [hpi.2, hpj.1]
    · have h2 : j + 2 ≤ i := by omega
      have h2' : (j : ℝ) + 2 ≤ i := by exact_mod_cast h2
      rw [abs_of_nonneg (by linarith [hpj.2, hpi.1])]
      linarith [hpj.2, hpi.1]
  constructor
  · intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact key i hi j hj (fun h => hxy (by rw [h]))
  · refine card_image_of_injOn fun i hi j hj hij => ?_
    by_contra hc
    have := key i hi j hj hc
    rw [hij, sub_self, abs_zero] at this
    linarith

/- Large values bound for the twelfth moment of a short block on `[U/2, U]`, for `ε > 0`, `U ≥ 2`,
`M ≥ 1` and `16 M^2 ≤ U`, given `V > 0` bounding the block on `[U/2 - 1, U + 1]`. -/
public theorem integral_block_pow_twelve_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ {U : ℝ}, 2 ≤ U → ∀ {M : ℝ}, 1 ≤ M → 16 * M ^ 2 ≤ U → ∀ {V : ℝ}, 0 < V →
      (∀ t ∈ Set.Icc (U / 2 - 1) (U + 1), ‖block (5 / 7) M t‖ ≤ V) →
      ∫ t in U / 2..U, ‖block (5 / 7) M t‖ ^ 12 ≤
        C * U ^ ε * (U + M ^ (8 / 7 : ℝ) * V ^ 8) := by
  obtain ⟨Cc, hCc, hcount⟩ := card_large_le (show 0 < ε / 2 by positivity)
  set Cj : ℝ := 4 / ε + 2 with hCj
  refine ⟨1 + Cj * (2 ^ 13 * Cc), fun {U} hU {M} hM hUM {V} hV hbound => ?_⟩
  have hU16 : 16 ≤ U := by nlinarith
  have hUpos : 0 < U := by linarith
  set F : ℝ → ℝ := fun t => ‖block (5 / 7) M t‖ with hF
  have hFc : Continuous F := continuous_block_norm M
  have hF0 : ∀ t, 0 ≤ F t := fun t => norm_nonneg _
  have hcell : ∀ k : ℕ, ∃ x ∈ Set.Icc (k : ℝ) (k + 1),
      ∀ y ∈ Set.Icc (k : ℝ) (k + 1), F y ≤ F x := by
    intro k
    obtain ⟨x, hx, hmx⟩ := (isCompact_Icc (a := (k : ℝ)) (b := k + 1)).exists_isMaxOn
      (Set.nonempty_Icc.mpr (by linarith)) hFc.continuousOn
    exact ⟨x, hx, fun y hy => hmx hy⟩
  choose tk htk hmx using hcell
  set k₀ : ℕ := ⌊U / 2⌋₊ with hk₀def
  set n : ℕ := ⌊U⌋₊ + 1 - k₀ with hndef
  have hk₀ : (k₀ : ℝ) ≤ U / 2 := Nat.floor_le (by positivity)
  have hk₀' : U / 2 - 1 < k₀ := by have := Nat.lt_floor_add_one (U / 2); linarith
  have hk₀n : k₀ + n = ⌊U⌋₊ + 1 := by
    have : k₀ ≤ ⌊U⌋₊ := Nat.floor_le_floor (by linarith)
    omega
  have hkn_eq : (k₀ : ℝ) + n = ⌊U⌋₊ + 1 := by exact_mod_cast hk₀n
  have hkn : U ≤ (k₀ : ℝ) + n := by have := Nat.lt_floor_add_one U; linarith
  have hkn' : (k₀ : ℝ) + n ≤ U + 1 := by have := Nat.floor_le hUpos.le; linarith
  set p : ℕ → ℝ := fun i => tk (k₀ + i) with hpdef
  have hp : ∀ i, p i ∈ Set.Icc ((k₀ + i : ℕ) : ℝ) ((k₀ + i : ℕ) + 1) := fun i => htk _
  have hpm : ∀ i, ∀ y ∈ Set.Icc ((k₀ + i : ℕ) : ℝ) ((k₀ + i : ℕ) + 1), F y ≤ F (p i) :=
    fun i => hmx _
  have hint := integral_le_cells hFc hF0 (by linarith : U / 2 ≤ U) hk₀ hkn p hpm
  have hpr : ∀ i ∈ range n, p i ∈ Set.Icc (U / 2 - 1) (U + 1) := by
    intro i hi
    have hi' := mem_range.mp hi
    have h1 := hp i
    push_cast at h1
    have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi'
    constructor <;> linarith [h1.1, h1.2]
  have hpV : ∀ i ∈ range n, F (p i) ≤ V := fun i hi => hbound _ (hpr i hi)
  have h4MU : 4 * M ≤ U := by nlinarith
  obtain ⟨J₀, hJ₀1, hJ₀2⟩ := exists_nat_pow_near (by linarith : (1 : ℝ) ≤ U)
    (by norm_num : (1 : ℝ) < 2)
  have hFJ : ∀ i, F (p i) ≤ 2 ^ (J₀ + 1) := fun i =>
    (norm_block_le_four_mul hM _).trans (h4MU.trans hJ₀2.le)
  -- layer cake and exchange of sums
  set K : ℕ → Finset ℕ := fun j => (range n).filter fun i => (2 : ℝ) ^ j ≤ F (p i) with hK
  have hlayer : ∑ i ∈ range n, F (p i) ^ 12 ≤
      n + ∑ j ∈ range (J₀ + 1 + 1), (2 : ℝ) ^ (12 * (j + 1)) * ((K j).card : ℝ) := by
    refine (sum_le_sum fun i _ => pow12_le_layers (hF0 _) (hFJ i)).trans_eq ?_
    rw [sum_add_distrib, sum_comm]
    congr 1
    · simp
    · refine sum_congr rfl fun j _ => ?_
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  -- each level
  have hUe : 1 ≤ U ^ (ε / 2) := Real.one_le_rpow (by linarith) (by positivity)
  have hM47 : M ^ (-(4 / 7) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM (by norm_num)
  have hlevel : ∀ j, (2 : ℝ) ^ (12 * (j + 1)) * ((K j).card : ℝ) ≤
      2 ^ 13 * Cc * U ^ (ε / 2) * (M ^ (8 / 7 : ℝ) * V ^ 8 + U) := by
    intro j
    have hRHS : 0 ≤ 2 ^ 13 * Cc * U ^ (ε / 2) * (M ^ (8 / 7 : ℝ) * V ^ 8 + U) := by positivity
    rcases (K j).eq_empty_or_nonempty with hE | hNE
    · rw [hE, card_empty, Nat.cast_zero, mul_zero]; exact hRHS
    obtain ⟨i₀, hi₀⟩ := hNE
    have hi₀' := mem_filter.mp hi₀
    have h2V : (2 : ℝ) ^ j ≤ V := hi₀'.2.trans (hpV i₀ hi₀'.1)
    have hWpos : (0 : ℝ) < 2 ^ j := by positivity
    -- parity classes
    have hc : ∀ c : ℕ, (((K j).filter fun i => i % 2 = c).card : ℝ) ≤
        Cc * U ^ (ε / 2) * (M ^ (8 / 7 : ℝ) / ((2 : ℝ) ^ j) ^ 4 +
          U * M ^ (-(4 / 7) : ℝ) / ((2 : ℝ) ^ j) ^ 12) := by
      intro c
      obtain ⟨hsep, hcard⟩ := card_parity_le (F := F) (n := n) p hp c ((2 : ℝ) ^ j)
      rw [← hcard]
      refine hcount hU16 hM hUM hWpos _ ?_ hsep ?_
      · intro t ht
        obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
        have := hpr i (mem_filter.mp (mem_filter.mp hi).1).1
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · intro t ht
        obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
        exact (mem_filter.mp (mem_filter.mp hi).1).2
    have hsplit : ((K j).card : ℝ) = (((K j).filter fun i => i % 2 = 0).card : ℝ) +
        (((K j).filter fun i => i % 2 = 1).card : ℝ) := by
      have h := Finset.card_filter_add_card_filter_not (s := K j) (fun i => i % 2 = 0)
      have h' : (K j).filter (fun i => ¬ i % 2 = 0) = (K j).filter (fun i => i % 2 = 1) :=
        Finset.filter_congr fun i _ => by omega
      rw [h'] at h
      exact_mod_cast h.symm
    have hcard2 : ((K j).card : ℝ) ≤ 2 * (Cc * U ^ (ε / 2) * (M ^ (8 / 7 : ℝ) / ((2 : ℝ) ^ j) ^ 4 +
        U * M ^ (-(4 / 7) : ℝ) / ((2 : ℝ) ^ j) ^ 12)) := by
      rw [hsplit]; linarith [hc 0, hc 1]
    have hp12 : (2 : ℝ) ^ (12 * (j + 1)) = 2 ^ 12 * ((2 : ℝ) ^ j) ^ 12 := by ring
    have hW4 : ((2 : ℝ) ^ j) ^ 12 * (M ^ (8 / 7 : ℝ) / ((2 : ℝ) ^ j) ^ 4) =
        M ^ (8 / 7 : ℝ) * ((2 : ℝ) ^ j) ^ 8 := by field_simp
    have hW12 : ((2 : ℝ) ^ j) ^ 12 * (U * M ^ (-(4 / 7) : ℝ) / ((2 : ℝ) ^ j) ^ 12) =
        U * M ^ (-(4 / 7) : ℝ) := by field_simp
    have hV8 : ((2 : ℝ) ^ j) ^ 8 ≤ V ^ 8 := pow_le_pow_left₀ hWpos.le h2V 8
    calc (2 : ℝ) ^ (12 * (j + 1)) * ((K j).card : ℝ)
        ≤ (2 : ℝ) ^ (12 * (j + 1)) * (2 * (Cc * U ^ (ε / 2) * (M ^ (8 / 7 : ℝ) /
            ((2 : ℝ) ^ j) ^ 4 + U * M ^ (-(4 / 7) : ℝ) / ((2 : ℝ) ^ j) ^ 12))) :=
          mul_le_mul_of_nonneg_left hcard2 (by positivity)
      _ = 2 ^ 13 * Cc * U ^ (ε / 2) * (((2 : ℝ) ^ j) ^ 12 * (M ^ (8 / 7 : ℝ) /
            ((2 : ℝ) ^ j) ^ 4) + ((2 : ℝ) ^ j) ^ 12 * (U * M ^ (-(4 / 7) : ℝ) /
            ((2 : ℝ) ^ j) ^ 12)) := by rw [hp12]; ring
      _ = 2 ^ 13 * Cc * U ^ (ε / 2) * (M ^ (8 / 7 : ℝ) * ((2 : ℝ) ^ j) ^ 8 +
            U * M ^ (-(4 / 7) : ℝ)) := by rw [hW4, hW12]
      _ ≤ 2 ^ 13 * Cc * U ^ (ε / 2) * (M ^ (8 / 7 : ℝ) * V ^ 8 + U) := by
          gcongr
          · exact mul_le_of_le_one_right hUpos.le hM47
  -- the number of levels
  have hJ : ((J₀ + 1 + 1 : ℕ) : ℝ) ≤ Cj * U ^ (ε / 2) := by
    have h2 : 1 / 2 ≤ Real.log 2 := by
      convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1
      norm_num
    have he := Real.log_le_log (by positivity) hJ₀1
    rw [Real.log_pow] at he
    have hlog := Real.log_le_rpow_div hUpos.le (show 0 < ε / 2 by positivity)
    have hJ0 : (J₀ : ℝ) ≤ 2 * Real.log U := by nlinarith
    push_cast
    rw [hCj]
    have : (4 / ε) * U ^ (ε / 2) = 2 * (U ^ (ε / 2) / (ε / 2)) := by field_simp; ring
    nlinarith
  have hsum : ∑ j ∈ range (J₀ + 1 + 1), (2 : ℝ) ^ (12 * (j + 1)) * ((K j).card : ℝ) ≤
      Cj * U ^ (ε / 2) * (2 ^ 13 * Cc * U ^ (ε / 2) * (M ^ (8 / 7 : ℝ) * V ^ 8 + U)) := by
    refine (sum_le_sum fun j _ => hlevel j).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hJ (by positivity)
  have hn : (n : ℝ) ≤ U := by
    have : (n : ℝ) = ⌊U⌋₊ + 1 - k₀ := by linarith
    have h1 := Nat.floor_le hUpos.le
    linarith
  have hUε : U ^ (ε / 2) * U ^ (ε / 2) = U ^ ε := by rw [← Real.rpow_add hUpos]; ring_nf
  have hUε1 : 1 ≤ U ^ ε := Real.one_le_rpow (by linarith) hε.le
  have hX : 0 ≤ M ^ (8 / 7 : ℝ) * V ^ 8 := by positivity
  calc ∫ t in U / 2..U, ‖block (5 / 7) M t‖ ^ 12 = ∫ t in U / 2..U, F t ^ 12 := rfl
    _ ≤ ∑ i ∈ range n, F (p i) ^ 12 := hint
    _ ≤ n + ∑ j ∈ range (J₀ + 1 + 1), (2 : ℝ) ^ (12 * (j + 1)) * ((K j).card : ℝ) := hlayer
    _ ≤ U + Cj * U ^ (ε / 2) * (2 ^ 13 * Cc * U ^ (ε / 2) * (M ^ (8 / 7 : ℝ) * V ^ 8 + U)) :=
        add_le_add hn hsum
    _ = U + Cj * (2 ^ 13 * Cc) * (U ^ (ε / 2) * U ^ (ε / 2)) * (M ^ (8 / 7 : ℝ) * V ^ 8 + U) := by
        ring
    _ = U + Cj * (2 ^ 13 * Cc) * U ^ ε * (M ^ (8 / 7 : ℝ) * V ^ 8 + U) := by rw [hUε]
    _ ≤ (1 + Cj * (2 ^ 13 * Cc)) * U ^ ε * (U + M ^ (8 / 7 : ℝ) * V ^ 8) := by
        have hCj0 : 0 ≤ Cj * (2 ^ 13 * Cc) := by positivity
        have h1 : U ≤ U ^ ε * (U + M ^ (8 / 7 : ℝ) * V ^ 8) := by nlinarith
        nlinarith

end MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal
