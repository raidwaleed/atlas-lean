/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Removing the divisibility weight at one prime

`log_drift_small`: for `δ > 0` there is `C` with the following property. Let `k`, `P` and `ω > 0`
be natural numbers and let `x` be large depending on them. For every `1`-bounded sequence `a` and
every finite set of primes `p ≤ P` not dividing `k`, with `∑ 1 / p > C`, some `p` in the set
satisfies `|∑_{x / ω < n ≤ x} (p 1_{p ∣ n} - 1) a(n) ā(n + k p) / n| ≤ δ (log ω + 1)`.

This is Tao's entropy decrement in the form of `fluctuation_bound`: for a periodic sequence, the
primes that divide the period and at which the weight matters have bounded harmonic mass. It is
applied to the blocks `n, n + k, n + 2 k, …` of one fixed length, read cyclically from a point where
`p ∣ n` becomes `p ∣ m` for all primes of the set. On average over `n`, one prime is then good for
most blocks.

Helpers of `AIMAnalyticNumberTheoryProblem41Question1.lean` are private there, so this module
imports that file with `import all`.
-/

module

public import MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Phases
import all MathlibExt.NumberTheory.AIMAnalyticNumberTheoryProblem41Question1
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal

open Finset
open MathlibExt.NumberTheory.AIMAnalyticNumberTheoryProblem41Question1Wanted

-- Telescoping of the reciprocal weights.
private lemma sum_inv_sub_inv {a x : ℕ} (h : a ≤ x) :
    ∑ n ∈ Ioc a x, (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) = 1 / ((a : ℝ) + 1) - 1 / ((x : ℝ) + 1) := by
  induction x, h using Nat.le_induction with
  | base => simp
  | succ x h ih =>
    rw [sum_Ioc_succ_top (by omega), ih]
    push_cast
    ring

-- One step of the shift: summation by parts.
private lemma window_shift_one {K : ℝ} {F : ℕ → ℂ} (hF : ∀ n, ‖F n‖ ≤ K) {a x : ℕ}
    (h : a ≤ x) :
    ‖(∑ n ∈ Ioc a x, F (n + 1) / (n : ℂ)) - ∑ n ∈ Ioc a x, F n / (n : ℂ)‖ ≤
      2 * K / ((a : ℝ) + 1) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hF 0)
  have he : (∑ n ∈ Ioc a x, F (n + 1) / (n : ℂ)) - ∑ n ∈ Ioc a x, F n / (n : ℂ) =
      F (x + 1) / ((x + 1 : ℕ) : ℂ) - F (a + 1) / ((a + 1 : ℕ) : ℂ) +
        ∑ n ∈ Ioc a x, F (n + 1) * ((1 / (n : ℝ) - 1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
    induction x, h using Nat.le_induction with
    | base => simp
    | succ x h ih =>
      rw [sum_Ioc_succ_top (by omega), sum_Ioc_succ_top (by omega), sum_Ioc_succ_top (by omega)]
      have h1 : ((x + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero x
      have h2 : ((x + 1 + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (x + 1)
      have h3 : (((1 / ((x + 1 : ℕ) : ℝ) - 1 / (((x + 1 : ℕ) : ℝ) + 1) : ℝ)) : ℂ) =
          1 / ((x + 1 : ℕ) : ℂ) - 1 / ((x + 1 + 1 : ℕ) : ℂ) := by
        push_cast
        ring
      rw [h3, add_sub_add_comm, ih]
      field_simp
      ring
  rw [he]
  have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hx : (0 : ℝ) < (x : ℝ) + 1 := by positivity
  have h1 : ‖F (x + 1) / ((x + 1 : ℕ) : ℂ)‖ ≤ K * (1 / ((x : ℝ) + 1)) := by
    rw [norm_div, Complex.norm_natCast, mul_one_div]
    push_cast
    exact div_le_div_of_nonneg_right (hF _) hx.le
  have h2 : ‖F (a + 1) / ((a + 1 : ℕ) : ℂ)‖ ≤ K * (1 / ((a : ℝ) + 1)) := by
    rw [norm_div, Complex.norm_natCast, mul_one_div]
    push_cast
    exact div_le_div_of_nonneg_right (hF _) ha.le
  have h3 : ‖∑ n ∈ Ioc a x, F (n + 1) * ((1 / (n : ℝ) - 1 / ((n : ℝ) + 1) : ℝ) : ℂ)‖ ≤
      K * (1 / ((a : ℝ) + 1) - 1 / ((x : ℝ) + 1)) := by
    rw [← sum_inv_sub_inv h, mul_sum]
    refine norm_sum_le_of_le _ fun n hn => ?_
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt (mem_Ioc.mp hn).1
    have hpos : 0 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hn (by linarith))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_right (hF _) hpos
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2))
    h3).trans (le_of_eq ?_))
  ring

/- Logarithmic windows are nearly invariant under a shift of the summand. -/
lemma window_shift {K : ℝ} {F : ℕ → ℂ} (hF : ∀ n, ‖F n‖ ≤ K) {a x : ℕ} (h : a ≤ x) (j : ℕ) :
    ‖(∑ n ∈ Ioc a x, F (n + j) / (n : ℂ)) - ∑ n ∈ Ioc a x, F n / (n : ℂ)‖ ≤
      j * (2 * K / ((a : ℝ) + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := window_shift_one (F := fun n => F (n + j)) (fun n => hF _) h
    simp only [show ∀ n : ℕ, n + 1 + j = n + (j + 1) from fun n => by omega] at h1
    refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ n ∈ Ioc a x, F (n + j) / (n : ℂ)) _).trans ?_
    push_cast
    linarith

-- The number of multiples of `p` in a range of length a multiple of `p`.
private lemma sum_range_dvd {p : ℕ} (hp : 0 < p) (y : ℕ) :
    (∑ n ∈ range (p * y), if p ∣ n then (p : ℝ) else 0) = p * y := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have he (j : ℕ) (hj : j ∈ range p) : (if p ∣ p * y + j then (p : ℝ) else 0) =
        if j = 0 then (p : ℝ) else 0 := by
      have hj' := mem_range.mp hj
      by_cases h0 : j = 0
      · simp [h0]
      · rw [ite_eq_right h0, ite_eq_right]
        rw [Nat.dvd_add_right (dvd_mul_right p y)]
        exact fun hd => h0 (Nat.eq_zero_of_dvd_of_lt hd hj')
    rw [sum_congr rfl he, sum_ite_eq' (range p) 0, ite_eq_left (mem_range.mpr hp)]
    push_cast
    ring

-- The drift is at most twice the length.
private lemma drift_le {p x : ℕ} (hp : 0 < p) (hx : p ∣ x) {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖drift x p g‖ ≤ 2 * x := by
  obtain ⟨y, rfl⟩ := hx
  unfold drift
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖∑ n ∈ range (p * y), if p ∣ n then (p : ℂ) * g n else 0‖ ≤ p * y := by
    rw [← sum_range_dvd hp y]
    refine norm_sum_le_of_le _ fun n _ => ?_
    split
    · rw [norm_mul, Complex.norm_natCast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hg n)
    · simp
  have h2 := sum_norm_unit hg (p * y)
  push_cast at h2 ⊢
  linarith

-- The weight `p 1_{p ∣ n} - 1`.
private noncomputable def divWeightSub (p n : ℕ) : ℂ := (if p ∣ n then (p : ℂ) else 0) - 1

private lemma norm_divWeightSub_le {p : ℕ} (hp : 0 < p) (n : ℕ) : ‖divWeightSub p n‖ ≤ p := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  unfold divWeightSub
  split
  · rw [show (p : ℂ) - 1 = ((p - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith
  · simpa using hp'

-- A block of length `x₀` along the progression of step `k`, read cyclically from a point where
-- `p ∣ n` becomes `p ∣ m`, has the weighted sum of its cyclic drift up to the wrapped pairs.
private lemma block_eq_drift {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) {k p x₀ : ℕ} (hp : p.Prime)
    (hpk : ¬ p ∣ k) (hx : p ∣ x₀) (hpx : p ≤ x₀) (n c : ℕ) (hc : p ∣ n + k * c) :
    ‖(∑ m ∈ range x₀, divWeightSub p (n + k * m) * pair a (k * p) (n + k * m)) -
      drift x₀ p (pair (fun m => a (n + k * ((m + c) % x₀))) p)‖ ≤ 2 * (p : ℝ) ^ 2 := by
  have hx₀ : 0 < x₀ := hp.pos.trans_le hpx
  let G (m : ℕ) : ℂ := divWeightSub p (n + k * (m % x₀)) *
    (a (n + k * (m % x₀)) * starRingEnd ℂ (a (n + k * ((m + p) % x₀))))
  have hG (m : ℕ) : G (m + x₀) = G m := by
    simp only [G, Nat.add_mod_right, show m + x₀ + p = m + p + x₀ by omega]
  have hdvd (m : ℕ) : p ∣ n + k * ((m + c) % x₀) ↔ p ∣ m := by
    have h1 : p ∣ n + k * ((m + c) % x₀) ↔ p ∣ n + k * (m + c) := by
      have h2 : n + k * (m + c) = n + k * ((m + c) % x₀) + k * (x₀ * ((m + c) / x₀)) := by
        conv_lhs => rw [← Nat.mod_add_div (m + c) x₀]
        ring
      rw [h2, Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hx _) _)]
    rw [h1, show n + k * (m + c) = n + k * c + k * m by ring, Nat.dvd_add_right hc,
      hp.dvd_mul, or_iff_right hpk]
  have hdrift : drift x₀ p (pair (fun m => a (n + k * ((m + c) % x₀))) p) =
      ∑ m ∈ range x₀, G m := by
    rw [← cyclic_sum G hG c, drift, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    simp only [G, divWeightSub, hdvd, pair, show m + p + c = m + c + p by omega]
    split <;> ring
  rw [hdrift, ← sum_sub_distrib]
  have hterm (m : ℕ) (hm : m ∈ range x₀) :
      ‖divWeightSub p (n + k * m) * pair a (k * p) (n + k * m) - G m‖ ≤
        if x₀ ≤ m + p then 2 * (p : ℝ) else 0 := by
    have hm' := mem_range.mp hm
    simp only [G, Nat.mod_eq_of_lt hm', pair, ← mul_sub]
    split
    · rw [norm_mul]
      have h1 : ‖starRingEnd ℂ (a (n + k * m + k * p)) - starRingEnd ℂ (a (n + k * ((m + p) % x₀)))‖
          ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_conj, Complex.norm_conj]
        linarith [ha (n + k * m + k * p), ha (n + k * ((m + p) % x₀))]
      rw [norm_mul, mul_comm (2 : ℝ)]
      exact mul_le_mul (norm_divWeightSub_le hp.pos _)
        ((mul_le_of_le_one_left (norm_nonneg _) (ha _)).trans h1) (by positivity)
        (Nat.cast_nonneg _)
    · rename_i h
      rw [Nat.mod_eq_of_lt (not_le.mp h), show n + k * (m + p) = n + k * m + k * p by ring,
        sub_self, mul_zero, mul_zero, norm_zero]
  refine (norm_sum_le_of_le _ hterm).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hcard : ((range x₀).filter fun m => x₀ ≤ m + p).card ≤ p := by
    have hsub : ((range x₀).filter fun m => x₀ ≤ m + p) ⊆ Ico (x₀ - p) x₀ := by
      intro m hm
      obtain ⟨h1, h2⟩ := mem_filter.mp hm
      have := mem_range.mp h1
      exact mem_Ico.mpr ⟨by omega, this⟩
    refine (card_le_card hsub).trans ?_
    rw [Nat.card_Ico]
    omega
  have hcard' : (((range x₀).filter fun m => x₀ ≤ m + p).card : ℝ) ≤ p := by exact_mod_cast hcard
  nlinarith [mul_le_mul_of_nonneg_right hcard' (by positivity : (0 : ℝ) ≤ 2 * (p : ℝ))]

-- A common starting point for all primes of a finite set that do not divide `k`.
private lemma exists_common_start (k n : ℕ) (s : Finset Nat.Primes)
    (hs : ∀ p ∈ s, ¬ (p : ℕ) ∣ k) : ∃ c : ℕ, ∀ p ∈ s, (p : ℕ) ∣ n + k * c := by
  let D := ∏ p ∈ s, (p : ℕ)
  have hD : 0 < D := prod_pos fun p _ => p.property.pos
  have hcop : Nat.Coprime k D := Nat.Coprime.prod_right fun p hp =>
    ((p.property.coprime_iff_not_dvd).mpr (hs p hp)).symm
  let : NeZero D := ⟨hD.ne'⟩
  let u := ZMod.unitOfCoprime k hcop
  let z : ZMod D := (↑u⁻¹ : ZMod D) * (-(n : ZMod D))
  refine ⟨z.val, fun p hp => (dvd_prod_of_mem (fun q : Nat.Primes => (q : ℕ)) hp).trans ?_⟩
  change D ∣ _
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  have hu : (k : ZMod D) = (u : ZMod D) := rfl
  rw [hu, ← mul_assoc, Units.mul_inv, one_mul, add_neg_cancel]

/- Up to a large `x`, every finite set of primes `p ≤ P` not dividing `k`, with large harmonic mass,
contains one for which the weight `p 1_{p ∣ n}` makes little difference in the logarithmic
correlation at distance `k p`. -/
theorem log_drift_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ k P ω : ℕ, 0 < ω → ∃ X₀ : ℕ, ∀ x ≥ X₀,
      ∀ a : ℕ → ℂ, (∀ n, ‖a n‖ ≤ 1) → ∀ s : Finset Nat.Primes,
        (∀ p ∈ s, (p : ℕ) ≤ P ∧ ¬ (p : ℕ) ∣ k) → C < (∑ p ∈ s, 1 / (p : ℝ)) →
          ∃ p ∈ s, ‖∑ n ∈ Ioc (x / ω) x, ((if (p : ℕ) ∣ n then ((p : ℕ) : ℂ) else 0) - 1) *
            (a n * starRingEnd ℂ (a (n + k * p))) / (n : ℂ)‖ ≤ δ * (Real.log ω + 1) := by
  classical
  let η := δ / 5
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C, hC⟩ := fluctuation_bound hη
  refine ⟨max (C / η) 0, fun k P ω hω => ?_⟩
  -- the block length
  obtain ⟨T, hT⟩ := exists_nat_gt (2 * (P : ℝ) ^ 2 / η)
  let x₀ := P.factorial * (T + 1) * (P + 1)
  have hx₀ : 0 < x₀ := by unfold x₀; positivity
  have hx₀T : 2 * (P : ℝ) ^ 2 ≤ η * x₀ := by
    have h1 : (T : ℝ) ≤ x₀ := by
      have h2 : T ≤ x₀ := by
        unfold x₀
        calc T ≤ T + 1 := Nat.le_succ T
          _ = 1 * (T + 1) * 1 := by ring
          _ ≤ P.factorial * (T + 1) * (P + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.factorial_pos P)) (by omega)
      exact_mod_cast h2
    have h3 := (div_lt_iff₀ hη).mp hT
    nlinarith
  -- the threshold of the window
  obtain ⟨Y, hY⟩ := exists_nat_gt (2 * (P : ℝ) * k * x₀ / η)
  refine ⟨ω * Y, fun x hx a ha s hs hmass => ?_⟩
  set b := x / ω with hb
  have hbY : Y ≤ b := by
    rw [hb, Nat.le_div_iff_mul_le hω, mul_comm]
    exact hx
  have hbx : b ≤ x := Nat.div_le_self x ω
  have hL1 : 0 ≤ Real.log ω := Real.log_nonneg (by exact_mod_cast hω)
  set L := ∑ n ∈ Ioc b x, 1 / (n : ℝ) with hL
  have hL0 : 0 ≤ L := sum_nonneg fun _ _ => by positivity
  have hLle : L ≤ Real.log ω + 1 := by
    have h := logWindow_one_le hω x
    simpa only [logWindow] using h
  -- the cyclic blocks
  choose c hc using fun n : ℕ => exists_common_start k n s fun p hp => (hs p hp).2
  let α (n m : ℕ) : ℂ := a (n + k * ((m + c n) % x₀))
  have hdvd (p : Nat.Primes) (hp : p ∈ s) : (p : ℕ) ∣ x₀ :=
    ((Nat.dvd_factorial p.property.pos (hs p hp).1).mul_right _).mul_right _
  have hple (p : Nat.Primes) (hp : p ∈ s) : (p : ℕ) ≤ x₀ := Nat.le_of_dvd hx₀ (hdvd p hp)
  -- the primes that are bad for one block have small harmonic mass
  let bad (n : ℕ) (p : Nat.Primes) : Prop := η * x₀ < ‖drift x₀ p (pair (α n) p)‖
  have hbad (n : ℕ) : (∑ p ∈ s.filter (bad n), 1 / (p : ℝ)) ≤ C := by
    by_contra! h
    obtain ⟨p, hp, hle⟩ := hC x₀ hx₀ (α n) (fun _ => ha _)
      (fun m => by simp only [α, show m + x₀ + c n = m + c n + x₀ by omega, Nat.add_mod_right])
      (s.filter (bad n)) (fun p hp => hdvd p (mem_filter.mp hp).1) h
    exact absurd (mem_filter.mp hp).2 (not_lt.mpr hle)
  -- one prime is good for most of the blocks
  obtain ⟨p, hp, hgood⟩ : ∃ p ∈ s, (∑ n ∈ (Ioc b x).filter (fun n => bad n p), 1 / (n : ℝ)) ≤
      η * L := by
    by_contra! h
    have hswap : (∑ p ∈ s, 1 / (p : ℝ) *
        ∑ n ∈ (Ioc b x).filter (fun n => bad n p), 1 / (n : ℝ)) =
          ∑ n ∈ Ioc b x, 1 / (n : ℝ) * ∑ p ∈ s.filter (bad n), 1 / (p : ℝ) := by
      simp only [mul_sum, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun n _ => sum_congr rfl fun p _ => ?_
      split <;> ring
    have h1 : (∑ p ∈ s, 1 / (p : ℝ) *
        ∑ n ∈ (Ioc b x).filter (fun n => bad n p), 1 / (n : ℝ)) ≤ C * L := by
      rw [hswap, hL, mul_sum]
      refine sum_le_sum fun n _ => ?_
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hbad n) (by positivity)
    have h2 : (∑ p ∈ s, 1 / (p : ℝ)) * (η * L) ≤ C * L := by
      refine le_trans ?_ h1
      rw [sum_mul]
      exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (h p hp).le (by positivity)
    have hs0 : 0 < ∑ p ∈ s, 1 / (p : ℝ) := (le_max_right _ _).trans_lt hmass
    obtain ⟨p, hp⟩ : s.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      simp at hs0
    have hLpos : 0 < L := by
      have h3 := h p hp
      have h4 : (∑ n ∈ (Ioc b x).filter (fun n => bad n p), 1 / (n : ℝ)) ≤ L :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      by_contra! h5
      have : L = 0 := le_antisymm h5 hL0
      rw [this, mul_zero] at h3
      linarith
    have h3 : (∑ p ∈ s, 1 / (p : ℝ)) * η ≤ C := by
      have := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hLpos.le)
      rw [mul_assoc, mul_assoc, mul_assoc, mul_inv_cancel₀ hLpos.ne', mul_one, mul_one] at this
      exact this
    have h4 := (le_max_left (C / η) 0).trans_lt hmass
    rw [div_lt_iff₀ hη] at h4
    linarith
  refine ⟨p, hp, ?_⟩
  have hp0 := p.property.pos
  have hpP : ((p : ℕ) : ℝ) ≤ P := by exact_mod_cast (hs p hp).1
  let F (n : ℕ) : ℂ := divWeightSub p n * pair a (k * p) n
  have hF (n : ℕ) : ‖F n‖ ≤ P := by
    simp only [F, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pair_bound ha _ _)).trans
      ((norm_divWeightSub_le hp0 n).trans hpP)
  -- averaging over the shifts by `k m`, `m < x₀`
  have havg : ‖(x₀ : ℂ) * (∑ n ∈ Ioc b x, F n / (n : ℂ)) -
      ∑ n ∈ Ioc b x, (∑ m ∈ range x₀, F (n + k * m)) / (n : ℂ)‖ ≤
        x₀ * ((k * x₀ : ℕ) * (2 * P / ((b : ℝ) + 1))) := by
    have he : (∑ n ∈ Ioc b x, (∑ m ∈ range x₀, F (n + k * m)) / (n : ℂ)) =
        ∑ m ∈ range x₀, ∑ n ∈ Ioc b x, F (n + k * m) / (n : ℂ) := by
      simp only [sum_div]
      exact sum_comm
    rw [he, show (x₀ : ℂ) * (∑ n ∈ Ioc b x, F n / (n : ℂ)) =
      ∑ _m ∈ range x₀, ∑ n ∈ Ioc b x, F n / (n : ℂ) by simp, ← sum_sub_distrib]
    have h1 (m : ℕ) (hm : m ∈ range x₀) : ‖(∑ n ∈ Ioc b x, F n / (n : ℂ)) -
        ∑ n ∈ Ioc b x, F (n + k * m) / (n : ℂ)‖ ≤
          (k * x₀ : ℕ) * (2 * P / ((b : ℝ) + 1)) := by
      rw [norm_sub_rev]
      refine (window_shift hF hbx (k * m)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Nat.mul_le_mul_left k (mem_range.mp hm).le
    simpa only [sum_const, card_range, nsmul_eq_mul] using norm_sum_le_of_le _ h1
  -- each block in terms of its drift
  have hblock (n : ℕ) : ‖∑ m ∈ range x₀, F (n + k * m)‖ ≤
      ‖drift x₀ p (pair (α n) p)‖ + 2 * (P : ℝ) ^ 2 := by
    have h1 := block_eq_drift ha p.property (hs p hp).2 (hdvd p hp) (hple p hp) n (c n)
      (hc n p hp)
    have h2 : 2 * ((p : ℕ) : ℝ) ^ 2 ≤ 2 * (P : ℝ) ^ 2 := by gcongr
    have h3 := norm_le_norm_sub_add (∑ m ∈ range x₀, F (n + k * m)) (drift x₀ p (pair (α n) p))
    linarith [h1.trans h2]
  have hsum : ‖∑ n ∈ Ioc b x, (∑ m ∈ range x₀, F (n + k * m)) / (n : ℂ)‖ ≤
      4 * η * x₀ * L := by
    have h1 (n : ℕ) (hn : n ∈ Ioc b x) : ‖(∑ m ∈ range x₀, F (n + k * m)) / (n : ℂ)‖ ≤
        (2 * η * x₀) * (1 / (n : ℝ)) + if bad n p then (2 * x₀) * (1 / (n : ℝ)) else 0 := by
      rw [norm_div, Complex.norm_natCast, div_eq_mul_one_div]
      have hn' : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      have h2 := hblock n
      by_cases hbd : bad n p
      · rw [ite_eq_left hbd, ← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ hn'
        have h3 := drift_le hp0 (hdvd p hp) (g := pair (α n) p) (pair_bound (fun _ => ha _) _)
        nlinarith [mul_pos hη (by exact_mod_cast hx₀ : (0 : ℝ) < x₀)]
      · rw [ite_eq_right hbd, add_zero]
        refine mul_le_mul_of_nonneg_right ?_ hn'
        have h3 := not_lt.mp hbd
        linarith
    refine (norm_sum_le_of_le _ h1).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← sum_filter, ← mul_sum]
    have h4 := mul_le_mul_of_nonneg_left hgood (by positivity : (0 : ℝ) ≤ 2 * x₀)
    rw [← hL]
    linarith
  have hx₀' : (0 : ℝ) < x₀ := by exact_mod_cast hx₀
  have hedge : ((k * x₀ : ℕ) : ℝ) * (2 * P / ((b : ℝ) + 1)) ≤ η := by
    have h1 : (Y : ℝ) ≤ b := by exact_mod_cast hbY
    have h2 := (div_lt_iff₀ hη).mp hY
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  have hfin : (x₀ : ℝ) * ‖∑ n ∈ Ioc b x, F n / (n : ℂ)‖ ≤ x₀ * (δ * (Real.log ω + 1)) := by
    have h1 := (norm_le_norm_sub_add ((x₀ : ℂ) * (∑ n ∈ Ioc b x, F n / (n : ℂ))) _).trans
      (add_le_add havg hsum)
    rw [norm_mul, Complex.norm_natCast] at h1
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left hedge hx₀'.le
    have h3 := mul_le_mul_of_nonneg_left hLle (by positivity : (0 : ℝ) ≤ 4 * η * x₀)
    have h4 : δ = 5 * η := by unfold η; ring
    rw [h4]
    nlinarith [mul_pos hη hx₀']
  exact le_of_mul_le_mul_left hfin hx₀'

end MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal
