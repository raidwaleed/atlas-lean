/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Floor
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Lattice.Nat
public import MathlibExt.NumberTheory.RepresentableIntegersShapeErdosProblem308Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Representable integers form an initial segment

We prove `MathlibExt.NumberTheory.RepresentableIntegersShapeErdosProblem308Wanted.
representableIntegersInitialSegment_holds` using the prime-power cancellation argument of
Elia Yousf's formalization of *The initial-segment property for Egyptian fractions at every
height* (`Solution.lean`, `Erdos308Palomar.all_N`,
https://github.com/eliayousf/erdos-308-palomar/blob/dc2f7193eb5ee5c23e33d5e1e6cd031ee6b558c0/Solution.lean).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.RepresentableIntegersShapeErdosProblem308Wanted

open Filter

section Helpers

open Finset

private def reciprocalSum (S : Finset ℕ) : ℚ := ∑ d ∈ S, (1 : ℚ) / d

private lemma reciprocalSum_mono {S T : Finset ℕ} (h : S ⊆ T) :
    reciprocalSum S ≤ reciprocalSum T :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

private lemma reciprocalSum_sdiff {S T : Finset ℕ} (h : T ⊆ S) :
    reciprocalSum (S \ T) + reciprocalSum T = reciprocalSum S :=
  sum_sdiff h

private lemma pow_dvd_lcmUpto {b p a : ℕ} (hb : 0 < b) (hp : p.Prime) :
    p ^ a ∣ Nat.lcmUpto b ↔ p ^ a ≤ b := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero _),
    Nat.factorization_lcmUpto _ hp, Nat.le_log_iff_pow_le hp.one_lt hb.ne']

private lemma dvd_lcmUpto_of_powers {b d : ℕ} (hb : 0 < b) (hd : d ≠ 0)
    (h : ∀ p a : ℕ, p.Prime → p ^ a ∣ d → p ^ a ≤ b) : d ∣ Nat.lcmUpto b := by
  rw [← Nat.factorization_le_iff_dvd hd (Nat.lcmUpto_ne_zero _)]
  intro p
  by_cases hp : p.Prime
  · exact (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero _)).1
      ((pow_dvd_lcmUpto hb hp).2 (h p _ hp (Nat.ordProj_dvd d p)))
  · simp [Nat.factorization_eq_zero_of_not_prime d hp]

private lemma dvd_lcmUpto_of_le {b d : ℕ} (hd : 0 < d) (h : d ≤ b) : d ∣ Nat.lcmUpto b :=
  Finset.dvd_lcm (f := id) (mem_Icc.2 ⟨hd, h⟩)

private lemma lcmUpto_split {q : ℕ} (hq : 1 < q) :
    Nat.lcmUpto q = q.lcm (Nat.lcmUpto (q - 1)) := by
  unfold Nat.lcmUpto
  have h : Icc 1 q = insert q (Icc 1 (q - 1)) := by
    ext d
    simp only [mem_Icc, mem_insert]
    omega
  conv_lhs => rw [h, Finset.lcm_insert]
  rfl

private lemma lcmUpto_of_not_primePow {q : ℕ} (hq : 1 < q) (h : ¬ IsPrimePow q) :
    Nat.lcmUpto q = Nat.lcmUpto (q - 1) := by
  rw [lcmUpto_split hq, Nat.lcm_eq_right_iff_dvd]
  refine dvd_lcmUpto_of_powers (by omega) (by omega) fun p a hp hd => ?_
  have hle := Nat.le_of_dvd (by omega : 0 < q) hd
  by_contra! hlt
  have he : p ^ a = q := by omega
  apply h
  refine (isPrimePow_nat_iff _).2 ⟨p, a, hp, ?_, he⟩
  by_contra! hzero
  rw [Nat.eq_zero_of_le_zero hzero, pow_zero] at he
  omega

private lemma lcmUpto_of_primePow {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    Nat.lcmUpto (p ^ a) = p * Nat.lcmUpto (p ^ a - 1) := by
  let q := p ^ a
  let B := Nat.lcmUpto (q - 1)
  have hq : 1 < q := one_lt_pow₀ hp.one_lt ha.ne'
  have hprev : p ^ (a - 1) ∣ B := by
    apply (pow_dvd_lcmUpto (by omega) hp).2
    have : p ^ (a - 1) < q := (Nat.pow_lt_pow_iff_right hp.one_lt).2 (by omega)
    omega
  have htop : q ∣ p * B := by
    have h : a - 1 + 1 = a := by omega
    have H := Nat.mul_dvd_mul_left p hprev
    simpa only [← pow_succ', h] using H
  have hL : Nat.lcmUpto q ∣ p * B := by
    rw [lcmUpto_split hq]
    exact Nat.lcm_dvd htop (dvd_mul_left _ _)
  obtain ⟨t, ht⟩ := Nat.lcmUpto_dvd_lcmUpto (Nat.sub_le q 1)
  change Nat.lcmUpto q = B * t at ht
  have htp : t ∣ p := by
    rw [ht, mul_comm p B] at hL
    exact (Nat.mul_dvd_mul_iff_left (Nat.lcmUpto_pos _)).1 hL
  rcases (Nat.dvd_prime hp).1 htp with rfl | rfl
  · simp only [mul_one] at ht
    have hd := (pow_dvd_lcmUpto (by omega : 0 < q) hp).2 (le_refl q)
    rw [ht] at hd
    have := (pow_dvd_lcmUpto (by omega : 0 < q - 1) hp).1 hd
    omega
  · rw [ht, mul_comm]

private lemma pow_dvd_of_dvd_lcm {p a x y : ℕ} (hp : p.Prime) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : p ^ a ∣ x.lcm y) : p ^ a ∣ x ∨ p ^ a ∣ y := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hx hy),
    Nat.factorization_lcm hx hy, Finsupp.sup_apply, le_sup_iff] at h
  simpa only [hp.pow_dvd_iff_le_factorization hx, hp.pow_dvd_iff_le_factorization hy] using h

private lemma pow_dvd_sum_den {p a : ℕ} (hp : p.Prime) (ha : 0 < a) {S : Finset ℕ}
    (h : p ^ a ∣ (reciprocalSum S).den) : ∃ d ∈ S, p ^ a ∣ d := by
  induction S using Finset.induction_on with
  | empty =>
    have hd : p ^ a ∣ 1 := by simpa [reciprocalSum] using h
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    exact False.elim ((one_lt_pow₀ hp.one_lt ha.ne').not_ge this)
  | insert d S hd ih =>
    simp only [reciprocalSum, sum_insert hd] at h
    have hdiv := h.trans (Rat.add_den_dvd_lcm ((1 : ℚ) / d) (reciprocalSum S))
    rcases pow_dvd_of_dvd_lcm hp (Rat.den_pos _).ne' (Rat.den_pos _).ne' hdiv with h₁ | h₂
    · refine ⟨d, mem_insert_self _ _, ?_⟩
      by_cases hd0 : d = 0
      · simp [hd0]
      · simpa [one_div, Rat.inv_natCast_den, hd0] using h₁
    · obtain ⟨e, he, hde⟩ := ih h₂
      exact ⟨e, mem_insert_of_mem he, hde⟩

private def cancellationCost (q : ℕ) : ℚ :=
  if q ≤ 10 then 1 / q else 6 / (q : ℚ) ^ 2

private lemma cancellationCost_nonneg (q : ℕ) : 0 ≤ cancellationCost q := by
  unfold cancellationCost
  split <;> positivity

private lemma cancellationCost_sum (b : ℕ) :
    ∑ q ∈ Icc 2 b, cancellationCost q ≤ (4861 / 2520 + 3 / 5 : ℚ) := by
  have h10 : ∑ q ∈ Icc 2 10, cancellationCost q = (4861 / 2520 : ℚ) := by
    decide +kernel
  by_cases hb : b ≤ 10
  · calc
      _ ≤ ∑ q ∈ Icc 2 10, cancellationCost q :=
        sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hb)
          (fun q _ _ => cancellationCost_nonneg q)
      _ ≤ _ := by rw [h10]; norm_num
  · have step (n : ℕ) (hn : 10 ≤ n) :
        ∑ q ∈ Icc 2 n, cancellationCost q + 6 / (n : ℚ) ≤
          (4861 / 2520 + 3 / 5 : ℚ) := by
      induction n, hn using Nat.le_induction with
      | base => rw [h10]; norm_num
      | succ n hn ih =>
        rw [sum_Icc_succ_top (by omega : 2 ≤ n + 1)]
        unfold cancellationCost
        rw [ite_eq_right (by omega : ¬ n + 1 ≤ 10), Nat.cast_succ]
        have hnq : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
        have h : 6 / ((n : ℚ) + 1) ^ 2 + 6 / ((n : ℚ) + 1) ≤ 6 / (n : ℚ) := by
          field_simp
          nlinarith
        change (∑ q ∈ Icc 2 n, cancellationCost q) + _ + _ ≤ _
        linarith
    have h := step b (by omega)
    have hnonneg : (0 : ℚ) ≤ 6 / b := by positivity
    linarith

private lemma two_inverses {p : ℕ} [Fact p.Prime] (hp : 10 < p) (r : ZMod p) :
    ∃ c d : ℕ, c < p ∧ d < p ∧ p ≤ 3 * c ∧ p ≤ 3 * d ∧ c ≠ d ∧
      (c : ZMod p)⁻¹ + (d : ZMod p)⁻¹ = r := by
  classical
  let I := Ico ((p + 2) / 3) p
  let f (c : ℕ) : ZMod p := (c : ZMod p)⁻¹
  let A := I.image f
  let B := A.image (r - ·)
  have hinj : Set.InjOn f ↑I := by
    intro c hc d hd h
    have e := congrArg ZMod.val (inv_injective h : (c : ZMod p) = d)
    rw [ZMod.val_natCast_of_lt (mem_Ico.1 hc).2, ZMod.val_natCast_of_lt (mem_Ico.1 hd).2] at e
    exact e
  have hA : A.card = p - (p + 2) / 3 := by
    rw [show A = I.image f from rfl, card_image_of_injOn hinj, Nat.card_Ico]
  have hB : B.card = A.card := card_image_of_injective _ (fun _ _ h => sub_right_injective h)
  have hunion := card_le_univ (A ∪ B)
  rw [ZMod.card] at hunion
  have hinter := card_inter_add_card_union A B
  have hcard : 1 < (A ∩ B).card := by omega
  have two_ne : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
      ((ZMod.natCast_eq_zero_iff 2 p).1 h)
  obtain ⟨x, hx⟩ := Finset.exists_mem_ne hcard (r / 2)
  obtain ⟨c, hc, hcx⟩ := mem_image.1 (mem_inter.1 hx.1).1
  obtain ⟨y, hy, hyx⟩ := mem_image.1 (mem_inter.1 hx.1).2
  obtain ⟨d, hd, hdy⟩ := mem_image.1 hy
  have hc' := mem_Ico.1 hc
  have hd' := mem_Ico.1 hd
  have hsum : f c + f d = r := by
    rw [hcx, hdy, ← hyx, sub_add_cancel]
  refine ⟨c, d, hc'.2, hd'.2, by omega, by omega, ?_, hsum⟩
  intro he
  apply hx.2
  rw [← hcx]
  apply (eq_div_iff two_ne).2
  rw [mul_two]
  simpa only [he] using hsum

private lemma reciprocal_mul_le {q c k : ℕ} (hq : 0 < q) (hc : 0 < c) (h : q ≤ k * c) :
    (1 : ℚ) / (↑(q * c) : ℚ) ≤ (k : ℚ) / (q : ℚ) ^ 2 := by
  rw [Nat.cast_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_two]
  have h' : (q : ℚ) ≤ (k : ℚ) * c := by exact_mod_cast h
  calc
    (q : ℚ) * q ≤ q * (k * c) := mul_le_mul_of_nonneg_left h' (by positivity)
    _ = k * (q * c) := by ring

private lemma choose_cofactors {p a : ℕ} [Fact p.Prime] (hp : p.Prime) (ha : 0 < a)
    (r : ZMod p) :
    ∃ C : Finset ℕ, (∀ c ∈ C, 0 < c ∧ c < p ^ a ∧ ¬ p ∣ c) ∧
      (∑ c ∈ C, (c : ZMod p)⁻¹) = r ∧
      (∑ c ∈ C, (1 : ℚ) / (↑(p ^ a * c) : ℚ)) ≤ cancellationCost (p ^ a) := by
  classical
  by_cases hr : r = 0
  · exact ⟨∅, by simp, by simp [hr], by simpa using cancellationCost_nonneg (p ^ a)⟩
  let v := r⁻¹.val
  have hv : (v : ZMod p) = r⁻¹ := ZMod.natCast_zmod_val _
  have hvl : v < p := ZMod.val_lt _
  have hvp : 0 < v := by
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    exact hr (inv_eq_zero.mp (by simpa [hz] using hv.symm))
  have hvd := Nat.not_dvd_of_pos_of_lt hvp hvl
  have hpq : p ≤ p ^ a := by
    simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ a by omega)
  by_cases hsmall : p ^ a ≤ 10
  · refine ⟨{v}, fun c hc => ?_, by simp [hv], ?_⟩
    · obtain rfl := mem_singleton.1 hc
      exact ⟨hvp, hvl.trans_le hpq, hvd⟩
    · rw [sum_singleton, cancellationCost, ite_eq_left hsmall]
      have hpos : 0 < p ^ a := pow_pos hp.pos _
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.le_mul_of_pos_right (p ^ a) hvp)
  rw [cancellationCost, ite_eq_right hsmall]
  by_cases ha1 : a = 1
  · subst a
    simp only [pow_one] at hsmall ⊢
    obtain ⟨c, d, hc, hd, hc₃, hd₃, hcd, hs⟩ := two_inverses (by omega) r
    have hc0 : 0 < c := by omega
    have hd0 : 0 < d := by omega
    refine ⟨{c, d}, ?_, by simpa [hcd] using hs, ?_⟩
    · simp [hc, hd, hc0, hd0, Nat.not_dvd_of_pos_of_lt hc0 hc, Nat.not_dvd_of_pos_of_lt hd0 hd]
    · rw [sum_insert (by simpa using hcd), sum_singleton]
      calc
        _ ≤ (3 : ℚ) / (p : ℚ) ^ 2 + 3 / (p : ℚ) ^ 2 :=
          add_le_add (reciprocal_mul_le hp.pos hc0 hc₃) (reciprocal_mul_le hp.pos hd0 hd₃)
        _ = _ := by rw [← add_div]; norm_num
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  let c := p * (p ^ b - 1) + v
  have hb : 1 ≤ b := by omega
  have hpow : 2 ≤ p ^ b := hp.two_le.trans (by simpa using Nat.pow_le_pow_right hp.pos hb)
  have hsplit : p * (p ^ b - 1) + p = p ^ (b + 1) := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), pow_succ']
  have hc : 0 < c := by dsimp [c]; omega
  have hcl : c < p ^ (b + 1) := by dsimp [c]; omega
  have hp_le : p ≤ p * (p ^ b - 1) :=
    Nat.le_mul_of_pos_right p (by omega)
  have hlarge : p ^ (b + 1) ≤ 6 * c := by dsimp [c]; omega
  have hcv : (c : ZMod p) = r⁻¹ := by simp [c, hv]
  have hcd : ¬ p ∣ c := fun h =>
    (inv_ne_zero hr) (hcv.symm.trans ((ZMod.natCast_eq_zero_iff c p).2 h))
  refine ⟨{c}, by simp [hc, hcl, hcd], by simp [hcv], ?_⟩
  rw [sum_singleton]
  exact reciprocal_mul_le (pow_pos hp.pos _) hc hlarge

private lemma fraction_of_den_dvd {x : ℚ} {L : ℕ} (h : x.den ∣ L) (hL : L ≠ 0) :
    ∃ m : ℤ, x = (m : ℚ) / L := by
  obtain ⟨k, rfl⟩ := h
  have hk : (k : ℚ) ≠ 0 := by
    exact_mod_cast (right_ne_zero_of_mul hL)
  refine ⟨x.num * (k : ℤ), ?_⟩
  push_cast
  rw [mul_div_mul_right _ _ hk, Rat.num_div_den]

private lemma den_dvd_of_fraction {x : ℚ} {m : ℤ} {L : ℕ} (h : x = (m : ℚ) / L) :
    x.den ∣ L := by
  apply Int.natCast_dvd_natCast.1
  simpa only [← Rat.intCast_div_eq_divInt, Int.cast_natCast, ← h] using
    Rat.den_dvd m (L : ℤ)

private lemma cancel_primePower {N p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hN : (p ^ a) ^ 2 ≤ N) {S : Finset ℕ}
    (hden : (reciprocalSum S).den ∣ Nat.lcmUpto (p ^ a))
    (havailable : ∀ d ∈ Icc 1 N, d ∣ Nat.lcmUpto (p ^ a) → d ∈ S) :
    ∃ T ⊆ S, (reciprocalSum T).den ∣ Nat.lcmUpto (p ^ a - 1) ∧
      (∀ d ∈ Icc 1 N, d ∣ Nat.lcmUpto (p ^ a - 1) → d ∈ T) ∧
      reciprocalSum S ≤ reciprocalSum T + cancellationCost (p ^ a) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let q := p ^ a
  let L := Nat.lcmUpto q
  let B := Nat.lcmUpto (q - 1)
  have hq : 1 < q := one_lt_pow₀ hp.one_lt ha.ne'
  have hqL : q ∣ L := dvd_lcmUpto_of_le (by omega) le_rfl
  have hL : L = p * B := lcmUpto_of_primePow hp ha
  let v : ZMod p := (L / q : ℕ)
  have hv : v ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff (L / q) p).1 hz
    have hpd := (Nat.dvd_div_iff_mul_dvd hqL).1 hd
    have hpq : p ^ (a + 1) ∣ L := by simpa [q, pow_succ, mul_comm] using hpd
    have hh := (pow_dvd_lcmUpto (by omega : 0 < q) hp).1 hpq
    exact ((Nat.pow_lt_pow_iff_right hp.one_lt).2 (Nat.lt_succ_self a)).not_ge hh
  obtain ⟨m, hm⟩ := fraction_of_den_dvd hden (Nat.lcmUpto_ne_zero q)
  change reciprocalSum S = (m : ℚ) / L at hm
  obtain ⟨C, hC, hresidue, hcost⟩ := choose_cofactors hp ha ((m : ZMod p) / v)
  let f (c : ℕ) := q * c
  let D := C.image f
  have hinj : Function.Injective f := fun _ _ h => mul_left_cancel₀ (by omega : q ≠ 0) h
  have hcL (c : ℕ) (hc : c ∈ C) : f c ∣ L := by
    have ⟨hc0, hcq, hcp⟩ := hC c hc
    exact ((hp.coprime_iff_not_dvd.2 hcp).pow_left a).mul_dvd_of_dvd_of_dvd hqL
      (dvd_lcmUpto_of_le hc0 hcq.le)
  have hDS : D ⊆ S := by
    intro d hd
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hd
    have ⟨hc0, hcq, _⟩ := hC c hc
    apply havailable _ _ (hcL c hc)
    exact mem_Icc.2 ⟨Nat.mul_pos (by omega) hc0,
      (Nat.mul_le_mul_left q hcq.le).trans (by simpa only [pow_two] using hN)⟩
  let w := ∑ c ∈ C, L / f c
  have hmass : reciprocalSum D = (w : ℚ) / L := by
    unfold reciprocalSum D w
    rw [sum_image (fun _ _ _ _ h => hinj h), Nat.cast_sum, sum_div]
    apply sum_congr rfl
    intro c hc
    rw [Rat.natCast_div _ _ (hcL c hc)]
    have hLq : (L : ℚ) ≠ 0 := by exact_mod_cast Nat.lcmUpto_ne_zero q
    ring_nf
    simp [hLq]
  have hw : (w : ZMod p) = (m : ZMod p) := by
    have weight (c : ℕ) (hc : c ∈ C) :
        ((L / f c : ℕ) : ZMod p) = v * (c : ZMod p)⁻¹ := by
      have hc0 : (c : ZMod p) ≠ 0 :=
        fun h => (hC c hc).2.2 ((ZMod.natCast_eq_zero_iff c p).1 h)
      apply (eq_mul_inv_iff_mul_eq₀ hc0).2
      rw [← Nat.cast_mul]
      congr 1
      apply mul_right_cancel₀ (by omega : q ≠ 0)
      rw [mul_assoc, mul_comm c q, Nat.div_mul_cancel (hcL c hc), Nat.div_mul_cancel hqL]
    unfold w
    rw [Nat.cast_sum, sum_congr rfl weight, ← mul_sum, hresidue, mul_comm, div_mul_cancel₀ _ hv]
  obtain ⟨u, hu⟩ : (p : ℤ) ∣ m - (w : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    simp [hw]
  let T := S \ D
  have hdiff : reciprocalSum T + reciprocalSum D = reciprocalSum S := reciprocalSum_sdiff hDS
  refine ⟨T, sdiff_subset, ?_, ?_, ?_⟩
  · apply den_dvd_of_fraction (m := u)
    have hcast : (m : ℚ) - (w : ℚ) = (p : ℚ) * (u : ℚ) := by exact_mod_cast hu
    have hrec : reciprocalSum T = reciprocalSum S - reciprocalSum D := eq_sub_of_add_eq hdiff
    change reciprocalSum T = (u : ℚ) / B
    rw [hrec, hm, hmass, ← sub_div, hcast, hL, Nat.cast_mul]
    exact mul_div_mul_left _ _ (by exact_mod_cast hp.ne_zero)
  · intro d hd hdB
    refine mem_sdiff.2 ⟨havailable d hd (hdB.trans (Nat.lcmUpto_dvd_lcmUpto (Nat.sub_le q 1))), ?_⟩
    intro hdD
    obtain ⟨c, _, rfl⟩ := mem_image.1 hdD
    have hqd : q ∣ f c := dvd_mul_right _ _
    have hh := (pow_dvd_lcmUpto (by omega : 0 < q - 1) hp).1 (hqd.trans hdB)
    omega
  · have hD : reciprocalSum D ≤ cancellationCost q := by
      unfold reciprocalSum D
      rw [sum_image (fun _ _ _ _ h => hinj h)]
      exact hcost
    linarith

private lemma round_down {N b : ℕ} (hb : 0 < b) (hN : b ^ 2 ≤ N) {S : Finset ℕ}
    (hden : (reciprocalSum S).den ∣ Nat.lcmUpto b)
    (havailable : ∀ d ∈ Icc 1 N, d ∣ Nat.lcmUpto b → d ∈ S) :
    ∃ T ⊆ S, (reciprocalSum T).den = 1 ∧
      reciprocalSum S ≤ reciprocalSum T + ∑ q ∈ Icc 2 b, cancellationCost q := by
  induction b using Nat.strong_induction_on generalizing S with
  | ind b ih =>
    by_cases h₁ : b = 1
    · subst b
      simp only [show Nat.lcmUpto 1 = 1 by decide, Nat.dvd_one] at hden
      exact ⟨S, Subset.rfl, hden, by simp⟩
    have h₂ : 2 ≤ b := by omega
    have step : ∃ V ⊆ S, (reciprocalSum V).den ∣ Nat.lcmUpto (b - 1) ∧
        (∀ d ∈ Icc 1 N, d ∣ Nat.lcmUpto (b - 1) → d ∈ V) ∧
        reciprocalSum S ≤ reciprocalSum V + cancellationCost b := by
      by_cases hpow : IsPrimePow b
      · obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff _).1 hpow
        exact cancel_primePower hp ha hN hden havailable
      · rw [lcmUpto_of_not_primePow h₂ hpow] at hden havailable
        exact ⟨S, Subset.rfl, hden, havailable, le_add_of_nonneg_right (cancellationCost_nonneg b)⟩
    obtain ⟨V, hV, hVden, hVavailable, hs⟩ := step
    have hpowle := (Nat.pow_le_pow_left (Nat.sub_le b 1) 2).trans hN
    obtain ⟨T, hT, hd, ht⟩ := ih (b - 1) (by omega) (by omega) hpowle hVden hVavailable
    refine ⟨T, hT.trans hV, hd, ?_⟩
    have hi := sum_Icc_succ_top (f := cancellationCost) (show 2 ≤ b - 1 + 1 by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at hi
    rw [hi]
    linarith

private def admissible (N : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Icc 1 N ∧ (reciprocalSum S).den ∣ Nat.lcmUpto N.sqrt

private lemma max_admissible (N : ℕ) : ∃ S, admissible N S ∧
    (∀ T, admissible N T → reciprocalSum T ≤ reciprocalSum S) ∧
    (∀ d ∈ Icc 1 N, d ∣ Nat.lcmUpto N.sqrt → d ∈ S) := by
  classical
  let F := (Icc 1 N).powerset.filter (admissible N)
  have hF (T : Finset ℕ) : T ∈ F ↔ admissible N T := by
    simp only [F, mem_filter, mem_powerset]
    exact ⟨And.right, fun h => ⟨h.1, h⟩⟩
  have h₀ : admissible N ∅ := by simp [admissible, reciprocalSum]
  obtain ⟨S, hS, hmax⟩ := exists_max_image F reciprocalSum ⟨∅, (hF _).2 h₀⟩
  have hs := (hF S).1 hS
  refine ⟨S, hs, fun T hT => hmax T ((hF T).2 hT), ?_⟩
  intro d hd hdL
  by_contra hn
  have hd0 : 0 < d := (mem_Icc.1 hd).1
  have hsum : reciprocalSum (insert d S) = 1 / (d : ℚ) + reciprocalSum S :=
    sum_insert hn
  have hden : ((1 : ℚ) / d).den ∣ Nat.lcmUpto N.sqrt := by
    rwa [one_div, Rat.inv_natCast_den_of_pos hd0]
  have hnew : admissible N (insert d S) := by
    refine ⟨insert_subset hd hs.1, ?_⟩
    rw [hsum]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd hden hs.2)
  have hle := hmax _ ((hF _).2 hnew)
  rw [hsum] at hle
  have : (0 : ℚ) < 1 / d := by positivity
  linarith

private lemma sum_of_multiples_le {q M : ℕ} (hq : 9 ≤ q) (hM : M ≤ q ^ 2)
    {R : Finset ℕ} (hR : ∀ d ∈ R, d ∈ Icc 1 M ∧ q ∣ d) :
    reciprocalSum R ≤ 4 / 9 := by
  let f (i : ℕ) := q * i
  have hf : Function.Injective f := fun _ _ h => mul_left_cancel₀ (by omega : q ≠ 0) h
  have hsub : R ⊆ (Icc 1 q).image f := by
    intro d hd
    obtain ⟨hdM, i, rfl⟩ := hR d hd
    have h := mem_Icc.1 hdM
    have hi : 1 ≤ i := Nat.one_le_iff_ne_zero.2 (fun e => by simp [e] at h)
    have hl : i ≤ q := by
      have hh : q * i ≤ q * q := h.2.trans (by simpa only [pow_two] using hM)
      exact Nat.le_of_mul_le_mul_left hh (by omega)
    exact mem_image.2 ⟨i, mem_Icc.2 ⟨hi, hl⟩, rfl⟩
  have himage : reciprocalSum ((Icc 1 q).image f) = reciprocalSum (Icc 1 q) / q := by
    unfold reciprocalSum
    rw [sum_image (fun _ _ _ _ h => hf h), sum_div]
    apply sum_congr rfl
    intro i _
    simp [f, Nat.cast_mul, div_eq_mul_inv, mul_comm]
  have heq : Icc 1 q = insert 1 (insert 2 (Icc 3 q)) := by
    ext d
    simp only [mem_Icc, mem_insert]
    omega
  have htail : reciprocalSum (Icc 3 q) ≤ ((q : ℚ) - 2) / 3 := calc
    _ ≤ ∑ _ ∈ Icc 3 q, (1 : ℚ) / 3 := by
      apply sum_le_sum
      intro d hd
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (mem_Icc.1 hd).1)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc,
        show q + 1 - 3 = q - 2 by omega, Nat.cast_sub (by omega : 2 ≤ q)]
      ring
  have hwhole : reciprocalSum (Icc 1 q) = 1 + 1 / 2 + reciprocalSum (Icc 3 q) := by
    rw [heq]
    unfold reciprocalSum
    rw [sum_insert (by simp), sum_insert (by simp)]
    norm_num
    ring
  refine (reciprocalSum_mono hsub).trans ?_
  rw [himage, div_le_iff₀ (by positivity), hwhole]
  have hqq : (9 : ℚ) ≤ q := by exact_mod_cast hq
  linarith

-- Above the square-root cutoff, a deletion must remove all multiples of a power
-- or leave all its multiples in place. The former also handles the new square.
private lemma lower_height_of_uniform_deletion {N : ℕ} (hN : 0 < N) {S : Finset ℕ}
    (hS : admissible (N + 1) S) (P : ℕ → Prop) [DecidablePred P] (hP : P (N + 1))
    (huniform : ∀ p a : ℕ, p.Prime → N.sqrt < p ^ a →
      (∃ d ∈ Icc 1 (N + 1), p ^ a ∣ d ∧ P d) →
      ∀ d, p ^ a ∣ d → P d) :
    admissible N (S \ S.filter P) := by
  let R := S.filter P
  let T := S \ R
  have hRS : R ⊆ S := filter_subset _ _
  have ht (d : ℕ) (hd : d ∈ T) : d ∈ S ∧ ¬ P d := by
    obtain ⟨hm, hn⟩ := mem_sdiff.1 hd
    exact ⟨hm, fun h => hn (mem_filter.2 ⟨hm, h⟩)⟩
  refine ⟨?_, ?_⟩
  · intro d hd
    have h := mem_Icc.1 (hS.1 (ht d hd).1)
    have hne : d ≠ N + 1 := fun e => (ht d hd).2 (e ▸ hP)
    exact mem_Icc.2 ⟨h.1, by omega⟩
  · apply dvd_lcmUpto_of_powers (Nat.sqrt_pos.2 hN) (reciprocalSum T).den_pos.ne'
    intro p a hp hd
    by_contra! hb
    have ha : 0 < a := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, pow_zero] at hb
      have := Nat.sqrt_pos.2 hN
      omega
    obtain ⟨d, hdT, hpd⟩ := pow_dvd_sum_den hp ha hd
    have hno (e : ℕ) (he : e ∈ Icc 1 (N + 1)) (he' : p ^ a ∣ e) : ¬ P e :=
      fun h => (ht d hdT).2 (huniform p a hp hb ⟨e, he, he', h⟩ d hpd)
    have hstrict : (N + 1).sqrt < p ^ a := by
      by_contra! h
      have hl := Nat.le_sqrt'.1 h
      have hg := Nat.sqrt_lt'.1 hb
      have he : N + 1 = (p ^ a) ^ 2 := by omega
      have hdiv : p ^ a ∣ N + 1 := by rw [he, pow_two]; exact dvd_mul_right _ _
      exact hno _ (mem_Icc.2 ⟨by omega, le_rfl⟩) hdiv hP
    have hdiff : reciprocalSum T = reciprocalSum S - reciprocalSum R :=
      eq_sub_of_add_eq (reciprocalSum_sdiff hRS)
    rw [hdiff] at hd
    have hd' := hd.trans (Rat.sub_den_dvd_lcm (reciprocalSum S) (reciprocalSum R))
    rcases pow_dvd_of_dvd_lcm hp (Rat.den_pos _).ne' (Rat.den_pos _).ne' hd' with hs | hr
    · exact hstrict.not_ge ((pow_dvd_lcmUpto (Nat.sqrt_pos.2 (by omega)) hp).1 (hs.trans hS.2))
    · obtain ⟨e, he, he'⟩ := pow_dvd_sum_den hp ha hr
      obtain ⟨heS, heP⟩ := mem_filter.1 he
      exact hno e (hS.1 heS) he' heP

private lemma lower_height {N : ℕ} (hN : 64 ≤ N) {S : Finset ℕ} (hS : admissible (N + 1) S) :
    ∃ T, admissible N T ∧ reciprocalSum S ≤ reciprocalSum T + 4 / 9 := by
  let Bad (q : ℕ) := IsPrimePow q ∧ q ∣ N + 1 ∧ N.sqrt < q
  have hsqrt : 0 < N.sqrt := Nat.sqrt_pos.2 (by omega)
  by_cases hbad : ∃ q, Bad q
  · let q := Nat.find hbad
    have hspec : IsPrimePow q ∧ q ∣ N + 1 ∧ N.sqrt < q := Nat.find_spec hbad
    obtain ⟨hpower, hdiv, hlarge⟩ := hspec
    have htop : N < q ^ 2 := Nat.sqrt_lt'.1 hlarge
    have hq : 9 ≤ q := by
      by_contra! h
      have h₂ := Nat.pow_le_pow_left (show q ≤ 8 by omega) 2
      norm_num at h₂
      omega
    let R := S.filter (q ∣ ·)
    refine ⟨S \ R, lower_height_of_uniform_deletion (by omega) hS (q ∣ ·) hdiv ?_, ?_⟩
    · intro p a hp hpa ⟨d, hd, hpd, hqd⟩ e he
      obtain ⟨r, b, hr, _, hqeq⟩ := (isPrimePow_nat_iff _).1 hpower
      have heq : r ^ b = q := hqeq
      clear hqeq
      by_cases hrp : r = p
      · subst r
        have hqa : q ≤ p ^ a := by
          by_contra! hlt
          have hab : a ≤ b := ((Nat.pow_lt_pow_iff_right hp.one_lt).1 (heq ▸ hlt)).le
          have ha : 0 < a := by
            by_contra! h
            rw [Nat.eq_zero_of_le_zero h, pow_zero] at hpa
            omega
          have hpN := (pow_dvd_pow p hab).trans (heq ▸ hdiv)
          exact Nat.find_min hbad hlt ⟨(isPrimePow_nat_iff _).2 ⟨p, a, hp, ha, rfl⟩, hpN, hpa⟩
        have hba : b ≤ a := (Nat.pow_le_pow_iff_right hp.one_lt).1 (heq ▸ hqa)
        rw [← heq]
        exact (pow_dvd_pow p hba).trans he
      · have hcop : q.Coprime (p ^ a) :=
          heq ▸ Nat.coprime_pow_primes b a hr hp hrp
        have hne : q ≠ p ^ a := by
          intro hsame
          have hself : q.Coprime q := hsame ▸ hcop
          rw [Nat.coprime_self] at hself
          omega
        have hpa' := Nat.sqrt_lt'.1 hpa
        have hprod : N + 1 < q * p ^ a := by
          rcases lt_or_gt_of_ne hne with h | h
          · have h' : q ^ 2 < q * p ^ a := by
              rw [pow_two]
              exact Nat.mul_lt_mul_of_pos_left h (by omega)
            omega
          · have h' : (p ^ a) ^ 2 < q * p ^ a := by
              rw [pow_two]
              exact Nat.mul_lt_mul_of_pos_right h (pow_pos hp.pos _)
            omega
        have hd' := mem_Icc.1 hd
        exact False.elim (hprod.not_ge
          ((Nat.le_of_dvd hd'.1 (hcop.mul_dvd_of_dvd_of_dvd hqd hpd)).trans hd'.2))
    · have hR : reciprocalSum R ≤ 4 / 9 :=
        sum_of_multiples_le hq (by omega) fun d hd =>
          ⟨hS.1 (mem_filter.1 hd).1, (mem_filter.1 hd).2⟩
      linarith [reciprocalSum_sdiff (S := S) (T := R) (filter_subset _ _)]
  · let R := S.filter (· = N + 1)
    refine ⟨S \ R, lower_height_of_uniform_deletion (by omega) hS (· = N + 1) rfl ?_, ?_⟩
    · intro p a hp hpa ⟨d, _, hpd, heq⟩
      change d = N + 1 at heq
      subst d
      have ha : 0 < a := by
        by_contra! h
        rw [Nat.eq_zero_of_le_zero h, pow_zero] at hpa
        omega
      exact (hbad ⟨p ^ a, (isPrimePow_nat_iff _).2 ⟨p, a, hp, ha, rfl⟩, hpd, hpa⟩).elim
    · have hsub : R ⊆ {N + 1} := fun d hd => mem_singleton.2 (mem_filter.1 hd).2
      have hrec : reciprocalSum R ≤ (1 : ℚ) / (↑(N + 1) : ℚ) := by
        simpa [reciprocalSum] using reciprocalSum_mono hsub
      have hle : (1 : ℚ) / (↑(N + 1) : ℚ) ≤ 4 / 9 := by
        apply (div_le_iff₀ (by positivity)).2
        have hcast : (65 : ℚ) ≤ (↑(N + 1) : ℚ) := by exact_mod_cast (by omega : 65 ≤ N + 1)
        linarith
      linarith [reciprocalSum_sdiff (S := S) (T := R) (filter_subset _ _)]

private def Represents (N k : ℕ) : Prop :=
  ∃ S ⊆ Icc 1 N, reciprocalSum S = k

private lemma represents_mono {N M k : ℕ} (h : N ≤ M) (hk : Represents N k) :
    Represents M k := by
  obtain ⟨S, hS, hs⟩ := hk
  exact ⟨S, hS.trans (Icc_subset_Icc_right h), hs⟩

private lemma represents_one {N : ℕ} (h : 1 ≤ N) : Represents N 1 :=
  ⟨{1}, singleton_subset_iff.2 (mem_Icc.2 ⟨le_rfl, h⟩), by simp [reciprocalSum]⟩

private lemma represents_two {N : ℕ} (h : 6 ≤ N) : Represents N 2 := by
  apply represents_mono h
  exact ⟨{1, 2, 3, 6}, by decide, by norm_num [reciprocalSum, sum_insert]⟩

private lemma represents_predecessor {N k : ℕ} (hN : 1 ≤ N) (hk : 0 < k)
    (h : Represents N k) (hmax : ¬ Represents N (k + 1)) : Represents N (k - 1) := by
  obtain ⟨S, hS, hs⟩ := h
  have hmem : 1 ∈ S := by
    by_contra hn
    apply hmax
    refine ⟨insert 1 S, insert_subset (mem_Icc.2 ⟨le_rfl, hN⟩) hS, ?_⟩
    have hi : reciprocalSum (insert 1 S) = 1 + reciprocalSum S := by
      simp [reciprocalSum, sum_insert hn]
    rw [hi, hs, Nat.cast_succ, add_comm]
  have hsub : ({1} : Finset ℕ) ⊆ S := singleton_subset_iff.2 hmem
  refine ⟨S \ {1}, sdiff_subset.trans hS, ?_⟩
  have hsum := reciprocalSum_sdiff hsub
  simp only [show reciprocalSum {1} = 1 by simp [reciprocalSum], hs] at hsum
  rw [Nat.cast_sub hk, Nat.cast_one]
  exact eq_sub_of_add_eq hsum

private lemma large_height_bound {N : ℕ} (hN : 64 ≤ N) :
    ∃ z, Represents N z ∧ ∀ k, Represents (N + 1) k → k ≤ z + 2 := by
  obtain ⟨S, hs, hmax, havail⟩ := max_admissible N
  obtain ⟨T, hT, hden, hcost⟩ :=
    round_down (Nat.sqrt_pos.2 (by omega)) (Nat.sqrt_le' N) hs.2 havail
  let x := reciprocalSum T
  have hx : 0 ≤ x := sum_nonneg (fun _ _ => by positivity)
  have hnum : 0 ≤ x.num := Rat.num_nonneg.2 hx
  let z := x.num.toNat
  have hz : x = (z : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum]
    calc
      x = (x.num : ℚ) / x.den := x.num_div_den.symm
      _ = _ := by rw [hden, Nat.cast_one, div_one]
  refine ⟨z, ⟨T, hT.trans hs.1, hz⟩, ?_⟩
  intro k hk
  obtain ⟨V, hV, hv⟩ := hk
  have hVad : admissible (N + 1) V := ⟨hV, by rw [hv]; simp⟩
  obtain ⟨U, hu, hle⟩ := lower_height hN hVad
  have hbound := hmax U hu
  have htotal := cancellationCost_sum N.sqrt
  have hlt : (k : ℚ) < (z : ℚ) + 3 := by
    change reciprocalSum T = (z : ℚ) at hz
    linarith
  exact Nat.lt_succ_iff.1 (by exact_mod_cast hlt)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
-- Kernel evaluation computes the exact rational sum of 64 fractions.
private lemma small_height_bound : reciprocalSum (Icc 1 64) < 5 := by
  decide +kernel

private lemma downward_small {N j k : ℕ} (hN : N ≤ 64) (hj : 0 < j) (hjk : j < k)
    (hk : Represents N k) : Represents N j := by
  obtain ⟨S, hS, hs⟩ := hk
  have h₁ : 1 ≤ N := by
    by_contra! h
    have he : N = 0 := by omega
    have hempty : S = ∅ := by simpa [he] using hS
    have hz : (0 : ℚ) = (k : ℚ) := by simpa [hempty, reciprocalSum] using hs
    have hz' : 0 = k := by exact_mod_cast hz
    omega
  by_cases h₆ : 6 ≤ N
  · have hbound (m : ℕ) (hm : Represents N m) : m < 5 := by
      obtain ⟨U, hU, hu⟩ := hm
      have hle := reciprocalSum_mono (hU.trans (Icc_subset_Icc_right hN))
      rw [hu] at hle
      have hm' : (m : ℚ) < 5 := by linarith [small_height_bound]
      exact_mod_cast hm'
    have hk₅ := hbound k ⟨S, hS, hs⟩
    have hj₃ : j ≤ 3 := by omega
    interval_cases j
    · exact represents_one h₁
    · exact represents_two h₆
    · have he : k = 4 := by omega
      subst k
      exact represents_predecessor h₁ (by decide : 0 < 4) ⟨S, hS, hs⟩
        (fun h => by have := hbound 5 h; omega)
  · have hp : reciprocalSum (Icc 1 5) < 3 := by decide +kernel
    have hle := reciprocalSum_mono (hS.trans (Icc_subset_Icc_right (by omega : N ≤ 5)))
    have hk₃ : k < 3 := by
      have hq : (k : ℚ) < 3 := by linarith
      exact_mod_cast hq
    have he : j = 1 := by omega
    exact he ▸ represents_one h₁

private lemma downward (N : ℕ) :
    ∀ j k, 0 < j → j < k → Represents N k → Represents N j := by
  induction N with
  | zero => exact fun _ _ => downward_small (by decide)
  | succ N ih =>
    intro j k hj hjk hk
    by_cases hsmall : N + 1 ≤ 64
    · exact downward_small hsmall hj hjk hk
    obtain ⟨z, hz, hbound⟩ := large_height_bound (by omega : 64 ≤ N)
    by_cases hjz : j ≤ z
    · apply represents_mono (Nat.le_succ N)
      rcases hjz.lt_or_eq with h | rfl
      · exact ih j z hj h hz
      · exact hz
    · have hkz := hbound k hk
      have hkj : k - 1 = j := by omega
      rw [← hkj]
      exact represents_predecessor (by omega) (by omega) hk (fun h => by
        have := hbound (k + 1) h
        omega)

private lemma interval_at_height (N : ℕ) : ∃ m, representableIntegers N = Set.Icc 1 m := by
  classical
  let F := (range (N + 1)).filter (Represents N)
  have hF (k : ℕ) : k ∈ F ↔ Represents N k := by
    simp only [F, mem_filter, mem_range]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨S, hS, hs⟩ := h
    have hle : reciprocalSum S ≤ (S.card : ℚ) := calc
      _ ≤ ∑ _ ∈ S, (1 : ℚ) := by
        apply sum_le_sum
        intro d hd
        have hd' : (1 : ℚ) ≤ d := by exact_mod_cast (mem_Icc.1 (hS hd)).1
        simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 1) hd'
      _ = _ := by simp
    rw [hs] at hle
    have hk : k ≤ S.card := by exact_mod_cast hle
    have hc := card_le_card hS
    rw [Nat.card_Icc] at hc
    omega
  have hzero : Represents N 0 := ⟨∅, empty_subset _, by simp [reciprocalSum]⟩
  obtain ⟨m, hm, hmax⟩ := exists_max_image F id ⟨0, (hF 0).2 hzero⟩
  refine ⟨m, ?_⟩
  ext k
  change (0 < k ∧ Represents N k) ↔ 1 ≤ k ∧ k ≤ m
  constructor
  · exact fun ⟨hk, hr⟩ => ⟨hk, hmax _ ((hF _).2 hr)⟩
  · intro ⟨hk, hkm⟩
    refine ⟨hk, ?_⟩
    rcases hkm.lt_or_eq with h | rfl
    · exact downward N k m hk h ((hF _).1 hm)
    · exact (hF _).1 hm

end Helpers

/--
**Integers that are sums of distinct unit fractions form an initial segment.**
For all sufficiently large $N$, the positive integers that are sums of distinct unit fractions $1/n$
with $n \in \{1, \dots, N\}$ form an initial segment $\{1, \dots, m\}$.

It asserts, for all sufficiently large $N$, the proposition [Erdős Problem 308, second question,
for all large N](representable-integers-initial-segment.md) (Problem 308 is posed for every
$N \ge 1$).

Sources:
- T. F. Bloom, Erdős Problems, Problem #308, https://www.erdosproblems.com/308 (page read 11
  December 2026, in a stored copy of 29 November 2026; records: "This was essentially solved by
  Croot [Cr99] [...]").
- P. Erdős and R. L. Graham, Old and new problems and results in combinatorial number theory
  (1980).
- E. S. Croot III, On some questions of Erdős and Graham about Egyptian fractions, Mathematika
  (1999), 359–372.
-/
public theorem representableIntegersInitialSegment_holds :
    representableIntegersInitialSegment
    := eventually_atTop.2 ⟨0, fun N _ => interval_at_height N⟩

end MathlibExt.NumberTheory.RepresentableIntegersShapeErdosProblem308Wanted
