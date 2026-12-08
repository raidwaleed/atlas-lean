/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Divisors
public import MathlibExt.NumberTheory.Digits.KaprekarPrimeBase
public import MathlibExt.NumberTheory.Digits.KaprekarTwoMaximalCycles
public import MathlibExt.NumberTheory.Digits.KaprekarUniqueCycle
public import MathlibExt.NumberTheory.Digits.KaprekarMaximalPeriod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Digits.KaprekarStructuralClassification

/-!
# Four-digit Kaprekar dynamics in odd bases (Chen, Ono, Schwartz, Thakur)

Cycle-length and cycle-count statements from E. Chen, K. Ono, R. E. Schwartz and
D. Thakur, *Four-Digit Kaprekar Dynamics in Odd Bases*, Journal of Integer Sequences
29 (2026), Article 26.4.7. The difference-coordinate map, state space and maximal
period criterion are in `MathlibExt/NumberTheory/Digits/KaprekarMaximalPeriod.lean`.
-/

namespace MetaMathlibExt

@[expose] public section

namespace kaprekar_odd_bases_complete

open Function

/-! ### Projective sign classes and doubling -/

private def signClass {B : ℕ} (x : ZMod B) : Finset (ZMod B) := {x, -x}

private def doubleClass {B : ℕ} (C : Finset (ZMod B)) : Finset (ZMod B) :=
  C.image (· * 2)

private def doublePair {B : ℕ} (S : Finset (Finset (ZMod B))) : Finset (Finset (ZMod B)) :=
  S.image doubleClass

private lemma doubleClass_signClass {B : ℕ} (x : ZMod B) :
    doubleClass (signClass x) = signClass (x * 2) := by
  simp [doubleClass, signClass, neg_mul]

private lemma iterate_doubleClass_signClass (B k : ℕ) (x : ZMod B) :
    (doubleClass (B := B))^[k] (signClass x) = signClass (x * (2 : ZMod B) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, doubleClass_signClass, pow_succ, mul_assoc]

private lemma iterate_doublePair (B k : ℕ) (S : Finset (Finset (ZMod B))) :
    (doublePair (B := B))^[k] S = S.image ((doubleClass (B := B))^[k]) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, doublePair, Finset.image_image]
    refine Finset.image_congr fun C _ => ?_
    exact (iterate_succ_apply' doubleClass k C).symm

private lemma signClass_eq_iff {B : ℕ} {x y : ZMod B} :
    signClass x = signClass y ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    have hx : x ∈ signClass y := h ▸ Finset.mem_insert_self _ _
    simpa [signClass] using hx
  · rintro (rfl | rfl)
    · rfl
    · simp [signClass, Finset.pair_comm]

private lemma neg_ne_self_of_odd {B : ℕ} (hB : Odd B) {x : ZMod B} (hx : x ≠ 0) :
    -x ≠ x := by
  intro h
  have h2 : x * 2 = 0 := by
    have : x + x = 0 := by rw [← neg_eq_iff_add_eq_zero, h]
    simpa [mul_two] using this
  have hu : IsUnit (2 : ZMod B) :=
    (ZMod.isUnit_iff_coprime 2 B).mpr (Nat.coprime_two_left.mpr hB)
  exact hx (hu.mul_left_eq_zero.mp h2)

private lemma card_signClass {B : ℕ} (hB : Odd B) {x : ZMod B} (hx : x ≠ 0) :
    (signClass x).card = 2 := by
  rw [signClass, Finset.card_pair (neg_ne_self_of_odd hB hx).symm]

private def QFinset (B : ℕ) [NeZero B] : Finset (Finset (ZMod B)) :=
  (Finset.univ.filter fun x : ZMod B => x ≠ 0).image signClass

private lemma mem_QFinset_iff {B : ℕ} [NeZero B] {C : Finset (ZMod B)} :
    C ∈ QFinset B ↔ ∃ x : ZMod B, x ≠ 0 ∧ C = signClass x := by
  simp [QFinset, eq_comm]

private def ProjFinset (B : ℕ) [NeZero B] : Finset (Finset (Finset (ZMod B))) :=
  (QFinset B).powersetCard 2

private lemma mem_ProjFinset_iff {B : ℕ} [NeZero B] {S : Finset (Finset (ZMod B))} :
    S ∈ ProjFinset B ↔
      S.card = 2 ∧ ∀ C ∈ S, ∃ x : ZMod B, x ≠ 0 ∧ C = {x, -x} := by
  rw [ProjFinset, Finset.mem_powersetCard, and_comm]
  constructor
  · rintro ⟨hcard, hsub⟩
    exact ⟨hcard, fun C hC => mem_QFinset_iff.mp (hsub hC)⟩
  · rintro ⟨hcard, hall⟩
    exact ⟨hcard, fun C hC => mem_QFinset_iff.mpr (hall C hC)⟩

/-! ### Reduction from four-digit Kaprekar states to `ProjFinset` -/

private lemma card_kaprekar_eq_card_proj {B : ℕ} [NeZero B] (hB : Odd B) (hB3 : 3 < B)
    {L : ℕ} (hL : 0 < L) :
    ((kaprekarFourDigitStates B).filter fun d =>
        minimalPeriod (kaprekarFourDigitStep B) d = L).card =
      ((ProjFinset B).filter fun S => minimalPeriod (doublePair (B := B)) S = L).card := by
  classical
  obtain ⟨hstable, -, -, -, e, he, hconj⟩ :=
    four_digit_kaprekar_structural_classification B hB hB3
  let T_B : Set (ℕ × ℕ) :=
    {d | (1 ≤ d.1 ∧ d.1 < B ∧ d.2 ≤ d.1) ∧ d.2 < d.1 ∧ 0 < d.2 ∧ Odd d.1 ∧ Odd d.2}
  have hmaps : Set.MapsTo (kaprekarFourDigitStep B) T_B T_B := hstable
  have heinj : Injective (fun x : ↥T_B => (e x).val) :=
    fun _ _ h => e.injective (Subtype.ext h)
  have hsem : Semiconj (fun x : ↥T_B => (e x).val)
      (hmaps.restrict (kaprekarFourDigitStep B) T_B T_B) (doublePair (B := B)) := fun x =>
    (hconj x).trans (congrArg (doublePair (B := B)) (he x).symm)
  have hper (x : ↥T_B) :
      minimalPeriod (kaprekarFourDigitStep B) x.val =
        minimalPeriod (doublePair (B := B)) (e x).val := by
    apply minimalPeriod_eq_minimalPeriod_iff.mpr
    intro n
    change (kaprekarFourDigitStep B)^[n] x.val = x.val ↔
      (doublePair (B := B))^[n] (e x).val = (e x).val
    rw [← hsem.iterate_right n x, heinj.eq_iff, ← hmaps.coe_iterate_restrict x n]
    exact Subtype.ext_iff.symm
  refine Finset.card_bij (fun d hd =>
    let hp : d ∈ periodicPts (kaprekarFourDigitStep B) :=
      minimalPeriod_pos_iff_mem_periodicPts.mp ((Finset.mem_filter.mp hd).2 ▸ hL)
    (e ⟨d, kaprekar_periodic_state_strict_odd hB hB3 (Finset.mem_filter.mp hd).1 hp⟩).val)
    ?_ ?_ ?_
  · intro d hd
    dsimp only
    have hp : d ∈ periodicPts (kaprekarFourDigitStep B) :=
      minimalPeriod_pos_iff_mem_periodicPts.mp ((Finset.mem_filter.mp hd).2 ▸ hL)
    set x : ↥T_B := ⟨d, kaprekar_periodic_state_strict_odd hB hB3 (Finset.mem_filter.mp hd).1 hp⟩
    refine Finset.mem_filter.mpr ⟨mem_ProjFinset_iff.mpr (e x).property, ?_⟩
    rw [← hper x]
    exact (Finset.mem_filter.mp hd).2
  · intro d₁ hd₁ d₂ hd₂ h
    dsimp only at h
    exact congrArg Subtype.val (heinj h)
  · intro S hS
    obtain ⟨hSmem, hSper⟩ := Finset.mem_filter.mp hS
    let x : ↥T_B := e.symm ⟨S, mem_ProjFinset_iff.mp hSmem⟩
    have hex : (e x).val = S := congrArg Subtype.val (e.apply_symm_apply _)
    have hx_per : minimalPeriod (kaprekarFourDigitStep B) x.val = L := by
      rw [hper x, hex, hSper]
    have hx_mem : x.val ∈ (kaprekarFourDigitStates B).filter fun d =>
        minimalPeriod (kaprekarFourDigitStep B) d = L :=
      Finset.mem_filter.mpr ⟨mem_fourDigitStates.mpr x.property.1, hx_per⟩
    exact ⟨x.val, hx_mem, by dsimp only; exact hex⟩

/-! ### Level of a nonzero residue and minimal period of its sign class -/

private def level (B : ℕ) (x : ZMod B) : ℕ :=
  B / Nat.gcd x.val B

private lemma level_dvd {B : ℕ} (x : ZMod B) : level B x ∣ B :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_right x.val B)

private lemma one_lt_level {B : ℕ} [NeZero B] {x : ZMod B} (hx : x ≠ 0) :
    1 < level B x := by
  have hBpos : 0 < B := NeZero.pos B
  have hxpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
  have hxlt : x.val < B := ZMod.val_lt x
  have hgcd_le : Nat.gcd x.val B ≤ x.val := Nat.gcd_le_left B hxpos
  have hgcd_lt : Nat.gcd x.val B < B := lt_of_le_of_lt hgcd_le hxlt
  have hgcd_dvd : Nat.gcd x.val B ∣ B := Nat.gcd_dvd_right x.val B
  have hmul : Nat.gcd x.val B * level B x = B := Nat.mul_div_cancel' hgcd_dvd
  have hgcd_pos : 0 < Nat.gcd x.val B := Nat.gcd_pos_of_pos_right _ hBpos
  by_contra hle
  push Not at hle
  have h1 : level B x ≤ 1 := hle
  have : Nat.gcd x.val B * level B x ≤ Nat.gcd x.val B * 1 := Nat.mul_le_mul_left _ h1
  omega

private lemma level_neg {B : ℕ} [NeZero B] {x : ZMod B} (hx : x ≠ 0) :
    level B (-x) = level B x := by
  have hxpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
  have hxlt : x.val < B := ZMod.val_lt x
  have hneg : (-x).val = B - x.val := by
    rw [ZMod.neg_val, ite_eq_right hx]
  unfold level
  rw [hneg]
  congr 1
  have h1 : Nat.gcd (B - x.val) B = Nat.gcd (B - x.val) (B - x.val + x.val) := by
    rw [Nat.sub_add_cancel hxlt.le]
  have h2 : Nat.gcd (B - x.val) (B - x.val + x.val) = Nat.gcd (B - x.val) x.val := by
    rw [Nat.gcd_self_add_right]
  have h3 : Nat.gcd x.val B = Nat.gcd x.val (B - x.val + x.val) := by
    rw [Nat.sub_add_cancel hxlt.le]
  have h4 : Nat.gcd x.val (B - x.val + x.val) = Nat.gcd x.val (B - x.val) := by
    rw [Nat.gcd_add_self_right]
  rw [h1, h2, h3, h4, Nat.gcd_comm]

private lemma level_mul_two {B : ℕ} [NeZero B] (hB : Odd B) (x : ZMod B) :
    level B (x * 2) = level B x := by
  unfold level
  congr 1
  have hval : (x * 2).val = (x.val * 2) % B := by
    rw [ZMod.val_mul, show (2 : ZMod B) = ((2 : ℕ) : ZMod B) from rfl, ZMod.val_natCast,
      Nat.mul_mod_mod]
  rw [hval, ← Nat.gcd_rec, Nat.gcd_comm]
  have hcop : Nat.Coprime 2 B := Nat.coprime_two_left.mpr hB
  exact hcop.gcd_mul_right_cancel x.val

private lemma projectiveOrderTwo_pos_of_odd {n : ℕ} [NeZero n] (hn : Odd n) :
    0 < projectiveOrderTwo n ∧
      ((2 : ZMod n) ^ projectiveOrderTwo n = 1 ∨ (2 : ZMod n) ^ projectiveOrderTwo n = -1) := by
  change projectiveOrderTwo n ∈
    {m : ℕ | 0 < m ∧ ((2 : ZMod n) ^ m = 1 ∨ (2 : ZMod n) ^ m = -1)}
  apply Nat.sInf_mem
  let u := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hn)
  obtain ⟨k, hk, hpow⟩ := (isOfFinOrder_of_finite u).exists_pow_eq_one
  exact ⟨k, hk, Or.inl (by simpa [u, ZMod.coe_unitOfCoprime] using congrArg Units.val hpow)⟩

private lemma isPeriodicPt_doubleClass_iff {B : ℕ} [NeZero B] {x : ZMod B} (_hx : x ≠ 0) (k : ℕ) :
    (doubleClass (B := B))^[k] (signClass x) = signClass x ↔
      (2 : ZMod (level B x)) ^ k = 1 ∨ (2 : ZMod (level B x)) ^ k = -1 := by
  rw [iterate_doubleClass_signClass, signClass_eq_iff]
  set g := Nat.gcd x.val B
  set n := level B x
  have hgn : g * n = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right x.val B)
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (NeZero.pos B)
  set m := x.val / g
  have hgm : g * m = x.val := Nat.mul_div_cancel' (Nat.gcd_dvd_left x.val B)
  have hcop : Nat.Coprime m n := by
    have h1 := Nat.gcd_div (Nat.gcd_dvd_left x.val B) (Nat.gcd_dvd_right x.val B)
    rw [Nat.div_self hgpos] at h1
    exact h1
  have hpow_ge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hiff1 : x * (2 : ZMod B) ^ k = x ↔ (2 : ZMod n) ^ k = 1 := by
    have h1 : x * (2 : ZMod B) ^ k = x ↔ (((2 ^ k - 1) * x.val : ℕ) : ZMod B) = 0 := by
      rw [Nat.cast_mul, Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        ZMod.natCast_zmod_val, sub_mul, one_mul, sub_eq_zero, mul_comm]
    have h2 : (2 : ZMod n) ^ k = 1 ↔ (((2 ^ k - 1 : ℕ) : ZMod n)) = 0 := by
      rw [Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]
    rw [h1, h2, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
    constructor
    · intro hdvd
      have hdvd' : g * n ∣ g * ((2 ^ k - 1) * m) := by
        have hstep : g * n ∣ (2 ^ k - 1) * (g * m) := by rwa [hgn, hgm]
        simpa [mul_left_comm, mul_comm] using hstep
      exact hcop.symm.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left hgpos.ne').mp hdvd')
    · intro hdvd
      have hstep : g * n ∣ g * ((2 ^ k - 1) * m) :=
        mul_dvd_mul_left g (dvd_mul_of_dvd_left hdvd m)
      have hstep2 : g * n ∣ (2 ^ k - 1) * (g * m) := by simpa [mul_left_comm, mul_comm] using hstep
      rwa [hgn, hgm] at hstep2
  have hiff2 : x * (2 : ZMod B) ^ k = -x ↔ (2 : ZMod n) ^ k = -1 := by
    have h1 : x * (2 : ZMod B) ^ k = -x ↔ (((2 ^ k + 1) * x.val : ℕ) : ZMod B) = 0 := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        ZMod.natCast_zmod_val, add_mul, one_mul, add_eq_zero_iff_eq_neg, mul_comm]
    have h2 : (2 : ZMod n) ^ k = -1 ↔ (((2 ^ k + 1 : ℕ) : ZMod n)) = 0 := by
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, add_eq_zero_iff_eq_neg]
    rw [h1, h2, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
    constructor
    · intro hdvd
      have hdvd' : g * n ∣ g * ((2 ^ k + 1) * m) := by
        have hstep : g * n ∣ (2 ^ k + 1) * (g * m) := by rwa [hgn, hgm]
        simpa [mul_left_comm, mul_comm] using hstep
      exact hcop.symm.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left hgpos.ne').mp hdvd')
    · intro hdvd
      have hstep : g * n ∣ g * ((2 ^ k + 1) * m) :=
        mul_dvd_mul_left g (dvd_mul_of_dvd_left hdvd m)
      have hstep2 : g * n ∣ (2 ^ k + 1) * (g * m) := by simpa [mul_left_comm, mul_comm] using hstep
      rwa [hgn, hgm] at hstep2
  exact or_congr hiff1 hiff2

private lemma minimalPeriod_doubleClass_signClass {B : ℕ} [NeZero B] (hB : Odd B)
    {x : ZMod B} (hx : x ≠ 0) :
    minimalPeriod (doubleClass (B := B)) (signClass x) = projectiveOrderTwo (level B x) := by
  have hn_odd : Odd (level B x) := hB.of_dvd_nat (level_dvd x)
  have : NeZero (level B x) := ⟨(one_lt_level hx).ne_bot⟩
  obtain ⟨hpos, hpow⟩ := projectiveOrderTwo_pos_of_odd hn_odd
  have hper : IsPeriodicPt (doubleClass (B := B)) (projectiveOrderTwo (level B x)) (signClass x) :=
    (isPeriodicPt_doubleClass_iff hx _).mpr hpow
  refine le_antisymm (hper.minimalPeriod_le hpos)
    (Nat.sInf_le ⟨hper.minimalPeriod_pos hpos, ?_⟩)
  exact (isPeriodicPt_doubleClass_iff hx _).mp (iterate_minimalPeriod)

private lemma minimalPeriod_doubleClass_pos {B : ℕ} [NeZero B] (hB : Odd B)
    {C : Finset (ZMod B)} (hC : C ∈ QFinset B) :
    0 < minimalPeriod (doubleClass (B := B)) C := by
  obtain ⟨x, hx, rfl⟩ := mem_QFinset_iff.mp hC
  rw [minimalPeriod_doubleClass_signClass hB hx]
  have hn_odd : Odd (level B x) := hB.of_dvd_nat (level_dvd x)
  have : NeZero (level B x) := ⟨(one_lt_level hx).ne_bot⟩
  exact (projectiveOrderTwo_pos_of_odd hn_odd).1

private lemma mem_QFinset_doubleClass {B : ℕ} [NeZero B] (hB : Odd B)
    {C : Finset (ZMod B)} (hC : C ∈ QFinset B) :
    doubleClass C ∈ QFinset B := by
  obtain ⟨x, hx, rfl⟩ := mem_QFinset_iff.mp hC
  rw [doubleClass_signClass]
  have hu : IsUnit (2 : ZMod B) :=
    (ZMod.isUnit_iff_coprime 2 B).mpr (Nat.coprime_two_left.mpr hB)
  exact mem_QFinset_iff.mpr ⟨x * 2, fun h => hx (hu.mul_left_eq_zero.mp h), rfl⟩

private lemma mem_QFinset_iterate_doubleClass {B : ℕ} [NeZero B] (hB : Odd B)
    {C : Finset (ZMod B)} (hC : C ∈ QFinset B) (k : ℕ) :
    (doubleClass (B := B))^[k] C ∈ QFinset B := by
  induction k with
  | zero => exact hC
  | succ k ih => rw [iterate_succ_apply']; exact mem_QFinset_doubleClass hB ih

/-! ### Orbits of `doubleClass` on `QFinset B` -/

private noncomputable def orbitFinset (B : ℕ) (C : Finset (ZMod B)) :
    Finset (Finset (ZMod B)) :=
  (Finset.range (minimalPeriod (doubleClass (B := B)) C)).image
    (fun k => (doubleClass (B := B))^[k] C)

private lemma card_orbitFinset {B : ℕ} [NeZero B]
    {C : Finset (ZMod B)} :
    (orbitFinset B C).card = minimalPeriod (doubleClass (B := B)) C := by
  rw [orbitFinset, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj heq
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp heq

private lemma mem_orbitFinset_iff {B : ℕ} [NeZero B] (hB : Odd B)
    {C D : Finset (ZMod B)} (hC : C ∈ QFinset B) :
    D ∈ orbitFinset B C ↔ ∃ k : ℕ, (doubleClass (B := B))^[k] C = D := by
  have hpos := minimalPeriod_doubleClass_pos hB hC
  simp only [orbitFinset, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, -, rfl⟩; exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k % minimalPeriod (doubleClass (B := B)) C, Nat.mod_lt _ hpos, ?_⟩
    exact iterate_mod_minimalPeriod_eq

private lemma self_mem_orbitFinset {B : ℕ} [NeZero B] (hB : Odd B)
    {C : Finset (ZMod B)} (hC : C ∈ QFinset B) :
    C ∈ orbitFinset B C :=
  (mem_orbitFinset_iff hB hC).mpr ⟨0, rfl⟩

private lemma orbitFinset_subset_QFinset {B : ℕ} [NeZero B] (hB : Odd B)
    {C : Finset (ZMod B)} (hC : C ∈ QFinset B) :
    orbitFinset B C ⊆ QFinset B := by
  intro D hD
  obtain ⟨k, rfl⟩ := (mem_orbitFinset_iff hB hC).mp hD
  exact mem_QFinset_iterate_doubleClass hB hC k

private lemma orbitFinset_eq_of_mem {B : ℕ} [NeZero B] (hB : Odd B)
    {C D : Finset (ZMod B)} (hC : C ∈ QFinset B) (hD : D ∈ orbitFinset B C) :
    orbitFinset B D = orbitFinset B C := by
  have hD' : D ∈ QFinset B := orbitFinset_subset_QFinset hB hC hD
  obtain ⟨k, rfl⟩ := (mem_orbitFinset_iff hB hC).mp hD
  have hpos := minimalPeriod_doubleClass_pos hB hC
  have hper : IsPeriodicPt (doubleClass (B := B))
      (minimalPeriod (doubleClass (B := B)) C) C := isPeriodicPt_minimalPeriod _ _
  ext E
  rw [mem_orbitFinset_iff hB hD', mem_orbitFinset_iff hB hC]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j + k, by rw [iterate_add_apply]⟩
  · rintro ⟨j, rfl⟩
    let p := minimalPeriod (doubleClass (B := B)) C
    let r := (p - k % p + j) % p
    refine ⟨r, ?_⟩
    rw [← iterate_add_apply]
    have hmod : (r + k) % p = j % p := by
      have hkp : k % p < p := Nat.mod_lt _ hpos
      have h1 : (p - k % p + j + k) % p = j % p := by
        have hk : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
        calc (p - k % p + j + k) % p
            = (p - k % p + j + (p * (k / p) + k % p)) % p := by rw [← hk]
          _ = (j + p * (k / p + 1)) % p := by
              congr 1
              have hle : k % p ≤ p := hkp.le
              have hmul : p * (k / p + 1) = p * (k / p) + p := by ring
              omega
          _ = j % p := by rw [Nat.add_mul_mod_self_left]
      calc (r + k) % p = ((p - k % p + j) % p + k) % p := rfl
        _ = (p - k % p + j + k) % p := by rw [Nat.mod_add_mod]
        _ = j % p := h1
    rw [← iterate_mod_minimalPeriod_eq (n := r + k),
        ← iterate_mod_minimalPeriod_eq (n := j)]
    exact congrArg (fun t => (doubleClass (B := B))^[t] C) hmod

private lemma disjoint_orbitFinset_of_ne {B : ℕ} [NeZero B] (hB : Odd B)
    {C₁ C₂ : Finset (ZMod B)} (h₁ : C₁ ∈ QFinset B) (h₂ : C₂ ∈ QFinset B)
    (hne : orbitFinset B C₁ ≠ orbitFinset B C₂) :
    Disjoint (orbitFinset B C₁) (orbitFinset B C₂) := by
  rw [Finset.disjoint_left]
  intro D hD₁ hD₂
  exact hne ((orbitFinset_eq_of_mem hB h₁ hD₁).symm.trans (orbitFinset_eq_of_mem hB h₂ hD₂))

private noncomputable def allOrbits (B : ℕ) [NeZero B] : Finset (Finset (Finset (ZMod B))) :=
  (QFinset B).image (orbitFinset B)

private noncomputable def orbitsOfLen (B a : ℕ) [NeZero B] :
    Finset (Finset (Finset (ZMod B))) :=
  (allOrbits B).filter fun O => O.card = a

/-! ### Counting orbits of length `a`: `(orbitsOfLen B a).card = μ a` -/

private lemma card_level_eq_totient {B n : ℕ} [NeZero B] (hn_dvd : n ∣ B) (hn1 : 1 < n) :
    (Finset.univ.filter fun x : ZMod B => x ≠ 0 ∧ level B x = n).card = n.totient := by
  classical
  have hBpos : 0 < B := NeZero.pos B
  have hnpos : 0 < n := by omega
  let q := B / n
  have hqn : q * n = B := Nat.div_mul_cancel hn_dvd
  have hqpos : 0 < q := by
    by_contra h
    push Not at h
    have hq0 : q = 0 := Nat.eq_zero_of_le_zero h
    rw [hq0, zero_mul] at hqn
    omega
  rw [Nat.totient]
  refine Finset.card_bij (fun x _ => x.val / q) ?_ ?_ ?_
  · intro x hx
    obtain ⟨-, hxne, hlev⟩ := Finset.mem_filter.mp hx
    have hgcd_eq : Nat.gcd x.val B = q := by
      have h1 : Nat.gcd x.val B * n = B := hlev ▸ Nat.mul_div_cancel' (Nat.gcd_dvd_right x.val B)
      exact Nat.eq_of_mul_eq_mul_right hnpos (h1.trans hqn.symm)
    have hqdvd : q ∣ x.val := hgcd_eq ▸ Nat.gcd_dvd_left x.val B
    have hlt : x.val / q < n := by
      have hxlt : x.val < q * n := hqn.symm ▸ ZMod.val_lt x
      exact Nat.div_lt_of_lt_mul hxlt
    have hcop : n.Coprime (x.val / q) := by
      have h := Nat.gcd_div (Nat.gcd_dvd_left x.val B) (Nat.gcd_dvd_right x.val B)
      rw [hgcd_eq, Nat.div_self hqpos] at h
      have hBq : B / q = n := by rw [← hqn, Nat.mul_div_cancel_left n hqpos]
      rw [hBq, Nat.gcd_comm] at h
      exact h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hcop⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨-, -, hlev₁⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨-, -, hlev₂⟩ := Finset.mem_filter.mp hx₂
    have hg₁ : Nat.gcd x₁.val B = q := by
      have h1 : Nat.gcd x₁.val B * n = B := by
        rw [← hlev₁]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right x₁.val B)
      exact Nat.eq_of_mul_eq_mul_right hnpos (h1.trans hqn.symm)
    have hg₂ : Nat.gcd x₂.val B = q := by
      have h2 : Nat.gcd x₂.val B * n = B := by
        rw [← hlev₂]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right x₂.val B)
      exact Nat.eq_of_mul_eq_mul_right hnpos (h2.trans hqn.symm)
    have hval : x₁.val = x₂.val := by
      have h1 : q * (x₁.val / q) = x₁.val :=
        Nat.mul_div_cancel' (hg₁ ▸ Nat.gcd_dvd_left x₁.val B)
      have h2 : q * (x₂.val / q) = x₂.val :=
        Nat.mul_div_cancel' (hg₂ ▸ Nat.gcd_dvd_left x₂.val B)
      rw [← h1, ← h2, heq]
    exact ZMod.val_injective B hval
  · intro m hm
    obtain ⟨hmlt, hcop⟩ := Finset.mem_filter.mp hm
    rw [Finset.mem_range] at hmlt
    have hmpos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, Nat.coprime_zero_right] at hcop
      omega
    have hqmlt : q * m < B := by
      rw [← hqn]; exact Nat.mul_lt_mul_of_pos_left hmlt hqpos
    let x : ZMod B := ((q * m : ℕ) : ZMod B)
    have hxval : x.val = q * m := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hqmlt]
    have hxne : x ≠ 0 := by
      intro h0
      have := (ZMod.val_eq_zero x).mpr h0
      rw [hxval] at this
      exact (Nat.mul_pos hqpos hmpos).ne' this
    have hgcd : Nat.gcd x.val B = q := by
      rw [hxval, ← hqn, Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one]
    have hlev : level B x = n := by
      unfold level; rw [hgcd, ← hqn, Nat.mul_div_cancel_left n hqpos]
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxne, hlev⟩, ?_⟩
    rw [hxval, Nat.mul_div_cancel_left m hqpos]

private lemma card_orbitsOfLen_eq {B a : ℕ} [NeZero B] (hB : Odd B) :
    (orbitsOfLen B a).card =
      ∑ n ∈ B.divisors with 1 < n ∧ projectiveOrderTwo n = a, n.totient / (2 * a) := by
  classical
  let levC (C : Finset (ZMod B)) : ℕ :=
    if h : ∃ x ∈ C, x ≠ 0 then level B (Classical.choose h) else 0
  have hlevC_sign {x : ZMod B} (hx : x ≠ 0) : levC (signClass x) = level B x := by
    have hex : ∃ y ∈ signClass x, y ≠ 0 := ⟨x, Finset.mem_insert_self _ _, hx⟩
    simp only [levC, hex, ↓reduceDIte]
    have hy := Classical.choose_spec hex
    rcases Finset.mem_insert.mp hy.1 with h1 | h2
    · rw [h1]
    · rw [Finset.mem_singleton.mp h2, level_neg hx]
  let Qn (n : ℕ) : Finset (Finset (ZMod B)) := (QFinset B).filter fun C => levC C = n
  let On (n : ℕ) : Finset (Finset (Finset (ZMod B))) := (Qn n).image (orbitFinset B)
  -- For each divisor n > 1 of B, On n has card n.totient / (2 * λ(n)).
  have hOn_card : ∀ n ∈ B.divisors, 1 < n →
      (On n).card = n.totient / (2 * projectiveOrderTwo n) := by
    intro n hn hn1
    have hn_dvd : n ∣ B := Nat.dvd_of_mem_divisors hn
    have hn_odd : Odd n := hB.of_dvd_nat hn_dvd
    have : NeZero n := ⟨by omega⟩
    have hlam_pos : 0 < projectiveOrderTwo n := (projectiveOrderTwo_pos_of_odd hn_odd).1
    -- Step 1: 2 * (Qn n).card = n.totient.
    have hX_eq : (Finset.univ.filter fun x : ZMod B => x ≠ 0 ∧ level B x = n) =
        (Qn n).biUnion id := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, id, Qn]
      constructor
      · rintro ⟨hxne, hlev⟩
        refine ⟨signClass x, ⟨mem_QFinset_iff.mpr ⟨x, hxne, rfl⟩, ?_⟩,
          Finset.mem_insert_self _ _⟩
        rw [hlevC_sign hxne, hlev]
      · rintro ⟨C, ⟨hCQ, hClev⟩, hxC⟩
        obtain ⟨y, hyne, rfl⟩ := mem_QFinset_iff.mp hCQ
        rw [hlevC_sign hyne] at hClev
        rcases Finset.mem_insert.mp hxC with rfl | h2
        · exact ⟨hyne, hClev⟩
        · rw [Finset.mem_singleton.mp h2]
          exact ⟨neg_ne_zero.mpr hyne, by rw [level_neg hyne, hClev]⟩
    have hQ_disj : Set.PairwiseDisjoint (Qn n : Set (Finset (ZMod B))) id := by
      intro C₁ hC₁ C₂ hC₂ hne
      change Disjoint C₁ C₂
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨y₁, hy₁, rfl⟩ := mem_QFinset_iff.mp (Finset.mem_filter.mp hC₁).1
      obtain ⟨y₂, hy₂, rfl⟩ := mem_QFinset_iff.mp (Finset.mem_filter.mp hC₂).1
      have heq : signClass y₁ = signClass y₂ := by
        rcases Finset.mem_insert.mp hx₁ with rfl | h1
        · rcases Finset.mem_insert.mp hx₂ with rfl | h2
          · rfl
          · rw [Finset.mem_singleton.mp h2]; exact signClass_eq_iff.mpr (Or.inr rfl)
        · rw [Finset.mem_singleton.mp h1] at hx₂
          rcases Finset.mem_insert.mp hx₂ with h2 | h2
          · rw [← h2]; exact signClass_eq_iff.mpr (Or.inr (neg_neg y₁).symm)
          · rw [neg_inj.mp (Finset.mem_singleton.mp h2)]
      exact hne heq
    have h2Q : 2 * (Qn n).card = n.totient := by
      rw [← card_level_eq_totient hn_dvd hn1, hX_eq, Finset.card_biUnion hQ_disj]
      have hcard2 : ∀ C ∈ Qn n, C.card = 2 := by
        intro C hC
        obtain ⟨y, hy, rfl⟩ := mem_QFinset_iff.mp (Finset.mem_filter.mp hC).1
        exact card_signClass hB hy
      change 2 * (Qn n).card = ∑ C ∈ Qn n, C.card
      rw [Finset.sum_congr rfl fun C hC => hcard2 C hC, Finset.sum_const, smul_eq_mul, mul_comm]
    -- Step 2: Qn n = (On n).biUnion id, each orbit has card projectiveOrderTwo n.
    have hQn_eq : Qn n = (On n).biUnion id := by
      ext C
      simp only [Finset.mem_biUnion, id, On, Finset.mem_image]
      constructor
      · intro hC
        have hCQ := (Finset.mem_filter.mp hC).1
        exact ⟨orbitFinset B C, ⟨C, hC, rfl⟩, self_mem_orbitFinset hB hCQ⟩
      · rintro ⟨_, ⟨D, hD, rfl⟩, hCD⟩
        have hDQ := (Finset.mem_filter.mp hD).1
        have hDlev := (Finset.mem_filter.mp hD).2
        have hCQ : C ∈ QFinset B := orbitFinset_subset_QFinset hB hDQ hCD
        obtain ⟨k, rfl⟩ := (mem_orbitFinset_iff hB hDQ).mp hCD
        obtain ⟨y, hy, rfl⟩ := mem_QFinset_iff.mp hDQ
        rw [hlevC_sign hy] at hDlev
        rw [iterate_doubleClass_signClass] at hCQ ⊢
        have hu : IsUnit ((2 : ZMod B) ^ k) :=
          ((ZMod.isUnit_iff_coprime 2 B).mpr (Nat.coprime_two_left.mpr hB)).pow k
        have hne0 : y * (2 : ZMod B) ^ k ≠ 0 := fun h => hy (hu.mul_left_eq_zero.mp h)
        refine Finset.mem_filter.mpr ⟨hCQ, ?_⟩
        rw [hlevC_sign hne0]
        have hlev_pow : ∀ j : ℕ, level B (y * (2 : ZMod B) ^ j) = level B y := by
          intro j
          induction j with
          | zero => simp
          | succ j ih => rw [pow_succ, ← mul_assoc, level_mul_two hB, ih]
        rw [hlev_pow k, hDlev]
    have hOn_disj : Set.PairwiseDisjoint (On n : Set (Finset (Finset (ZMod B)))) id := by
      intro O₁ hO₁ O₂ hO₂ hne
      obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hO₁
      obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hO₂
      exact disjoint_orbitFinset_of_ne hB (Finset.mem_filter.mp hC₁).1
        (Finset.mem_filter.mp hC₂).1 hne
    have hOn_card_each : ∀ O ∈ On n, O.card = projectiveOrderTwo n := by
      intro O hO
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hO
      have hCQ := (Finset.mem_filter.mp hC).1
      have hClev := (Finset.mem_filter.mp hC).2
      obtain ⟨y, hy, rfl⟩ := mem_QFinset_iff.mp hCQ
      rw [hlevC_sign hy] at hClev
      rw [card_orbitFinset, minimalPeriod_doubleClass_signClass hB hy, hClev]
    have hQ_mul : (On n).card * projectiveOrderTwo n = (Qn n).card := by
      rw [hQn_eq, Finset.card_biUnion hOn_disj]
      change (On n).card * projectiveOrderTwo n = ∑ O ∈ On n, O.card
      rw [Finset.sum_congr rfl fun O hO => hOn_card_each O hO, Finset.sum_const, smul_eq_mul]
    have htot : (On n).card * (2 * projectiveOrderTwo n) = n.totient := by
      linarith
    rw [← htot, Nat.mul_div_cancel _ (by omega : 0 < 2 * projectiveOrderTwo n)]
  -- Step 3: orbitsOfLen B a is the disjoint biUnion of On n over n ∣ B with 1 < n ∧ λ(n) = a.
  have horb_eq : orbitsOfLen B a =
      (B.divisors.filter fun n => 1 < n ∧ projectiveOrderTwo n = a).biUnion On := by
    ext O
    simp only [orbitsOfLen, allOrbits, Finset.mem_filter, Finset.mem_image,
      Finset.mem_biUnion, On, Qn]
    constructor
    · rintro ⟨⟨C, hCQ, rfl⟩, hcard⟩
      obtain ⟨x, hx, rfl⟩ := mem_QFinset_iff.mp hCQ
      have hcard' : projectiveOrderTwo (level B x) = a := by
        rw [← minimalPeriod_doubleClass_signClass hB hx, ← card_orbitFinset, hcard]
      refine ⟨level B x, ⟨Nat.mem_divisors.mpr ⟨level_dvd x, NeZero.ne B⟩,
        one_lt_level hx, hcard'⟩, signClass x, ⟨hCQ, hlevC_sign hx⟩, rfl⟩
    · rintro ⟨n, ⟨hn, hn1, hlam⟩, C, ⟨hCQ, hClev⟩, rfl⟩
      obtain ⟨x, hx, rfl⟩ := mem_QFinset_iff.mp hCQ
      rw [hlevC_sign hx] at hClev
      refine ⟨⟨signClass x, hCQ, rfl⟩, ?_⟩
      rw [card_orbitFinset, minimalPeriod_doubleClass_signClass hB hx, hClev, hlam]
  have hdisj : Set.PairwiseDisjoint
      ((B.divisors.filter fun n => 1 < n ∧ projectiveOrderTwo n = a) : Set ℕ) On := by
    intro n₁ hn₁ n₂ hn₂ hne
    change Disjoint (On n₁) (On n₂)
    rw [Finset.disjoint_left]
    intro O hO₁ hO₂
    obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hO₁
    obtain ⟨C₂, hC₂, heq⟩ := Finset.mem_image.mp hO₂
    have hC₁Q := (Finset.mem_filter.mp hC₁).1
    have hC₂Q := (Finset.mem_filter.mp hC₂).1
    have hmem : C₂ ∈ orbitFinset B C₁ := heq ▸ self_mem_orbitFinset hB hC₂Q
    obtain ⟨k, hk⟩ := (mem_orbitFinset_iff hB hC₁Q).mp hmem
    obtain ⟨y₁, hy₁, rfl⟩ := mem_QFinset_iff.mp hC₁Q
    obtain ⟨y₂, hy₂, rfl⟩ := mem_QFinset_iff.mp hC₂Q
    have hlev1 : level B y₁ = n₁ := (hlevC_sign hy₁) ▸ (Finset.mem_filter.mp hC₁).2
    have hlev2 : level B y₂ = n₂ := (hlevC_sign hy₂) ▸ (Finset.mem_filter.mp hC₂).2
    rw [iterate_doubleClass_signClass, signClass_eq_iff] at hk
    have hlev_pow : ∀ j : ℕ, level B (y₁ * (2 : ZMod B) ^ j) = level B y₁ := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, ← mul_assoc, level_mul_two hB, ih]
    have h12 : level B y₁ = level B y₂ := by
      rcases hk with h | h
      · rw [← h, hlev_pow k]
      · rw [← level_neg hy₂, ← h, hlev_pow k]
    exact hne (hlev1.symm.trans (h12.trans hlev2))
  rw [horb_eq, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hndiv, hn1, hlam⟩ := Finset.mem_filter.mp hn
  rw [hOn_card n hndiv hn1, hlam]

/-! ### Minimal period of an unordered pair `{C₁, C₂}` under `doublePair` -/

private lemma doubleClass_iterate_eq_iff {B : ℕ} [NeZero B] (hB : Odd B)
    {C : Finset (ZMod B)} (hC : C ∈ QFinset B) (i j : ℕ) :
    (doubleClass (B := B))^[i] C = (doubleClass (B := B))^[j] C ↔
      i ≡ j [MOD minimalPeriod (doubleClass (B := B)) C] := by
  have hpos := minimalPeriod_doubleClass_pos hB hC
  change _ ↔ i % minimalPeriod (doubleClass (B := B)) C =
      j % minimalPeriod (doubleClass (B := B)) C
  rw [← iterate_mod_minimalPeriod_eq (n := i), ← iterate_mod_minimalPeriod_eq (n := j)]
  exact iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos)

private lemma minimalPeriod_doublePair_sameOrbit {B : ℕ} [NeZero B] (hB : Odd B)
    {C : Finset (ZMod B)} (hC : C ∈ QFinset B) {i j : ℕ}
    (hi : i < j) (hj : j < minimalPeriod (doubleClass (B := B)) C) :
    minimalPeriod (doublePair (B := B))
        {(doubleClass (B := B))^[i] C, (doubleClass (B := B))^[j] C} =
      if 2 * (j - i) = minimalPeriod (doubleClass (B := B)) C then
        minimalPeriod (doubleClass (B := B)) C / 2
      else minimalPeriod (doubleClass (B := B)) C := by
  set a := minimalPeriod (doubleClass (B := B)) C
  set S : Finset (Finset (ZMod B)) :=
    {(doubleClass (B := B))^[i] C, (doubleClass (B := B))^[j] C}
  have hne : ¬ i ≡ j [MOD a] := by
    change i % a ≠ j % a
    rw [Nat.mod_eq_of_lt (lt_trans hi hj), Nat.mod_eq_of_lt hj]
    omega
  have hper_iff : ∀ k : ℕ, IsPeriodicPt (doublePair (B := B)) k S ↔
      a ∣ k ∨ (2 * (j - i) = a ∧ k % a = j - i) := by
    intro k
    change (doublePair (B := B))^[k] S = S ↔ _
    rw [iterate_doublePair]
    simp only [S, Finset.image_insert, Finset.image_singleton, ← iterate_add_apply]
    have hpair_iff :
        ({(doubleClass (B := B))^[k + i] C, (doubleClass (B := B))^[k + j] C} :
            Finset (Finset (ZMod B))) =
          {(doubleClass (B := B))^[i] C, (doubleClass (B := B))^[j] C} ↔
          ((k + i ≡ i [MOD a] ∧ k + j ≡ j [MOD a]) ∨
            (k + i ≡ j [MOD a] ∧ k + j ≡ i [MOD a])) := by
      constructor
      · intro h
        have h1 : (doubleClass (B := B))^[k + i] C ∈
            ({(doubleClass (B := B))^[i] C, (doubleClass (B := B))^[j] C} :
              Finset (Finset (ZMod B))) := h ▸ Finset.mem_insert_self _ _
        have h2 : (doubleClass (B := B))^[k + j] C ∈
            ({(doubleClass (B := B))^[i] C, (doubleClass (B := B))^[j] C} :
              Finset (Finset (ZMod B))) :=
          h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton,
          doubleClass_iterate_eq_iff hB hC] at h1 h2
        rcases h1 with h1i | h1j
        · left
          refine ⟨h1i, h2.resolve_left fun h2i => ?_⟩
          have hk0 : k ≡ 0 [MOD a] := Nat.ModEq.add_right_cancel' i (by simpa [zero_add] using h1i)
          have := (hk0.add_right j).symm.trans h2i
          exact hne (by simpa [zero_add] using this.symm)
        · right
          refine ⟨h1j, h2.resolve_right fun h2j => ?_⟩
          have hk0 : k ≡ 0 [MOD a] := Nat.ModEq.add_right_cancel' j (by simpa [zero_add] using h2j)
          have := (hk0.add_right i).symm.trans h1j
          exact hne (by simpa [zero_add] using this)
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rw [(doubleClass_iterate_eq_iff hB hC _ _).mpr h1,
              (doubleClass_iterate_eq_iff hB hC _ _).mpr h2]
        · rw [(doubleClass_iterate_eq_iff hB hC _ _).mpr h1,
              (doubleClass_iterate_eq_iff hB hC _ _).mpr h2, Finset.pair_comm]
    rw [hpair_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
      · left
        have hk0 : k ≡ 0 [MOD a] := Nat.ModEq.add_right_cancel' i (by simpa [zero_add] using h1)
        exact Nat.dvd_of_mod_eq_zero hk0
      · right
        have hk1 : k ≡ j - i [MOD a] := by
          have h1' : k + i ≡ (j - i) + i [MOD a] := by rwa [Nat.sub_add_cancel hi.le]
          exact Nat.ModEq.add_right_cancel' i h1'
        have hk2 : k + (j - i) ≡ 0 [MOD a] := by
          have h2' : (k + (j - i)) + i ≡ 0 + i [MOD a] := by
            simpa [Nat.add_assoc, Nat.sub_add_cancel hi.le] using h2
          exact Nat.ModEq.add_right_cancel' i h2'
        have h2ji : 2 * (j - i) ≡ 0 [MOD a] := by
          have := (hk1.add_right (j - i)).symm.trans hk2
          simpa [two_mul] using this
        have hdvd : a ∣ 2 * (j - i) := Nat.dvd_of_mod_eq_zero h2ji
        have hlt2 : 2 * (j - i) < 2 * a := by omega
        have hpos2 : 0 < 2 * (j - i) := by omega
        obtain ⟨q, hq⟩ := hdvd
        have hq1 : q = 1 := by
          have : q < 2 := by nlinarith
          have : 0 < q := by nlinarith
          omega
        have haeq : 2 * (j - i) = a := by rw [hq, hq1, mul_one]
        have hmod : k % a = j - i := by
          have hmod' : k % a = (j - i) % a := hk1
          rwa [Nat.mod_eq_of_lt (by omega : j - i < a)] at hmod'
        exact ⟨haeq, hmod⟩
    · rintro (hdvd | ⟨haeq, hmod⟩)
      · left
        have hk0 : k ≡ 0 [MOD a] := Nat.modEq_zero_iff_dvd.mpr hdvd
        exact ⟨by simpa using hk0.add_right i, by simpa using hk0.add_right j⟩
      · right
        have hk1 : k ≡ j - i [MOD a] := by
          change k % a = (j - i) % a
          rw [hmod, Nat.mod_eq_of_lt (by omega)]
        refine ⟨?_, ?_⟩
        · simpa [Nat.sub_add_cancel hi.le] using hk1.add_right i
        · have h1 : k + j ≡ (j - i) + j [MOD a] := hk1.add_right j
          have h2 : (j - i) + j = i + a := by omega
          rw [h2] at h1
          exact h1.trans (by simp [Nat.ModEq])
  split_ifs with hhalf
  · have hpos : 0 < a / 2 := by omega
    have hper : IsPeriodicPt (doublePair (B := B)) (a / 2) S :=
      (hper_iff (a / 2)).mpr (Or.inr ⟨hhalf, by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩)
    refine le_antisymm (hper.minimalPeriod_le hpos) ?_
    have hm_pos : 0 < minimalPeriod (doublePair (B := B)) S := hper.minimalPeriod_pos hpos
    rcases (hper_iff _).mp (isPeriodicPt_minimalPeriod _ _) with hdvd | ⟨_, hmod⟩
    · have := Nat.le_of_dvd hm_pos hdvd; omega
    · have hle : j - i ≤ minimalPeriod (doublePair (B := B)) S := by
        rw [← hmod]; exact Nat.mod_le _ _
      omega
  · have hpos : 0 < a := by omega
    have hper : IsPeriodicPt (doublePair (B := B)) a S :=
      (hper_iff a).mpr (Or.inl dvd_rfl)
    refine le_antisymm (hper.minimalPeriod_le hpos) ?_
    have hm_pos : 0 < minimalPeriod (doublePair (B := B)) S := hper.minimalPeriod_pos hpos
    rcases (hper_iff _).mp (isPeriodicPt_minimalPeriod _ _) with hdvd | ⟨haeq, _⟩
    · exact Nat.le_of_dvd hm_pos hdvd
    · exact absurd haeq hhalf

private lemma minimalPeriod_doublePair_diffOrbit {B : ℕ} [NeZero B] (hB : Odd B)
    {C₁ C₂ : Finset (ZMod B)} (h₁ : C₁ ∈ QFinset B) (h₂ : C₂ ∈ QFinset B)
    (hdiff : orbitFinset B C₁ ≠ orbitFinset B C₂) :
    minimalPeriod (doublePair (B := B)) {C₁, C₂} =
      Nat.lcm (minimalPeriod (doubleClass (B := B)) C₁)
        (minimalPeriod (doubleClass (B := B)) C₂) := by
  set a := minimalPeriod (doubleClass (B := B)) C₁
  set b := minimalPeriod (doubleClass (B := B)) C₂
  have ha : 0 < a := minimalPeriod_doubleClass_pos hB h₁
  have hb : 0 < b := minimalPeriod_doubleClass_pos hB h₂
  have hdisj : Disjoint (orbitFinset B C₁) (orbitFinset B C₂) :=
    disjoint_orbitFinset_of_ne hB h₁ h₂ hdiff
  have hper_iff : ∀ k : ℕ, IsPeriodicPt (doublePair (B := B)) k {C₁, C₂} ↔
      Nat.lcm a b ∣ k := by
    intro k
    change (doublePair (B := B))^[k] {C₁, C₂} = {C₁, C₂} ↔ _
    rw [iterate_doublePair, Finset.image_insert, Finset.image_singleton, Nat.lcm_dvd_iff]
    constructor
    · intro h
      have hmem1 : (doubleClass (B := B))^[k] C₁ ∈ ({C₁, C₂} : Finset (Finset (ZMod B))) :=
        h ▸ Finset.mem_insert_self _ _
      have hmem2 : (doubleClass (B := B))^[k] C₂ ∈ ({C₁, C₂} : Finset (Finset (ZMod B))) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hne1 : (doubleClass (B := B))^[k] C₁ ≠ C₂ := fun heq => by
        have hm1 : (doubleClass (B := B))^[k] C₁ ∈ orbitFinset B C₁ :=
          (mem_orbitFinset_iff hB h₁).mpr ⟨k, rfl⟩
        rw [heq] at hm1
        exact Finset.disjoint_left.mp hdisj hm1 (self_mem_orbitFinset hB h₂)
      have hne2 : (doubleClass (B := B))^[k] C₂ ≠ C₁ := fun heq => by
        have hm2 : (doubleClass (B := B))^[k] C₂ ∈ orbitFinset B C₂ :=
          (mem_orbitFinset_iff hB h₂).mpr ⟨k, rfl⟩
        rw [heq] at hm2
        exact Finset.disjoint_left.mp hdisj (self_mem_orbitFinset hB h₁) hm2
      have heq1 : (doubleClass (B := B))^[k] C₁ = C₁ := by
        simpa [hne1] using hmem1
      have heq2 : (doubleClass (B := B))^[k] C₂ = C₂ := by
        simpa [hne2] using hmem2
      exact ⟨IsPeriodicPt.minimalPeriod_dvd heq1, IsPeriodicPt.minimalPeriod_dvd heq2⟩
    · rintro ⟨hd1, hd2⟩
      have heq1 : (doubleClass (B := B))^[k] C₁ = C₁ :=
        (isPeriodicPt_minimalPeriod _ _).trans_dvd hd1
      have heq2 : (doubleClass (B := B))^[k] C₂ = C₂ :=
        (isPeriodicPt_minimalPeriod _ _).trans_dvd hd2
      rw [heq1, heq2]
  have hlcm_pos : 0 < Nat.lcm a b := Nat.lcm_pos ha hb
  have hper : IsPeriodicPt (doublePair (B := B)) (Nat.lcm a b) {C₁, C₂} :=
    (hper_iff _).mpr dvd_rfl
  refine le_antisymm (hper.minimalPeriod_le hlcm_pos) ?_
  have hm_pos := hper.minimalPeriod_pos hlcm_pos
  exact Nat.le_of_dvd hm_pos ((hper_iff _).mp (isPeriodicPt_minimalPeriod _ _))

/-! ### Counting same-orbit pairs and different-orbit pairs -/

private lemma card_sameOrbit_pairs_for_orbit {B : ℕ} [NeZero B] (hB : Odd B)
    {O : Finset (Finset (ZMod B))} (hO : O ∈ allOrbits B) {L : ℕ} (hL : 0 < L) :
    ((O.powersetCard 2).filter fun S => minimalPeriod (doublePair (B := B)) S = L).card =
      (if O.card = L then L * ((L - 1) / 2) else 0) +
        (if O.card = 2 * L then L else 0) := by
  classical
  obtain ⟨C, hCQ, rfl⟩ := Finset.mem_image.mp hO
  set a := minimalPeriod (doubleClass (B := B)) C
  have hcardO : (orbitFinset B C).card = a := card_orbitFinset
  rw [hcardO]
  -- Biject O.powersetCard 2 with I := {(i, j) ∈ range a ×ˢ range a | i < j}.
  let I : Finset (ℕ × ℕ) := (Finset.range a ×ˢ Finset.range a).filter fun p => p.1 < p.2
  let pairOf : ℕ × ℕ → Finset (Finset (ZMod B)) :=
    fun p => {(doubleClass (B := B))^[p.1] C, (doubleClass (B := B))^[p.2] C}
  have hbij : ((orbitFinset B C).powersetCard 2).filter
        (fun S => minimalPeriod (doublePair (B := B)) S = L) =
      (I.filter fun p => (if 2 * (p.2 - p.1) = a then a / 2 else a) = L).image pairOf := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image, I]
    constructor
    · rintro ⟨⟨hsub, hcard2⟩, hper⟩
      obtain ⟨D₁, D₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard2
      have hD₁ : D₁ ∈ orbitFinset B C := hsub (Finset.mem_insert_self _ _)
      have hD₂ : D₂ ∈ orbitFinset B C :=
        hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hD₁
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hD₂
      rw [Finset.mem_range] at hi hj
      have hij : i ≠ j := fun h => hne (by rw [h])
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine ⟨(i, j), ⟨⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩, hlt⟩, ?_⟩, rfl⟩
        rw [← minimalPeriod_doublePair_sameOrbit hB hCQ hlt hj, hper]
      · refine ⟨(j, i), ⟨⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hi⟩, hgt⟩, ?_⟩,
          Finset.pair_comm _ _⟩
        rw [← minimalPeriod_doublePair_sameOrbit hB hCQ hgt hi, Finset.pair_comm, hper]
    · rintro ⟨⟨i, j⟩, ⟨⟨hp, hlt⟩, hcond⟩, rfl⟩
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
      rw [Finset.mem_range] at hi hj
      have hne : (doubleClass (B := B))^[i] C ≠ (doubleClass (B := B))^[j] C := fun heq =>
        hlt.ne ((iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp heq)
      refine ⟨⟨?_, Finset.card_pair hne⟩, ?_⟩
      · intro D hD
        rcases Finset.mem_insert.mp hD with rfl | h2
        · exact (mem_orbitFinset_iff hB hCQ).mpr ⟨i, rfl⟩
        · rw [Finset.mem_singleton.mp h2]; exact (mem_orbitFinset_iff hB hCQ).mpr ⟨j, rfl⟩
      · rw [minimalPeriod_doublePair_sameOrbit hB hCQ hlt hj, hcond]
  have hinj : Set.InjOn pairOf (I : Set (ℕ × ℕ)) := by
    intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
    obtain ⟨hp₁, hlt₁⟩ := Finset.mem_filter.mp h₁
    obtain ⟨hp₂, hlt₂⟩ := Finset.mem_filter.mp h₂
    obtain ⟨hi₁, hj₁⟩ := Finset.mem_product.mp hp₁
    obtain ⟨hi₂, hj₂⟩ := Finset.mem_product.mp hp₂
    rw [Finset.mem_range] at hi₁ hj₁ hi₂ hj₂
    have hmem1 : (doubleClass (B := B))^[i₁] C ∈ pairOf (i₂, j₂) :=
      heq ▸ Finset.mem_insert_self _ _
    have hmem2 : (doubleClass (B := B))^[j₁] C ∈ pairOf (i₂, j₂) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with h1 | h1
    · have hi : i₁ = i₂ := (iterate_eq_iterate_iff_of_lt_minimalPeriod hi₁ hi₂).mp h1
      rcases hmem2 with h2 | h2
      · have hj : j₁ = i₂ := (iterate_eq_iterate_iff_of_lt_minimalPeriod hj₁ hi₂).mp h2
        omega
      · exact Prod.ext hi ((iterate_eq_iterate_iff_of_lt_minimalPeriod hj₁ hj₂).mp h2)
    · have hi : i₁ = j₂ := (iterate_eq_iterate_iff_of_lt_minimalPeriod hi₁ hj₂).mp h1
      rcases hmem2 with h2 | h2
      · have hj : j₁ = i₂ := (iterate_eq_iterate_iff_of_lt_minimalPeriod hj₁ hi₂).mp h2
        omega
      · have hj : j₁ = j₂ := (iterate_eq_iterate_iff_of_lt_minimalPeriod hj₁ hj₂).mp h2
        omega
  rw [hbij, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ I))]
  -- Now count I.filter (fun p => (if 2 * (p.2 - p.1) = a then a / 2 else a) = L).
  have hI_card : I.card = a * (a - 1) / 2 := by
    have h1 : I.card = ((Finset.range a).powersetCard 2).card := by
      refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset ℕ)) ?_ ?_ ?_
      · intro ⟨i, j⟩ hp
        obtain ⟨hij, hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
        refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hlt.ne⟩
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | h2
        · exact hi
        · rwa [Finset.mem_singleton.mp h2]
      · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
        have hlt₁ := (Finset.mem_filter.mp h₁).2
        have hlt₂ := (Finset.mem_filter.mp h₂).2
        have h1 : i₁ ∈ ({i₂, j₂} : Finset ℕ) := heq ▸ Finset.mem_insert_self _ _
        have h2 : j₁ ∈ ({i₂, j₂} : Finset ℕ) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        exact Prod.ext (by omega) (by omega)
      · intro s hs
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
        obtain ⟨i, j, hne, rfl⟩ := Finset.card_eq_two.mp hcard
        have hi := hsub (Finset.mem_insert_self _ _)
        have hj := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hlt⟩, rfl⟩
        · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hi⟩, hgt⟩,
            Finset.pair_comm _ _⟩
    rw [h1, Finset.card_powersetCard, Finset.card_range, Nat.choose_two_right]
  have hanti_card : (I.filter fun p => 2 * (p.2 - p.1) = a).card =
      if Even a then a / 2 else 0 := by
    split_ifs with heven
    · obtain ⟨k, hk⟩ := heven
      have hfilt : (I.filter fun p => 2 * (p.2 - p.1) = a) =
          (Finset.range k).image fun i => (i, i + k) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, I, Finset.mem_product, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨⟨⟨hi, hj⟩, hlt⟩, h2⟩
          exact ⟨i, by omega, Prod.ext rfl (by omega)⟩
        · rintro ⟨t, ht, h⟩
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
      rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
          Finset.card_range]
      omega
    · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ h => ?_)
      exact heven ⟨p.2 - p.1, by omega⟩
  by_cases haL : a = L
  · have h2ne : a ≠ 2 * L := by omega
    rw [ite_eq_left haL, ite_eq_right h2ne, add_zero]
    have hfilt : (I.filter fun p => (if 2 * (p.2 - p.1) = a then a / 2 else a) = L) =
        I.filter fun p => ¬ (2 * (p.2 - p.1) = a) := by
      ext p
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      split_ifs with h
      · constructor <;> intro h' <;> omega
      · exact iff_of_true haL h
    have hadd := Finset.card_filter_add_card_filter_not (s := I)
      (p := fun p => 2 * (p.2 - p.1) = a)
    rw [hfilt]
    rw [hI_card, hanti_card] at hadd
    rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [ite_eq_left ⟨k, hk⟩] at hadd
      have hmul : a * (a - 1) / 2 = k * (2 * k - 1) := by
        have : a * (a - 1) = 2 * (k * (2 * k - 1)) := by rw [hk]; ring_nf
        rw [this, Nat.mul_div_cancel_left _ (by decide)]
      rw [hmul] at hadd
      have hsub : (L - 1) / 2 = k - 1 := by omega
      rw [hsub]
      have hdiff : k * (2 * k - 1) - k = L * (k - 1) := by
        cases k with
        | zero => simp [hk, ← haL]
        | succ m =>
          have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
          have h2 : m + 1 - 1 = m := by omega
          have hL_eq : L = 2 * m + 2 := by omega
          rw [h1, h2, hL_eq]; ring_nf; omega
      omega
    · rw [ite_eq_right (by intro ⟨m, hm⟩; omega)] at hadd
      have hmul : a * (a - 1) / 2 = a * k := by
        have : a * (a - 1) = 2 * (a * k) := by
          have ha1 : a - 1 = 2 * k := by omega
          rw [ha1]; ring
        rw [this, Nat.mul_div_cancel_left _ (by decide)]
      rw [hmul] at hadd
      have hsub : (L - 1) / 2 = k := by omega
      rw [hsub, ← haL]
      omega
  · by_cases ha2L : a = 2 * L
    · rw [ite_eq_right haL, ite_eq_left ha2L, zero_add]
      have hfilt : (I.filter fun p => (if 2 * (p.2 - p.1) = a then a / 2 else a) = L) =
          I.filter fun p => 2 * (p.2 - p.1) = a := by
        ext p
        simp only [Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        split_ifs with h
        · constructor <;> intro <;> omega
        · constructor <;> intro h' <;> omega
      rw [hfilt, hanti_card, ite_eq_left ⟨L, by omega⟩]
      omega
    · rw [ite_eq_right haL, ite_eq_right ha2L, add_zero]
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ h => ?_)
      split_ifs at h with h2
      · exact ha2L (by omega)
      · exact haL h

private lemma card_sameOrbit_total {B : ℕ} [NeZero B] (hB : Odd B) {L : ℕ} (hL : 0 < L) :
    (((ProjFinset B).filter fun S =>
          (∃ O ∈ allOrbits B, S ⊆ O) ∧ minimalPeriod (doublePair (B := B)) S = L)).card =
      (orbitsOfLen B L).card * (L * ((L - 1) / 2)) + (orbitsOfLen B (2 * L)).card * L := by
  classical
  have hbi : ((ProjFinset B).filter fun S =>
        (∃ O ∈ allOrbits B, S ⊆ O) ∧ minimalPeriod (doublePair (B := B)) S = L) =
      (allOrbits B).biUnion fun O =>
        (O.powersetCard 2).filter fun S => minimalPeriod (doublePair (B := B)) S = L := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hSP, ⟨O, hO, hSO⟩, hper⟩
      exact ⟨O, hO, ⟨hSO, (mem_ProjFinset_iff.mp hSP).1⟩, hper⟩
    · rintro ⟨O, hO, ⟨hSO, hcard2⟩, hper⟩
      obtain ⟨C, hCQ, rfl⟩ := Finset.mem_image.mp hO
      have hsubQ : S ⊆ QFinset B := hSO.trans (orbitFinset_subset_QFinset hB hCQ)
      exact ⟨Finset.mem_powersetCard.mpr ⟨hsubQ, hcard2⟩, ⟨orbitFinset B C, hO, hSO⟩, hper⟩
  have hdisj : Set.PairwiseDisjoint (allOrbits B : Set (Finset (Finset (ZMod B))))
      (fun O => (O.powersetCard 2).filter fun S =>
        minimalPeriod (doublePair (B := B)) S = L) := by
    intro O₁ hO₁ O₂ hO₂ hne
    obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hO₁
    obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hO₂
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    have hsub₁ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₁).1).1
    have hcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₁).1).2
    have hsub₂ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₂).1).1
    obtain ⟨D, hD⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact Finset.disjoint_left.mp (disjoint_orbitFinset_of_ne hB hC₁ hC₂ hne)
      (hsub₁ hD) (hsub₂ hD)
  rw [hbi, Finset.card_biUnion hdisj]
  rw [Finset.sum_congr rfl fun O hO => card_sameOrbit_pairs_for_orbit hB hO hL]
  rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite,
    Finset.sum_const_zero, Finset.sum_const_zero, add_zero, add_zero,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  rfl

private lemma card_diffOrbit_total {B : ℕ} [NeZero B] (hB : Odd B) {L : ℕ} (hL : 0 < L) :
    (((ProjFinset B).filter fun S =>
          (¬ ∃ O ∈ allOrbits B, S ⊆ O) ∧ minimalPeriod (doublePair (B := B)) S = L)).card =
      (orbitsOfLen B L).card.choose 2 * (L * L) +
        ∑ p ∈ (L.divisors ×ˢ L.divisors).filter (fun p => p.1 < p.2 ∧ Nat.lcm p.1 p.2 = L),
          (orbitsOfLen B p.1).card * (orbitsOfLen B p.2).card * (L * Nat.gcd p.1 p.2) := by
  classical
  -- Helper: for any unordered pair P = {O₁, O₂} of distinct orbits, the pairs {C₁, C₂} with
  -- C₁ ∈ O₁, C₂ ∈ O₂ form a finset `crossPairs O₁ O₂` of card `O₁.card * O₂.card`.
  let crossPairs (O₁ O₂ : Finset (Finset (ZMod B))) : Finset (Finset (Finset (ZMod B))) :=
    (O₁ ×ˢ O₂).image fun p => ({p.1, p.2} : Finset (Finset (ZMod B)))
  have hcross_card : ∀ {O₁ O₂}, O₁ ∈ allOrbits B → O₂ ∈ allOrbits B → O₁ ≠ O₂ →
      (crossPairs O₁ O₂).card = O₁.card * O₂.card := by
    intro O₁ O₂ hO₁ hO₂ hne
    obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hO₁
    obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hO₂
    have hdisj := disjoint_orbitFinset_of_ne hB hC₁ hC₂ hne
    change ((orbitFinset B C₁ ×ˢ orbitFinset B C₂).image _).card = _
    rw [Finset.card_image_of_injOn, Finset.card_product]
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    dsimp only at heq
    obtain ⟨ha₁, hb₁⟩ := Finset.mem_product.mp h₁
    obtain ⟨ha₂, hb₂⟩ := Finset.mem_product.mp h₂
    have hm1 : a₁ ∈ ({a₂, b₂} : Finset (Finset (ZMod B))) := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    have hm2 : b₁ ∈ ({a₂, b₂} : Finset (Finset (ZMod B))) := by
      rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hne1 : a₁ ≠ b₂ := fun h => Finset.disjoint_left.mp hdisj ha₁ (h ▸ hb₂)
    have hne2 : b₁ ≠ a₂ := fun h => Finset.disjoint_left.mp hdisj (h ▸ ha₂) hb₁
    exact Prod.ext (by simpa [hne1] using hm1) (by simpa [hne2] using hm2)
  have hcross_per : ∀ {O₁ O₂}, O₁ ∈ allOrbits B → O₂ ∈ allOrbits B → O₁ ≠ O₂ →
      ∀ S ∈ crossPairs O₁ O₂, minimalPeriod (doublePair (B := B)) S = Nat.lcm O₁.card O₂.card := by
    intro O₁ O₂ hO₁ hO₂ hne S hS
    obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hO₁
    obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hO₂
    obtain ⟨⟨D₁, D₂⟩, hD, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hD₁, hD₂⟩ := Finset.mem_product.mp hD
    have hD₁Q := orbitFinset_subset_QFinset hB hC₁ hD₁
    have hD₂Q := orbitFinset_subset_QFinset hB hC₂ hD₂
    have heq₁ := orbitFinset_eq_of_mem hB hC₁ hD₁
    have heq₂ := orbitFinset_eq_of_mem hB hC₂ hD₂
    rw [minimalPeriod_doublePair_diffOrbit hB hD₁Q hD₂Q (by rw [heq₁, heq₂]; exact hne),
        ← card_orbitFinset, ← card_orbitFinset, heq₁, heq₂]
  -- Split DiffOrbit into equal-orbit-length and unequal-orbit-length pairs.
  let DiffL := (ProjFinset B).filter fun S =>
    (¬ ∃ O ∈ allOrbits B, S ⊆ O) ∧ minimalPeriod (doublePair (B := B)) S = L
  let P_eq : Finset (Finset (Finset (Finset (ZMod B)))) :=
    (orbitsOfLen B L).powersetCard 2
  let pairsOfP (P : Finset (Finset (Finset (ZMod B)))) : Finset (Finset (Finset (ZMod B))) :=
    if h : P.card = 2 then
      crossPairs (Classical.choose (Finset.card_eq_two.mp h))
        (Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp h)))
    else ∅
  have hpairsOfP_pair : ∀ {O₁ O₂}, O₁ ≠ O₂ →
      pairsOfP {O₁, O₂} = crossPairs O₁ O₂ := by
    intro O₁ O₂ hne
    have hcard : ({O₁, O₂} : Finset (Finset (Finset (ZMod B)))).card = 2 := Finset.card_pair hne
    simp only [pairsOfP, hcard, ↓reduceDIte]
    set A := Classical.choose (Finset.card_eq_two.mp hcard)
    set B' := Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp hcard))
    have hspec := Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp hcard))
    have hAB : ({O₁, O₂} : Finset _) = {A, B'} := hspec.2
    have hA : A ∈ ({O₁, O₂} : Finset _) := hAB ▸ Finset.mem_insert_self _ _
    have hB' : B' ∈ ({O₁, O₂} : Finset _) :=
      hAB ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB'
    change crossPairs A B' = crossPairs O₁ O₂
    rcases hA with hA1 | hA2
    · rcases hB' with hB1 | hB2
      · exact absurd (hA1.trans hB1.symm) hspec.1
      · rw [hA1, hB2]
    · rcases hB' with hB1 | hB2
      · rw [hA2, hB1]
        ext S
        simp only [crossPairs, Finset.mem_image, Finset.mem_product]
        constructor
        · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact ⟨(y, x), ⟨hy, hx⟩, Finset.pair_comm _ _⟩
        · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact ⟨(y, x), ⟨hy, hx⟩, Finset.pair_comm _ _⟩
      · exact absurd (hA2.trans hB2.symm) hspec.1
  let DiffEq := P_eq.biUnion pairsOfP
  let Lpairs := (L.divisors ×ˢ L.divisors).filter fun p => p.1 < p.2 ∧ Nat.lcm p.1 p.2 = L
  let DiffNe := Lpairs.biUnion fun p =>
    (orbitsOfLen B p.1 ×ˢ orbitsOfLen B p.2).biUnion fun q => crossPairs q.1 q.2
  -- Show DiffL = DiffEq ∪ DiffNe and they are disjoint.
  have hDiff_eq : DiffL = DiffEq ∪ DiffNe := by
    ext S
    simp only [DiffL, DiffEq, DiffNe, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      P_eq, Lpairs, Finset.mem_powersetCard, Finset.mem_product]
    constructor
    · rintro ⟨hSP, hnotSame, hper⟩
      obtain ⟨hcard2, _⟩ := mem_ProjFinset_iff.mp hSP
      obtain ⟨C₁, C₂, hCne, rfl⟩ := Finset.card_eq_two.mp hcard2
      have hsubQ := (Finset.mem_powersetCard.mp hSP).1
      have hC₁Q : C₁ ∈ QFinset B := hsubQ (Finset.mem_insert_self _ _)
      have hC₂Q : C₂ ∈ QFinset B :=
        hsubQ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      set O₁ := orbitFinset B C₁
      set O₂ := orbitFinset B C₂
      have hO₁ : O₁ ∈ allOrbits B := Finset.mem_image_of_mem _ hC₁Q
      have hO₂ : O₂ ∈ allOrbits B := Finset.mem_image_of_mem _ hC₂Q
      have hOne : O₁ ≠ O₂ := by
        intro heq
        apply hnotSame
        refine ⟨O₁, hO₁, fun D hD => ?_⟩
        rcases Finset.mem_insert.mp hD with rfl | h2
        · exact self_mem_orbitFinset hB hC₁Q
        · rw [Finset.mem_singleton.mp h2, heq]; exact self_mem_orbitFinset hB hC₂Q
      have hlcm : Nat.lcm O₁.card O₂.card = L := by
        rw [← hcross_per hO₁ hO₂ hOne {C₁, C₂}
          (Finset.mem_image.mpr ⟨(C₁, C₂),
            Finset.mem_product.mpr ⟨self_mem_orbitFinset hB hC₁Q,
              self_mem_orbitFinset hB hC₂Q⟩, rfl⟩)]
        exact hper
      rcases lt_trichotomy O₁.card O₂.card with hlt | heq | hgt
      · right
        have hd1 : O₁.card ∈ L.divisors :=
          Nat.mem_divisors.mpr ⟨hlcm ▸ Nat.dvd_lcm_left _ _, hL.ne'⟩
        have hd2 : O₂.card ∈ L.divisors :=
          Nat.mem_divisors.mpr ⟨hlcm ▸ Nat.dvd_lcm_right _ _, hL.ne'⟩
        refine ⟨(O₁.card, O₂.card), ⟨⟨hd1, hd2⟩, hlt, hlcm⟩, (O₁, O₂),
          ⟨Finset.mem_filter.mpr ⟨hO₁, rfl⟩, Finset.mem_filter.mpr ⟨hO₂, rfl⟩⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨(C₁, C₂),
          Finset.mem_product.mpr ⟨self_mem_orbitFinset hB hC₁Q,
            self_mem_orbitFinset hB hC₂Q⟩, rfl⟩
      · left
        have hO₁L : O₁.card = L := by rw [← hlcm, heq, Nat.lcm_self]
        have hO₂L : O₂.card = L := heq.symm.trans hO₁L
        refine ⟨{O₁, O₂}, ⟨?_, Finset.card_pair hOne⟩, ?_⟩
        · intro O hO
          rcases Finset.mem_insert.mp hO with rfl | h2
          · exact Finset.mem_filter.mpr ⟨hO₁, hO₁L⟩
          · rw [Finset.mem_singleton.mp h2]; exact Finset.mem_filter.mpr ⟨hO₂, hO₂L⟩
        · rw [hpairsOfP_pair hOne]
          exact Finset.mem_image.mpr ⟨(C₁, C₂),
            Finset.mem_product.mpr ⟨self_mem_orbitFinset hB hC₁Q,
              self_mem_orbitFinset hB hC₂Q⟩, rfl⟩
      · right
        have hlcm' : Nat.lcm O₂.card O₁.card = L := (Nat.lcm_comm _ _).trans hlcm
        have hd1 : O₂.card ∈ L.divisors :=
          Nat.mem_divisors.mpr ⟨hlcm' ▸ Nat.dvd_lcm_left _ _, hL.ne'⟩
        have hd2 : O₁.card ∈ L.divisors :=
          Nat.mem_divisors.mpr ⟨hlcm' ▸ Nat.dvd_lcm_right _ _, hL.ne'⟩
        refine ⟨(O₂.card, O₁.card), ⟨⟨hd1, hd2⟩, hgt, hlcm'⟩, (O₂, O₁),
          ⟨Finset.mem_filter.mpr ⟨hO₂, rfl⟩, Finset.mem_filter.mpr ⟨hO₁, rfl⟩⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨(C₂, C₁),
          Finset.mem_product.mpr ⟨self_mem_orbitFinset hB hC₂Q,
            self_mem_orbitFinset hB hC₁Q⟩, Finset.pair_comm _ _⟩
    · rintro (⟨P, ⟨hPsub, hPcard⟩, hSP⟩ | ⟨p, ⟨_, hlt, hlcm⟩, ⟨O₁, O₂⟩, ⟨hO₁, hO₂⟩, hS⟩)
      · obtain ⟨O₁, O₂, hOne, rfl⟩ := Finset.card_eq_two.mp hPcard
        rw [hpairsOfP_pair hOne] at hSP
        have hO₁ := hPsub (Finset.mem_insert_self _ _)
        have hO₂ := hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hO₁A := (Finset.mem_filter.mp hO₁).1
        have hO₂A := (Finset.mem_filter.mp hO₂).1
        have hO₁L := (Finset.mem_filter.mp hO₁).2
        have hO₂L := (Finset.mem_filter.mp hO₂).2
        obtain ⟨⟨D₁, D₂⟩, hD, rfl⟩ := Finset.mem_image.mp hSP
        obtain ⟨hD₁, hD₂⟩ := Finset.mem_product.mp hD
        obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hO₁A
        obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hO₂A
        have hdisj := disjoint_orbitFinset_of_ne hB hC₁ hC₂ hOne
        have hDne : D₁ ≠ D₂ := fun h => Finset.disjoint_left.mp hdisj hD₁ (h ▸ hD₂)
        have hmemP : ({D₁, D₂} : Finset _) ∈ ProjFinset B := by
          refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hDne⟩
          intro E hE
          rcases Finset.mem_insert.mp hE with rfl | h2
          · exact orbitFinset_subset_QFinset hB hC₁ hD₁
          · rw [Finset.mem_singleton.mp h2]; exact orbitFinset_subset_QFinset hB hC₂ hD₂
        have hnotSame : ¬ ∃ O ∈ allOrbits B, ({D₁, D₂} : Finset _) ⊆ O := by
          rintro ⟨O, hOA, hsub⟩
          obtain ⟨C, hCQ, rfl⟩ := Finset.mem_image.mp hOA
          have h1 := orbitFinset_eq_of_mem hB hCQ (hsub (Finset.mem_insert_self _ _))
          have h2 := orbitFinset_eq_of_mem hB hCQ
            (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          rw [orbitFinset_eq_of_mem hB hC₁ hD₁] at h1
          rw [orbitFinset_eq_of_mem hB hC₂ hD₂] at h2
          exact hOne (h1.trans h2.symm)
        refine ⟨hmemP, hnotSame, ?_⟩
        rw [hcross_per hO₁A hO₂A hOne _ hSP, hO₁L, hO₂L, Nat.lcm_self]
      · have hO₁A := (Finset.mem_filter.mp hO₁).1
        have hO₂A := (Finset.mem_filter.mp hO₂).1
        have hO₁c := (Finset.mem_filter.mp hO₁).2
        have hO₂c := (Finset.mem_filter.mp hO₂).2
        have hOne : O₁ ≠ O₂ := fun h =>
          hlt.ne (hO₁c.symm.trans ((congrArg Finset.card h).trans hO₂c))
        obtain ⟨⟨D₁, D₂⟩, hD, rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨hD₁, hD₂⟩ := Finset.mem_product.mp hD
        obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hO₁A
        obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hO₂A
        have hdisj := disjoint_orbitFinset_of_ne hB hC₁ hC₂ hOne
        have hDne : D₁ ≠ D₂ := fun h => Finset.disjoint_left.mp hdisj hD₁ (h ▸ hD₂)
        have hmemP : ({D₁, D₂} : Finset _) ∈ ProjFinset B := by
          refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hDne⟩
          intro E hE
          rcases Finset.mem_insert.mp hE with rfl | h2
          · exact orbitFinset_subset_QFinset hB hC₁ hD₁
          · rw [Finset.mem_singleton.mp h2]; exact orbitFinset_subset_QFinset hB hC₂ hD₂
        have hnotSame : ¬ ∃ O ∈ allOrbits B, ({D₁, D₂} : Finset _) ⊆ O := by
          rintro ⟨O, hOA, hsub⟩
          obtain ⟨C, hCQ, rfl⟩ := Finset.mem_image.mp hOA
          have h1 := orbitFinset_eq_of_mem hB hCQ (hsub (Finset.mem_insert_self _ _))
          have h2 := orbitFinset_eq_of_mem hB hCQ
            (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          rw [orbitFinset_eq_of_mem hB hC₁ hD₁] at h1
          rw [orbitFinset_eq_of_mem hB hC₂ hD₂] at h2
          exact hOne (h1.trans h2.symm)
        refine ⟨hmemP, hnotSame, ?_⟩
        rw [hcross_per hO₁A hO₂A hOne _ hS, hO₁c, hO₂c, hlcm]
  -- From S ∈ crossPairs O₁ O₂, {O₁, O₂} is uniquely recovered as S.image (orbitFinset B).
  have hrecover : ∀ {O₁ O₂}, O₁ ∈ allOrbits B → O₂ ∈ allOrbits B →
      ∀ S ∈ crossPairs O₁ O₂, S.image (orbitFinset B) = {O₁, O₂} := by
    intro O₁ O₂ hO₁ hO₂ S hS
    obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hO₁
    obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hO₂
    obtain ⟨⟨D₁, D₂⟩, hD, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hD₁, hD₂⟩ := Finset.mem_product.mp hD
    simp only [Finset.image_insert, Finset.image_singleton,
      orbitFinset_eq_of_mem hB hC₁ hD₁, orbitFinset_eq_of_mem hB hC₂ hD₂]
  have hdisj_EN : Disjoint DiffEq DiffNe := by
    rw [Finset.disjoint_left]
    intro S hSE hSN
    obtain ⟨P, hP, hSP⟩ := Finset.mem_biUnion.mp hSE
    obtain ⟨hPsub, hPcard⟩ := Finset.mem_powersetCard.mp hP
    obtain ⟨O₁, O₂, hOne, rfl⟩ := Finset.card_eq_two.mp hPcard
    rw [hpairsOfP_pair hOne] at hSP
    have hO₁ := hPsub (Finset.mem_insert_self _ _)
    have hO₂ := hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hrec1 := hrecover (Finset.mem_filter.mp hO₁).1 (Finset.mem_filter.mp hO₂).1 S hSP
    obtain ⟨p, hp, hSp⟩ := Finset.mem_biUnion.mp hSN
    obtain ⟨⟨A₁, A₂⟩, hA, hSA⟩ := Finset.mem_biUnion.mp hSp
    obtain ⟨hA₁, hA₂⟩ := Finset.mem_product.mp hA
    have hrec2 := hrecover (Finset.mem_filter.mp hA₁).1 (Finset.mem_filter.mp hA₂).1 S hSA
    have hpair_eq : ({O₁, O₂} : Finset _) = {A₁, A₂} := hrec1.symm.trans hrec2
    have hA₁mem : A₁ ∈ ({O₁, O₂} : Finset _) := hpair_eq ▸ Finset.mem_insert_self _ _
    have hA₂mem : A₂ ∈ ({O₁, O₂} : Finset _) :=
      hpair_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hO₁L := (Finset.mem_filter.mp hO₁).2
    have hO₂L := (Finset.mem_filter.mp hO₂).2
    have hA₁p := (Finset.mem_filter.mp hA₁).2
    have hA₂p := (Finset.mem_filter.mp hA₂).2
    have hlt := (Finset.mem_filter.mp hp).2.1
    have h1 : A₁.card = L := by
      rcases Finset.mem_insert.mp hA₁mem with rfl | h2
      · exact hO₁L
      · rw [Finset.mem_singleton.mp h2]; exact hO₂L
    have h2 : A₂.card = L := by
      rcases Finset.mem_insert.mp hA₂mem with rfl | h2
      · exact hO₁L
      · rw [Finset.mem_singleton.mp h2]; exact hO₂L
    have : p.1 = p.2 := (hA₁p.symm.trans h1).trans (h2.symm.trans hA₂p)
    omega
  -- Card of DiffEq.
  have hcard_Eq : DiffEq.card = (orbitsOfLen B L).card.choose 2 * (L * L) := by
    have hdisjP :
        Set.PairwiseDisjoint (P_eq : Set (Finset (Finset (Finset (ZMod B))))) pairsOfP := by
      intro P₁ hP₁ P₂ hP₂ hne
      change Disjoint (pairsOfP P₁) (pairsOfP P₂)
      rw [Finset.disjoint_left]
      intro S hS₁ hS₂
      obtain ⟨hP₁sub, hP₁c⟩ := Finset.mem_powersetCard.mp hP₁
      obtain ⟨hP₂sub, hP₂c⟩ := Finset.mem_powersetCard.mp hP₂
      obtain ⟨O₁, O₂, hne₁, rfl⟩ := Finset.card_eq_two.mp hP₁c
      obtain ⟨A₁, A₂, hne₂, rfl⟩ := Finset.card_eq_two.mp hP₂c
      rw [hpairsOfP_pair hne₁] at hS₁
      rw [hpairsOfP_pair hne₂] at hS₂
      have h1 := hrecover (Finset.mem_filter.mp (hP₁sub (Finset.mem_insert_self _ _))).1
        (Finset.mem_filter.mp (hP₁sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).1
        S hS₁
      have h2 := hrecover (Finset.mem_filter.mp (hP₂sub (Finset.mem_insert_self _ _))).1
        (Finset.mem_filter.mp (hP₂sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).1
        S hS₂
      exact hne (h1.symm.trans h2)
    change (P_eq.biUnion pairsOfP).card = _
    rw [Finset.card_biUnion hdisjP]
    have heach : ∀ P ∈ P_eq, (pairsOfP P).card = L * L := by
      intro P hP
      obtain ⟨hPsub, hPc⟩ := Finset.mem_powersetCard.mp hP
      obtain ⟨O₁, O₂, hOne, rfl⟩ := Finset.card_eq_two.mp hPc
      rw [hpairsOfP_pair hOne]
      have hO₁ := hPsub (Finset.mem_insert_self _ _)
      have hO₂ := hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [hcross_card (Finset.mem_filter.mp hO₁).1 (Finset.mem_filter.mp hO₂).1 hOne,
          (Finset.mem_filter.mp hO₁).2, (Finset.mem_filter.mp hO₂).2]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
    change ((orbitsOfLen B L).powersetCard 2).card * (L * L) = _
    rw [Finset.card_powersetCard]
  -- Card of DiffNe.
  have hcard_Ne : DiffNe.card =
      ∑ p ∈ Lpairs,
        (orbitsOfLen B p.1).card * (orbitsOfLen B p.2).card * (L * Nat.gcd p.1 p.2) := by
    have hdisj_p : Set.PairwiseDisjoint (Lpairs : Set (ℕ × ℕ))
        (fun p => (orbitsOfLen B p.1 ×ˢ orbitsOfLen B p.2).biUnion
          fun q => crossPairs q.1 q.2) := by
      intro p₁ hp₁ p₂ hp₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S hS₁ hS₂
      obtain ⟨⟨O₁, O₂⟩, hO, hSO⟩ := Finset.mem_biUnion.mp hS₁
      obtain ⟨⟨A₁, A₂⟩, hA, hSA⟩ := Finset.mem_biUnion.mp hS₂
      obtain ⟨hO₁, hO₂⟩ := Finset.mem_product.mp hO
      obtain ⟨hA₁, hA₂⟩ := Finset.mem_product.mp hA
      have hrec1 := hrecover (Finset.mem_filter.mp hO₁).1 (Finset.mem_filter.mp hO₂).1 S hSO
      have hrec2 := hrecover (Finset.mem_filter.mp hA₁).1 (Finset.mem_filter.mp hA₂).1 S hSA
      have hpair_eq : ({O₁, O₂} : Finset _) = {A₁, A₂} := hrec1.symm.trans hrec2
      have hO₁c : O₁.card = p₁.1 := (Finset.mem_filter.mp hO₁).2
      have hO₂c : O₂.card = p₁.2 := (Finset.mem_filter.mp hO₂).2
      have hA₁c : A₁.card = p₂.1 := (Finset.mem_filter.mp hA₁).2
      have hA₂c : A₂.card = p₂.2 := (Finset.mem_filter.mp hA₂).2
      have hlt₁ := (Finset.mem_filter.mp hp₁).2.1
      have hlt₂ := (Finset.mem_filter.mp hp₂).2.1
      have h1 : O₁ ∈ ({A₁, A₂} : Finset _) := hpair_eq ▸ Finset.mem_insert_self _ _
      have h2 : O₂ ∈ ({A₁, A₂} : Finset _) :=
        hpair_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have hp1_eq : p₁.1 = p₂.1 ∧ p₁.2 = p₂.2 := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · have hc1 := congrArg Finset.card h1
          have hc2 := congrArg Finset.card h2
          exact ⟨by omega, by omega⟩
        · have hc1 := congrArg Finset.card h1
          have hc2 := congrArg Finset.card h2
          exact ⟨by omega, by omega⟩
        · have hc1 := congrArg Finset.card h1
          have hc2 := congrArg Finset.card h2
          exact ⟨by omega, by omega⟩
        · have hc1 := congrArg Finset.card h1
          have hc2 := congrArg Finset.card h2
          exact ⟨by omega, by omega⟩
      exact hne (Prod.ext hp1_eq.1 hp1_eq.2)
    change (Lpairs.biUnion _).card = _
    rw [Finset.card_biUnion hdisj_p]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hlt := (Finset.mem_filter.mp hp).2.1
    have hlcm := (Finset.mem_filter.mp hp).2.2
    have hdisj_q : Set.PairwiseDisjoint
        (↑(orbitsOfLen B p.1 ×ˢ orbitsOfLen B p.2) :
          Set (Finset (Finset (ZMod B)) × Finset (Finset (ZMod B))))
        (fun q => crossPairs q.1 q.2) := by
      intro ⟨O₁, O₂⟩ hO ⟨A₁, A₂⟩ hA hne
      change Disjoint (crossPairs O₁ O₂) (crossPairs A₁ A₂)
      rw [Finset.disjoint_left]
      intro S hSO hSA
      obtain ⟨hO₁, hO₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hO)
      obtain ⟨hA₁, hA₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hA)
      have hrec1 := hrecover (Finset.mem_filter.mp hO₁).1 (Finset.mem_filter.mp hO₂).1 S hSO
      have hrec2 := hrecover (Finset.mem_filter.mp hA₁).1 (Finset.mem_filter.mp hA₂).1 S hSA
      have hpair_eq : ({O₁, O₂} : Finset _) = {A₁, A₂} := hrec1.symm.trans hrec2
      have hO₁c : O₁.card = p.1 := (Finset.mem_filter.mp hO₁).2
      have hO₂c : O₂.card = p.2 := (Finset.mem_filter.mp hO₂).2
      have hA₁c : A₁.card = p.1 := (Finset.mem_filter.mp hA₁).2
      have hA₂c : A₂.card = p.2 := (Finset.mem_filter.mp hA₂).2
      have h1 : O₁ ∈ ({A₁, A₂} : Finset _) := hpair_eq ▸ Finset.mem_insert_self _ _
      have h2 : O₂ ∈ ({A₁, A₂} : Finset _) :=
        hpair_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have hO₁A₁ : O₁ = A₁ := h1.resolve_right fun h =>
        hlt.ne (hO₁c.symm.trans ((congrArg Finset.card h).trans hA₂c))
      have hO₂A₂ : O₂ = A₂ := h2.resolve_left fun h =>
        hlt.ne (hA₁c.symm.trans ((congrArg Finset.card h.symm).trans hO₂c))
      exact hne (Prod.ext hO₁A₁ hO₂A₂)
    rw [Finset.card_biUnion hdisj_q]
    have heach : ∀ q ∈ orbitsOfLen B p.1 ×ˢ orbitsOfLen B p.2,
        (crossPairs q.1 q.2).card = L * Nat.gcd p.1 p.2 := by
      intro ⟨O₁, O₂⟩ hq
      obtain ⟨hO₁, hO₂⟩ := Finset.mem_product.mp hq
      have hO₁c := (Finset.mem_filter.mp hO₁).2
      have hO₂c := (Finset.mem_filter.mp hO₂).2
      have hOne : O₁ ≠ O₂ := fun h => hlt.ne (hO₁c.symm.trans ((congrArg Finset.card h).trans hO₂c))
      rw [hcross_card (Finset.mem_filter.mp hO₁).1 (Finset.mem_filter.mp hO₂).1 hOne, hO₁c, hO₂c,
          ← hlcm, Nat.lcm_mul_gcd]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, Finset.card_product]
  change DiffL.card = _
  rw [hDiff_eq, Finset.card_union_of_disjoint hdisj_EN, hcard_Eq, hcard_Ne]

end kaprekar_odd_bases_complete

open kaprekar_odd_bases_complete

/-- **Explicit count of Kaprekar cycles of each length.** Let $B > 3$ be odd and $L \ge 1$, let
$K_B$ be the four-digit Kaprekar map and $X_B$ its state space, let $\varphi$ be Euler's totient
function, and let $\lambda(n)$ denote the projective order of $2$ modulo $n$. For $a \ge 1$ put
$$\mu_B(a) = \sum_{n \mid B,\ n > 1,\ \lambda(n) = a}
\left\lfloor \frac{\varphi(n)}{2a} \right\rfloor$$
and
$$N_B(L) = \mu_B(L) \left\lfloor \frac{L - 1}{2} \right\rfloor + \mu_B(2L) +
\binom{\mu_B(L)}{2} L + \sum_{a, b \mid L,\ a < b,\ \operatorname{lcm}(a, b) = L}
\mu_B(a)\, \mu_B(b) \gcd(a, b),$$
where $n$ ranges over positive divisors of $B$ and $a, b$ in the last sum range over positive
divisors of $L$. Then exactly $L \cdot N_B(L)$ points of $X_B$ have minimal period $L$ under
$K_B$.

Here $N_B(L)$ is the number of terminal cycles of length $L$ of $K_B$ on $X_B$.

Source: Evan Chen, Ken Ono, Richard E. Schwartz, and Dinesh Thakur, *Four-Digit Kaprekar
Dynamics in Odd Bases*, Journal of Integer Sequences 29 (2026), Article 26.4.7,
Theorem 24, with `μ_B` from display (14) (`jis-2026-26.4.7-thm-24`). -/
public theorem kaprekar_card_minimalPeriod_eq (B : ℕ) (hB : Odd B) (hB3 : 3 < B)
    (L : ℕ) (hL : 0 < L) :
    let μ : ℕ → ℕ := fun a =>
      ∑ n ∈ B.divisors with 1 < n ∧ projectiveOrderTwo n = a, n.totient / (2 * a)
    ((kaprekarFourDigitStates B).filter fun d =>
        Function.minimalPeriod (kaprekarFourDigitStep B) d = L).card =
      L * (μ L * ((L - 1) / 2) + μ (2 * L) + (μ L).choose 2 * L +
        ∑ p ∈ (L.divisors ×ˢ L.divisors).filter (fun p => p.1 < p.2 ∧ Nat.lcm p.1 p.2 = L),
          μ p.1 * μ p.2 * Nat.gcd p.1 p.2) := by
  classical
  intro μ
  have : NeZero B := ⟨by omega⟩
  rw [card_kaprekar_eq_card_proj hB hB3 hL]
  have hsplit :
      ((ProjFinset B).filter fun S => Function.minimalPeriod (doublePair (B := B)) S = L).card =
      ((ProjFinset B).filter fun S =>
          (∃ O ∈ allOrbits B, S ⊆ O) ∧
            Function.minimalPeriod (doublePair (B := B)) S = L).card +
      ((ProjFinset B).filter fun S =>
          (¬ ∃ O ∈ allOrbits B, S ⊆ O) ∧
            Function.minimalPeriod (doublePair (B := B)) S = L).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext S
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h : ∃ O ∈ allOrbits B, S ⊆ O
      · simp [h]
      · simp [h]
    · rw [Finset.disjoint_left]
      intro S h1 h2
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  rw [hsplit, card_sameOrbit_total hB hL, card_diffOrbit_total hB hL]
  have hμ : ∀ a, (orbitsOfLen B a).card = μ a := fun a => card_orbitsOfLen_eq hB
  simp only [hμ]
  have hsum_eq :
      (∑ p ∈ (L.divisors ×ˢ L.divisors).filter (fun p => p.1 < p.2 ∧ Nat.lcm p.1 p.2 = L),
        μ p.1 * μ p.2 * (L * Nat.gcd p.1 p.2)) =
      L * ∑ p ∈ (L.divisors ×ˢ L.divisors).filter (fun p => p.1 < p.2 ∧ Nat.lcm p.1 p.2 = L),
        μ p.1 * μ p.2 * Nat.gcd p.1 p.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hsum_eq]
  ring

end

end MetaMathlibExt
