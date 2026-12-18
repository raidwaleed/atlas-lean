/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Data.Nat.Prime.Defs
import CSLibExt.Computability.Complexity.ACGateBridge
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Razborov–Smolensky: `MOD_p` is not in `AC0[q]` for distinct primes

Proves `Cslib.Complexity.Classes.modDec_notMem_ac0Mod`: for any distinct primes `p` and `q`,
the decision problem `modDec p` is not in `AC0Mod q`.

We work over the finite field `K = GaloisField q (p - 1)` of characteristic `q`, which contains
a primitive `p`-th root of unity `ω`. Embedding `(Fin n → ZMod p)` into Boolean strings of length
`(p - 1) * n` via unary encoding of each coordinate, any bounded-depth `AC0[q]` circuit is
approximated on `(Fin n → ZMod p)` by a low-degree character combination in `K`, while the
exact `MOD_p` character `∏ i, ω ^ (y i).val` forces any low-degree approximant to disagree on at
least a constant fraction `1 / 64` of `(Fin n → ZMod p)` by a Paley–Zygmund fourth-moment bound.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Classes

section SmolenskyGeneral

open Finset Module

private abbrev U (p n : ℕ) := Fin n → ZMod p
private abbrev Fn (p : ℕ) (K : Type*) (n : ℕ) := U p n → K
private abbrev Cube (N : ℕ) := Fin N → Bool

/-! ### Characters and low-degree functions over `K` -/

section Characters

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K]

private def chi (ω : K) {n : ℕ} (α : U p n) : Fn p K n :=
  fun y => ∏ i, ω ^ (α i * y i).val

private theorem pow_zmod_val_add {ω : K} (hωp : ω ^ p = 1) (a b : ZMod p) :
    ω ^ a.val * ω ^ b.val = ω ^ (a + b).val := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [← pow_add, ZMod.val_add]
  have hdiv : a.val + b.val = p * ((a.val + b.val) / p) + (a.val + b.val) % p :=
    (Nat.div_add_mod _ _).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, hωp, one_pow, one_mul]

private theorem chi_zero (ω : K) {n : ℕ} : chi (p := p) ω (0 : U p n) = 1 := by
  funext y
  simp [chi]

private theorem chi_mul {ω : K} (hωp : ω ^ p = 1) {n : ℕ} (α β : U p n) :
    chi ω α * chi ω β = chi ω (α + β) := by
  funext y
  simp only [Pi.mul_apply, chi, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [pow_zmod_val_add hωp, ← add_mul]
  rfl

private theorem sum_omega_pow {ω : K} (hωp : ω ^ p = 1) (hω1 : ω ≠ 1) :
    ∑ t : ZMod p, ω ^ t.val = 0 := by
  have hmul : ω * ∑ t : ZMod p, ω ^ t.val = ∑ t : ZMod p, ω ^ t.val := by
    rw [Finset.mul_sum]
    have hstep : ∀ t : ZMod p, ω * ω ^ t.val = ω ^ (t + 1).val := by
      intro t
      have : NeZero p := ⟨hp.out.ne_zero⟩
      have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
      simpa [h1, mul_comm] using pow_zmod_val_add hωp t 1
    simp_rw [hstep]
    exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ (fun _ => rfl)
  have h0 : (ω - 1) * ∑ t : ZMod p, ω ^ t.val = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hω1)

private theorem sum_chi_ne {ω : K} (hωp : ω ^ p = 1) (hω1 : ω ≠ 1) {n : ℕ}
    {α : U p n} (hα : α ≠ 0) :
    ∑ y : U p n, chi ω α y = 0 := by
  change (∑ y : U p n, ∏ i, (fun (i : Fin n) (t : ZMod p) => ω ^ (α i * t).val) i (y i)) = 0
  rw [← Fintype.prod_sum (fun (i : Fin n) (t : ZMod p) => ω ^ (α i * t).val)]
  obtain ⟨i, hi⟩ : ∃ i : Fin n, α i ≠ 0 := by
    by_contra! hall
    exact hα (funext hall)
  apply prod_eq_zero (mem_univ i)
  have heq : ∑ t : ZMod p, ω ^ (α i * t).val = ∑ t : ZMod p, ω ^ t.val :=
    Fintype.sum_equiv (Equiv.mulLeft₀ (α i) hi) _ _ (fun _ => rfl)
  rw [heq, sum_omega_pow hωp hω1]

private theorem chi_independent {q : ℕ} [hq : Fact q.Prime] [CharP K q] {ω : K}
    (hωp : ω ^ p = 1) (hω1 : ω ≠ 1) (hpq : p ≠ q) {n : ℕ} :
    LinearIndependent K (chi (p := p) ω (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf α
  have hz := congrArg (fun g : Fn p K n => ∑ y, g y * chi ω (-α) y) hf
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
    sum_const_zero, sum_mul, mul_assoc] at hz
  rw [Finset.sum_comm] at hz
  simp_rw [← Finset.mul_sum, ← Pi.mul_apply, chi_mul hωp] at hz
  rw [Finset.sum_eq_single α] at hz
  · have hcard : (Fintype.card (U p n) : K) ≠ 0 := by
      rw [Fintype.card_pi_const, ZMod.card, Nat.cast_pow]
      refine pow_ne_zero n ?_
      intro hp0
      have hdvd : q ∣ p := (CharP.cast_eq_zero_iff K q p).mp hp0
      exact hpq ((hp.out.eq_one_or_self_of_dvd q hdvd).resolve_left hq.out.ne_one).symm
    have hsum : ∑ y : U p n, chi ω (α + -α) y = (Fintype.card (U p n) : K) := by
      simp [add_neg_cancel, chi_zero]
    rw [hsum] at hz
    exact (mul_eq_zero.mp hz).resolve_right hcard
  · intro β _ hβα
    have hne : β + -α ≠ 0 := by
      intro h0
      exact hβα (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0))
    rw [sum_chi_ne hωp hω1 hne, mul_zero]
  · simp

private theorem chi_span {q : ℕ} [Fact q.Prime] [CharP K q] {ω : K}
    (hωp : ω ^ p = 1) (hω1 : ω ≠ 1) (hpq : p ≠ q) {n : ℕ} :
    Submodule.span K (Set.range (chi (p := p) ω (n := n))) = ⊤ := by
  apply (chi_independent (q := q) hωp hω1 hpq (n := n)).span_eq_top_of_card_eq_finrank
  rw [Module.finrank_pi_fintype]
  simp

private def deg {n : ℕ} (α : U p n) : ℕ := ∑ i, (α i).val

private def low (ω : K) (n d : ℕ) : Submodule K (Fn p K n) :=
  Submodule.span K (chi ω '' {α : U p n | deg α ≤ d})

private theorem chi_low {ω : K} {n d : ℕ} {α : U p n} (h : deg α ≤ d) :
    chi ω α ∈ low ω n d := Submodule.subset_span ⟨α, h, rfl⟩

private theorem low_one (ω : K) (n d : ℕ) : (1 : Fn p K n) ∈ low (p := p) ω n d := by
  rw [← chi_zero ω]
  exact chi_low (by simp [deg])

private theorem low_mono {ω : K} {n a b : ℕ} (h : a ≤ b) :
    low (p := p) ω n a ≤ low (p := p) ω n b :=
  Submodule.span_mono (Set.image_mono fun _ hα => le_trans hα h)

private theorem deg_add_le {n : ℕ} (α β : U p n) : deg (α + β) ≤ deg α + deg β := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  simp only [deg, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  exact ZMod.val_add_le (α i) (β i)

private theorem low_mul {ω : K} (hωp : ω ^ p = 1) {n a b : ℕ} {f g : Fn p K n}
    (hf : f ∈ low ω n a) (hg : g ∈ low ω n b) :
    f * g ∈ low ω n (a + b) := by
  apply Submodule.span_induction₂ (p := fun f g _ _ => f * g ∈ low ω n (a + b))
    _ _ _ _ _ _ _ hf hg
  · rintro _ _ ⟨α, hα, rfl⟩ ⟨β, hβ, rfl⟩
    rw [chi_mul hωp]
    exact chi_low ((deg_add_le α β).trans (Nat.add_le_add hα hβ))
  · simp
  · simp
  · intro x y z _ _ _ hx hy
    exact add_mul x y z ▸ (low ω n _).add_mem hx hy
  · intro x y z _ _ _ hy hz
    exact mul_add x y z ▸ (low ω n _).add_mem hy hz
  · intro r x y _ _ h
    simpa [smul_mul_assoc] using (low ω n _).smul_mem r h
  · intro r x y _ _ h
    simpa [mul_smul_comm] using (low ω n _).smul_mem r h

private theorem low_pow {ω : K} (hωp : ω ^ p = 1) {n d : ℕ} (k : ℕ) {f : Fn p K n}
    (hf : f ∈ low ω n d) : f ^ k ∈ low ω n (k * d) := by
  induction k with
  | zero => simpa using low_one (p := p) ω n 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact low_mul hωp ih hf

private theorem sum_low {ω : K} {n d : ℕ} (fs : List (Fn p K n))
    (hf : ∀ f ∈ fs, f ∈ low ω n d) : fs.sum ∈ low ω n d := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    exact (low ω n d).add_mem (hf f List.mem_cons_self) (ih fun g h => hf g (by simp [h]))

private theorem single_coord_mem_low {q : ℕ} [Fact q.Prime] [CharP K q] {ω : K}
    (hωp : ω ^ p = 1) (hω1 : ω ≠ 1) (hpq : p ≠ q) {n : ℕ} (i : Fin n) (g : ZMod p → K) :
    (fun y : U p n => g (y i)) ∈ low ω n (p - 1) := by
  classical
  have hmem : (fun y : U p 1 => g (y 0)) ∈
      Submodule.span K (Set.range (chi (p := p) ω (n := 1))) := by
    rw [chi_span (q := q) hωp hω1 hpq]; trivial
  have hpull : ∀ f : Fn p K 1,
      f ∈ Submodule.span K (Set.range (chi (p := p) ω (n := 1))) →
      (fun y : U p n => f (fun _ => y i)) ∈ low ω n (p - 1) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨α, rfl⟩ := h
      have heq : (fun y : U p n => chi ω α (fun _ => y i)) = chi ω (Pi.single i (α 0)) := by
        funext y
        simp only [chi, Fin.prod_univ_one]
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hji
          simp [Pi.single_eq_of_ne hji]
        · simp
      rw [heq]
      refine chi_low ?_
      have : NeZero p := ⟨hp.out.ne_zero⟩
      have hdeg : deg (Pi.single i (α 0) : U p n) = (α 0).val := by
        rw [deg, Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [Pi.single_eq_of_ne hji]
        · simp
      rw [hdeg]
      exact Nat.le_sub_one_of_lt (ZMod.val_lt (α 0))
    | zero => exact (low ω n _).zero_mem
    | add x y _ _ hx hy => exact (low ω n _).add_mem hx hy
    | smul c x _ hx => exact (low ω n _).smul_mem c hx
  exact hpull _ hmem

private def shift {n : ℕ} (hn : 0 < n) (k : ZMod p) (y : U p n) : U p n :=
  Function.update y ⟨0, hn⟩ (y ⟨0, hn⟩ + k)

private theorem shift_low {ω : K} (hωp : ω ^ p = 1) {n d : ℕ} (hn : 0 < n) (k : ZMod p)
    {f : Fn p K n} (hf : f ∈ low ω n d) :
    (fun y => f (shift hn k y)) ∈ low ω n d := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨α, hα, rfl⟩ := h
    have heq : (fun y => chi ω α (shift hn k y)) =
        (ω ^ (α ⟨0, hn⟩ * k).val) • chi ω α := by
      funext y
      simp only [Pi.smul_apply, smul_eq_mul, chi, shift]
      rw [← Finset.mul_prod_erase _ _ (mem_univ ⟨0, hn⟩),
        ← Finset.mul_prod_erase _ _ (mem_univ ⟨0, hn⟩), ← mul_assoc]
      congr 1
      · simp only [Function.update_self, mul_add]
        rw [pow_zmod_val_add hωp, add_comm]
      · refine Finset.prod_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [heq]
    exact (low ω n d).smul_mem _ (chi_low hα)
  | zero => exact (low ω n d).zero_mem
  | add x y _ _ hx hy => exact (low ω n d).add_mem hx hy
  | smul c x _ hx => exact (low ω n d).smul_mem c hx

/-! ### Approximating unbounded fan-in gates on `U p n` -/

open scoped Classical in
private theorem detector {ω : K} {n d : ℕ} (fs : List (Fn p K n))
    (hf : ∀ f ∈ fs, f ∈ low ω n d)
    (T : Finset (U p n)) (hT : ∀ y ∈ T, ∃ f ∈ fs, f y ≠ 0) :
    ∃ g ∈ low ω n d, (∀ y, (∀ f ∈ fs, f y = 0) → g y = 0) ∧
      2 * (T.filter fun y => g y = 0).card ≤ T.card := by
  classical
  induction fs generalizing T with
  | nil =>
    have h : T = ∅ := eq_empty_iff_forall_notMem.mpr (by simpa using hT)
    exact ⟨0, (low ω n d).zero_mem, by simp, by simp [h]⟩
  | cons f fs ih =>
    let A := T.filter fun y => f y = 0
    let B := T.filter fun y => f y ≠ 0
    have hAB : A.card + B.card = T.card := card_filter_add_card_filter_not ..
    obtain ⟨g0, hg0, hz, hA⟩ := ih (fun h hh => hf h (List.mem_cons_of_mem _ hh)) A (by
      intro y hy
      obtain ⟨hyT, hfy⟩ := mem_filter.mp hy
      obtain ⟨h, hh, hhy⟩ := hT y hyT
      exact ⟨h, (List.mem_cons.mp hh).resolve_left (fun he => hhy (he ▸ hfy)), hhy⟩)
    let Z (h : Fn p K n) (S : Finset (U p n)) := S.filter fun y => h y = 0
    have dis : Disjoint (Z g0 B) (Z (g0 + f) B) := by
      refine Finset.disjoint_left.mpr ?_
      intro y hy₁ hy₂
      obtain ⟨hyB, hyg⟩ := mem_filter.mp hy₁
      have hyf := (mem_filter.mp hyB).2
      have hyg2 := (mem_filter.mp hy₂).2
      simp [Pi.add_apply, hyg, hyf] at hyg2
    have hc : (Z g0 B).card + (Z (g0 + f) B).card ≤ B.card := by
      rw [← card_union_of_disjoint dis]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    obtain ⟨g, hg, hB⟩ :
        ∃ g : Fn p K n, (g = g0 ∨ g = g0 + f) ∧ 2 * (Z g B).card ≤ B.card := by
      by_cases h : 2 * (Z g0 B).card ≤ B.card
      · exact ⟨g0, Or.inl rfl, h⟩
      · exact ⟨g0 + f, Or.inr rfl, by omega⟩
    have hgA : Z g A = Z g0 A := by
      ext y
      by_cases h : y ∈ A
      · have hy := (mem_filter.mp h).2
        rcases hg with rfl | rfl <;> simp [Z, h, hy]
      · simp [Z, h]
    have hsum : (Z g A).card + (Z g B).card = (Z g T).card := by
      have e₁ : Z g A = (Z g T).filter fun y => f y = 0 := by ext; simp [Z, A, and_right_comm]
      have e₂ : Z g B = (Z g T).filter fun y => f y ≠ 0 := by ext; simp [Z, B, and_right_comm]
      rw [e₁, e₂, card_filter_add_card_filter_not]
    refine ⟨g, ?_, ?_, ?_⟩
    · rcases hg with rfl | rfl
      · exact hg0
      · exact (low ω n d).add_mem hg0 (hf f List.mem_cons_self)
    · intro y hall
      have hy := hz y (fun a ha => hall a (List.mem_cons_of_mem _ ha))
      rcases hg with rfl | rfl
      · exact hy
      · simp [hy, hall f List.mem_cons_self]
    · change 2 * (Z g T).card ≤ T.card
      change 2 * (Z g0 A).card ≤ A.card at hA
      rw [hgA] at hsum
      omega

private theorem approx_zero_aux [Fintype K] {ω : K} (hωp : ω ^ p = 1) {n d : ℕ}
    (fs : List (Fn p K n)) (hf : ∀ f ∈ fs, f ∈ low ω n d)
    (r : ℕ) (T : Finset (U p n)) (hT : ∀ y ∈ T, ∃ f ∈ fs, f y ≠ 0) :
    let M := Fintype.card K - 1
    ∃ P ∈ low ω n (M * r * d), (∀ y, (∀ f ∈ fs, f y = 0) → P y = 1) ∧
      ∃ B : Finset (U p n), 2 ^ r * B.card ≤ T.card ∧ ∀ y ∈ T, y ∉ B → P y = 0 := by
  classical
  intro M
  have hMpos : 0 < M := Nat.sub_pos_of_lt Fintype.one_lt_card
  induction r generalizing T with
  | zero => exact ⟨1, low_one ω n _, by simp, T, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨g, hg, hz, hhalf⟩ := detector fs hf T hT
    let S := T.filter fun y => g y = 0
    obtain ⟨P, hP, h1, B, hB, h0⟩ := ih S (fun y hy => hT y (mem_filter.mp hy).1)
    refine ⟨(1 - g ^ M) * P, ?_, ?_, B, ?_, ?_⟩
    · have hh := low_mul hωp ((low ω n _).sub_mem (low_one ω n _) (low_pow hωp M hg)) hP
      convert hh using 2
      ring
    · intro y hy
      simp [hz y hy, zero_pow hMpos.ne', h1 y hy]
    · rw [pow_succ]
      have hhalf' : 2 * S.card ≤ T.card := hhalf
      linarith
    · intro y hy hyb
      by_cases hgy : g y = 0
      · simp [h0 y (mem_filter.mpr ⟨hy, hgy⟩) hyb]
      · simp [FiniteField.pow_card_sub_one_eq_one (g y) hgy, M]

private def bit (b : Bool) : K := if b then 1 else 0

open scoped Classical in
private theorem approx_zero [Fintype K] {ω : K} (hωp : ω ^ p = 1) {n d : ℕ}
    (fs : List (Fn p K n)) (hf : ∀ f ∈ fs, f ∈ low ω n d) (r : ℕ) :
    let M := Fintype.card K - 1
    ∃ P ∈ low ω n (M * r * d), ∃ B : Finset (U p n),
      2 ^ r * B.card ≤ p ^ n ∧ ∀ y ∉ B,
        P y = bit (K := K) (fs.all fun f => decide (f y = 0)) := by
  classical
  intro M
  let T := univ.filter fun y : U p n => ∃ f ∈ fs, f y ≠ 0
  obtain ⟨P, hP, h1, B, hB, h0⟩ :=
    approx_zero_aux hωp fs hf r T (fun y hy => (mem_filter.mp hy).2)
  refine ⟨P, hP, B, hB.trans ?_, ?_⟩
  · have hcard : Fintype.card (U p n) = p ^ n := by
      have : NeZero p := ⟨hp.out.ne_zero⟩
      simp [U, ZMod.card]
    simpa [hcard] using T.card_le_univ
  · intro y hy
    by_cases hall : ∀ f ∈ fs, f y = 0
    · simpa [bit, h1 y hall] using hall
    · have hT : y ∈ T := by simpa [T] using hall
      rw [h0 y hT hy]
      have hfalse : (fs.all fun f => decide (f y = 0)) = false := by
        rw [List.all_eq_false]
        push Not at hall
        obtain ⟨f, hf, hne⟩ := hall
        exact ⟨f, hf, by simp [hne]⟩
      simp [bit, hfalse]

private theorem bit_not (b : Bool) : bit (K := K) (!b) = 1 - bit b := by
  cases b <;> simp [bit]

private theorem sum_bits (l : List ℕ) (v : ℕ → Bool) :
    ((l.map (fun i => bit (K := K) (v i))).sum : K) = ((l.filter v).length : ℕ) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    cases h : v i <;> simp [h, bit, add_comm]

private theorem bit_mod [Fintype K] {q : ℕ} [CharP K q] (l : List ℕ) (v : ℕ → Bool) :
    bit (K := K) (decide ((l.filter v).length % q = 0)) =
      1 - (l.map (fun i => bit (K := K) (v i))).sum ^ (Fintype.card K - 1) := by
  have hMpos : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  rw [sum_bits]
  have hh : (((l.filter v).length : ℕ) : K) = 0 ↔ (l.filter v).length % q = 0 := by
    rw [CharP.cast_eq_zero_iff K q, Nat.dvd_iff_mod_eq_zero]
  by_cases h : (l.filter v).length % q = 0
  · simp [bit, h, hh.mpr h, zero_pow hMpos.ne']
  · simp [bit, h, FiniteField.pow_card_sub_one_eq_one _ (mt hh.mp h)]

private theorem le_maximum {a : ℕ} {l : List ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact le_max_left ..
    · exact (ih hm).trans (le_max_right ..)

/-! ### Unary embedding of `U p n` into `Cube ((p - 1) * n)` -/

private def embed {n : ℕ} (y : U p n) : Cube ((p - 1) * n) :=
  fun k => decide ((finProdFinEquiv.symm k).1.val < (y (finProdFinEquiv.symm k).2).val)

private theorem bit_embed_mem_low {q : ℕ} [Fact q.Prime] [CharP K q] {ω : K}
    (hωp : ω ^ p = 1) (hω1 : ω ≠ 1) (hpq : p ≠ q) {n : ℕ} (k : Fin ((p - 1) * n)) :
    (fun y : U p n => bit (K := K) (embed y k)) ∈ low ω n (p - 1) :=
  single_coord_mem_low (q := q) hωp hω1 hpq (finProdFinEquiv.symm k).2
    (fun t => bit (decide ((finProdFinEquiv.symm k).1.val < t.val)))

private theorem modDec_embed {n : ℕ} (y : U p n) :
    modDec p (List.ofFn (embed y)) = decide (∑ i : Fin n, y i ≠ 0) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hlen : ((List.ofFn (embed y)).filter fun b => b).length = ∑ i : Fin n, (y i).val := by
    have hcount : ((List.ofFn (embed y)).filter fun b => b).length =
        (Finset.univ.filter fun k : Fin ((p - 1) * n) => embed y k = true).card := by
      rw [← List.countP_eq_length_filter, List.countP_ofFn]
    rw [hcount]
    have hcard :
        (Finset.univ.filter fun k : Fin ((p - 1) * n) => embed y k = true).card =
        (Finset.univ.filter fun a : Fin (p - 1) × Fin n => a.1.val < (y a.2).val).card := by
      refine Finset.card_bij (fun k _ => finProdFinEquiv.symm k) ?_ ?_ ?_
      · intro k hk
        simp only [mem_filter, mem_univ, true_and, embed, decide_eq_true_eq] at hk ⊢
        exact hk
      · intro k₁ _ k₂ _ h
        exact finProdFinEquiv.symm.injective h
      · intro a ha
        refine ⟨finProdFinEquiv a, ?_, by simp⟩
        simp only [mem_filter, mem_univ, true_and, embed, decide_eq_true_eq,
          Equiv.symm_apply_apply] at ha ⊢
        exact ha
    rw [hcard]
    have hprod :
        (Finset.univ.filter fun a : Fin (p - 1) × Fin n => a.1.val < (y a.2).val).card =
        ∑ i : Fin n, (Finset.univ.filter fun j : Fin (p - 1) => j.val < (y i).val).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun a _ => ⟨a.2, a.1⟩) ?_ ?_ ?_
      · intro a ha
        simp only [mem_filter, mem_univ, true_and, mem_sigma] at ha ⊢
        exact ha
      · intro a₁ _ a₂ _ h
        cases a₁; cases a₂
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact Prod.ext h.2 h.1
      · intro b hb
        refine ⟨(b.2, b.1), ?_, rfl⟩
        simp only [mem_sigma, mem_univ, mem_filter, true_and] at hb ⊢
        exact hb
    rw [hprod]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlt : (y i).val ≤ p - 1 := Nat.le_sub_one_of_lt (ZMod.val_lt (y i))
    have hbij :
        (Finset.univ.filter fun j : Fin (p - 1) => j.val < (y i).val).card =
        (Finset.range (y i).val).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        simp only [mem_filter, mem_univ, true_and, mem_range] at hj ⊢
        exact hj
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro m hm
        have hm' : m < (y i).val := Finset.mem_range.mp hm
        refine ⟨⟨m, lt_of_lt_of_le hm' hlt⟩, ?_, rfl⟩
        simp [hm']
    rw [hbij, Finset.card_range]
  unfold modDec
  rw [hlen]
  have hmod : (∑ i : Fin n, (y i).val) % p = 0 ↔ ∑ i : Fin n, y i = 0 := by
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
    simp [Nat.cast_sum]
  simp [hmod]

/-! ### From gates to flat circuits on `U p n` -/

private def predBound (ds : List ℕ) (l : List ℕ) :=
  (l.map fun i => ds.getD i 0).foldr max 0

private theorem approx_gate [Fintype K] {q : ℕ} [Fact q.Prime] [CharP K q] {ω : K}
    (hωp : ω ^ p = 1) (hω1 : ω ≠ 1) (hpq : p ≠ q)
    {n : ℕ} (r : ℕ) (hr : 0 < r) (ds : List ℕ) (w : ℕ → Fn p K n)
    (hw : ∀ i, w i ∈ low ω n ((p - 1) * ((Fintype.card K - 1) * r) ^ ds.getD i 0))
    (g : ACGate ((p - 1) * n)) (hm : ModOnly q [g]) :
    let M := Fintype.card K - 1
    ∃ P ∈ low ω n ((p - 1) * (M * r) ^ gateDepthOf ds g), ∃ B : Finset (U p n),
      2 ^ r * B.card ≤ p ^ n ∧ ∀ y ∉ B, ∀ vs : List Bool,
        (∀ i, w i y = bit (vs.getD i false)) → P y = bit (gateValue vs (embed y) g) := by
  classical
  intro M
  have hMpos : 0 < M := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hpos : 0 < M * r := Nat.mul_pos hMpos hr
  have hw' (l : List ℕ) (i : ℕ) (hi : i ∈ l) :
      w i ∈ low ω n ((p - 1) * (M * r) ^ predBound ds l) :=
    low_mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos
      (le_maximum (List.mem_map_of_mem (f := (ds.getD · 0)) hi)))) (hw i)
  cases g with
  | const b =>
    refine ⟨(fun _ => bit b), ?_, ∅, by simp, by simp [gateValue]⟩
    cases b
    · exact (low ω n _).zero_mem
    · exact low_one ω n _
  | var k =>
    refine ⟨fun y => bit (embed y k), ?_, ∅, by simp, by simp [gateValue]⟩
    simpa [gateDepthOf] using bit_embed_mem_low (q := q) hωp hω1 hpq k
  | notGate i =>
    refine ⟨1 - w i, ?_, ∅, by simp, ?_⟩
    · exact low_mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (Nat.le_succ _)))
        ((low ω n _).sub_mem (low_one ω n _) (hw i))
    · intro y _ vs hv
      simp [gateValue, bit_not, hv]
  | orGate l =>
    obtain ⟨P, hP, B, hB, hall⟩ := approx_zero hωp (l.map w)
      (fun f h => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        exact hw' l i hi) r
    refine ⟨1 - P, ?_, B, hB, ?_⟩
    · have hdeg : M * r * ((p - 1) * (M * r) ^ predBound ds l) =
          (p - 1) * (M * r) ^ gateDepthOf ds (ACGate.orGate (n := (p - 1) * n) l) := by
        simp only [gateDepthOf, predBound, pow_succ]
        ring
      rw [hdeg] at hP
      exact (low ω n _).sub_mem (low_one ω n _) hP
    · intro y hy vs hv
      simp only [Pi.sub_apply, Pi.one_apply, hall y hy, gateValue, hv, List.all_map,
        Function.comp_def]
      by_cases h : l.any (fun i => vs.getD i false) = true
      · have hnot : (l.all fun i => decide (bit (K := K) (vs.getD i false) = 0)) = false := by
          obtain ⟨i, hi, hvi⟩ := List.any_eq_true.mp h
          rw [List.all_eq_false]
          exact ⟨i, hi, by rw [hvi]; simp [bit]⟩
        rw [h, hnot]
        simp [bit]
      · have hall0 : (l.all fun i => decide (bit (K := K) (vs.getD i false) = 0)) = true := by
          rw [List.all_eq_true]
          intro i hi
          have hvi : vs.getD i false = false := by
            by_contra hne
            have htrue : vs.getD i false = true := by cases h' : vs.getD i false <;> simp_all
            exact h (List.any_eq_true.mpr ⟨i, hi, htrue⟩)
          rw [hvi]
          simp [bit]
        have hf : l.any (fun i => vs.getD i false) = false := Bool.eq_false_iff.mpr h
        rw [hf, hall0]
        simp [bit]
  | andGate l =>
    obtain ⟨P, hP, B, hB, hall⟩ := approx_zero hωp (l.map (fun i => 1 - w i))
      (fun f h => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        exact (low ω n _).sub_mem (low_one ω n _) (hw' l i hi)) r
    refine ⟨P, ?_, B, hB, ?_⟩
    · have hdeg : M * r * ((p - 1) * (M * r) ^ predBound ds l) =
          (p - 1) * (M * r) ^ gateDepthOf ds (ACGate.andGate (n := (p - 1) * n) l) := by
        simp only [gateDepthOf, predBound, pow_succ]
        ring
      rwa [hdeg] at hP
    · intro y hy vs hv
      have hh (b : Bool) : (1 - bit (K := K) b = 0) ↔ b = true := by
        cases b <;> simp [bit]
      rw [hall y hy]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp [gateValue, hv, hh]
  | modGate m l =>
    have hm' : m = q := hm (.modGate m l) List.mem_cons_self
    subst m
    let S := (l.map w).sum
    have hS : S ∈ low ω n ((p - 1) * (M * r) ^ predBound ds l) :=
      sum_low _ (by simpa using hw' l)
    refine ⟨1 - S ^ M, ?_, ∅, by simp, ?_⟩
    · apply low_mono _ ((low ω n _).sub_mem (low_one ω n _) (low_pow hωp M hS))
      change M * ((p - 1) * (M * r) ^ predBound ds l) ≤ (p - 1) * (M * r) ^ (predBound ds l + 1)
      rw [pow_succ]
      have h1 : M ≤ M * r := Nat.le_mul_of_pos_right M hr
      calc
        M * ((p - 1) * (M * r) ^ predBound ds l) =
            (p - 1) * (M * r) ^ predBound ds l * M := by ring
        _ ≤ (p - 1) * (M * r) ^ predBound ds l * (M * r) := Nat.mul_le_mul_left _ h1
        _ = (p - 1) * ((M * r) ^ predBound ds l * (M * r)) := by ring
    · intro y _ vs hv
      have hq0 : q ≠ 0 := (Fact.out : q.Prime).ne_zero
      have he : S y = (l.map fun i => bit (K := K) (vs.getD i false)).sum := by
        dsimp [S]
        clear hS S hm
        induction l with
        | nil => rfl
        | cons i l ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, hv, ih]
      simp [gateValue, he, bit_mod, M, hq0]

private theorem getD_snoc {α : Type*} (l : List α) (a d : α) (j : ℕ) :
    (l ++ [a]).getD j d = if j = l.length then a else l.getD j d := by
  by_cases h : j < l.length
  · rw [List.getD_append _ _ _ _ h]
    simp only [h.ne, ite_false]
  rw [List.getD_append_right _ _ _ _ (by omega)]
  split_ifs with heq
  · simp [heq]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private theorem approx_circuit [Fintype K] {q : ℕ} [Fact q.Prime] [CharP K q] {ω : K}
    (hωp : ω ^ p = 1) (hω1 : ω ≠ 1) (hpq : p ≠ q)
    {n : ℕ} (r : ℕ) (hr : 0 < r) (C : List (ACGate ((p - 1) * n))) (hm : ModOnly q C) :
    let M := Fintype.card K - 1
    ∃ w : ℕ → Fn p K n,
      (∀ i, w i ∈ low ω n ((p - 1) * (M * r) ^ (circuitDepths C).getD i 0)) ∧
      ∃ B : Finset (U p n), 2 ^ r * B.card ≤ C.length * p ^ n ∧ ∀ y ∉ B,
        ∀ i, w i y = bit ((circuitEval C (embed y)).getD i false) := by
  classical
  intro M
  induction C using List.reverseRecOn with
  | nil =>
    refine ⟨0, fun _ => (low ω n _).zero_mem, ∅, by simp, ?_⟩
    simp [circuitEval, bit]
  | append_singleton C g ih =>
    obtain ⟨w, hw, B, hB, he⟩ := ih (fun a ha => hm a (by simp [ha]))
    obtain ⟨P, hP, E, hE, hg⟩ := approx_gate hωp hω1 hpq r hr _ w hw g
      (fun a ha => hm a (List.mem_append_right _ ha))
    refine ⟨fun i => if i = C.length then P else w i, ?_, B ∪ E, ?_, ?_⟩
    · intro i
      rw [circuitDepths_append_singleton, getD_snoc, length_circuitDepths]
      dsimp only
      split_ifs
      · exact hP
      · exact hw i
    · calc
        2 ^ r * (B ∪ E).card ≤ 2 ^ r * (B.card + E.card) :=
          Nat.mul_le_mul_left _ (card_union_le ..)
        _ ≤ C.length * p ^ n + p ^ n := by rw [Nat.mul_add]; omega
        _ = (C ++ [g]).length * p ^ n := by simp [Nat.add_mul]
    · intro y hy i
      have ⟨hyB, hyE⟩ := not_or.mp (mt mem_union.mpr hy)
      rw [circuitEval_append_singleton, getD_snoc, length_circuitEval]
      dsimp only
      split_ifs
      · exact hg y hyE _ (he y hyB)
      · exact he y hyB i

private theorem gate_depth_le {N : ℕ} (C : List (ACGate N)) (i : ℕ) :
    (circuitDepths C).getD i 0 ≤ circuitDepth C := by
  by_cases h : i < (circuitDepths C).length
  · rw [List.getD_eq_getElem _ _ h]
    exact le_maximum (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

/-! ### Dimension lower bound from approximating `MOD_p` -/

private theorem exists_shift_deg_le {n : ℕ} (α : U p n) :
    ∃ t : ZMod p, deg (α + fun _ => t) ≤ n * (p - 1) / 2 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hsum_one : ∀ a : ZMod p, 2 * ∑ t : ZMod p, (a + t).val = p * (p - 1) := by
    intro a
    have hshift : ∑ t : ZMod p, (a + t).val = ∑ t : ZMod p, t.val :=
      Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)
    rw [hshift]
    have hfin : ∑ t : ZMod p, t.val = ∑ k ∈ Finset.range p, k := by
      refine Finset.sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
      · intro t _
        exact Finset.mem_range.mpr (ZMod.val_lt t)
      · intro t₁ _ t₂ _ h
        exact (ZMod.val_injective p) h
      · intro k hk
        refine ⟨(k : ZMod p), mem_univ _, ?_⟩
        exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
      · intro _ _; rfl
    rw [hfin]
    have htri := Finset.sum_range_id_mul_two p
    omega
  have hsum : 2 * ∑ t : ZMod p, deg (α + fun _ => t) = p * (n * (p - 1)) := by
    simp only [deg, Pi.add_apply]
    rw [Finset.sum_comm, Finset.mul_sum]
    simp_rw [hsum_one]
    simp [mul_left_comm]
  have hex : ∃ t ∈ (Finset.univ : Finset (ZMod p)),
      2 * deg (α + fun _ => t) ≤ n * (p - 1) := by
    by_contra! hall
    have hlt : ∑ _t ∈ (Finset.univ : Finset (ZMod p)), n * (p - 1) <
        ∑ t ∈ (Finset.univ : Finset (ZMod p)), 2 * deg (α + fun _ => t) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => hall t (mem_univ t))
    have hlhs : ∑ _t ∈ (Finset.univ : Finset (ZMod p)), n * (p - 1) = p * (n * (p - 1)) := by
      simp [ZMod.card]
    have hrhs : ∑ t ∈ (Finset.univ : Finset (ZMod p)), 2 * deg (α + fun _ => t) =
        p * (n * (p - 1)) := by
      rw [← Finset.mul_sum, hsum]
    omega
  obtain ⟨t, _, ht⟩ := hex
  exact ⟨t, by omega⟩

private theorem card_good_le_low_card {q : ℕ} [Fact q.Prime] [CharP K q] {ω : K}
    (hωp : ω ^ p = 1) (hω1 : ω ≠ 1) (hpq : p ≠ q)
    {n D : ℕ} (hn : 0 < n) {f : Fn p K n} (hf : f ∈ low ω n D)
    (B : Finset (U p n))
    (hB : ∀ y ∉ B, f y = bit (K := K) (modDec p (List.ofFn (embed y)))) :
    ∃ B' : Finset (U p n), B'.card ≤ p * B.card ∧
      (B'ᶜ).card ≤ (univ.filter fun α : U p n =>
        deg α ≤ n * (p - 1) / 2 + (p - 1) * D).card := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let B' : Finset (U p n) := Finset.univ.biUnion fun k : ZMod p => B.image (shift hn (-k))
  have hB'_card : B'.card ≤ p * B.card := by
    calc
      B'.card ≤ ∑ k : ZMod p, (B.image (shift hn (-k))).card := Finset.card_biUnion_le
      _ ≤ ∑ _k : ZMod p, B.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = p * B.card := by simp [ZMod.card]
  have hshift_notMem : ∀ y ∉ B', ∀ k : ZMod p, shift hn k y ∉ B := by
    intro y hy k hmem
    apply hy
    refine Finset.mem_biUnion.mpr
      ⟨k, mem_univ k, Finset.mem_image.mpr ⟨shift hn k y, hmem, ?_⟩⟩
    funext i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      simp [shift]
    · simp [shift, hi]
  let R : Fn p K n := ∑ k : ZMod p, (ω ^ (-k).val) • (1 - fun y => f (shift hn k y))
  have hR_low : R ∈ low ω n D := by
    refine Submodule.sum_mem _ fun k _ => (low ω n D).smul_mem _ ?_
    exact (low ω n D).sub_mem (low_one ω n D) (shift_low hωp hn k hf)
  have hR_eq : ∀ y ∉ B', R y = chi ω (fun _ => 1) y := by
    intro y hy
    have hsum_shift : ∀ k : ZMod p, ∑ i : Fin n, shift hn k y i = (∑ i : Fin n, y i) + k := by
      intro k
      rw [← Finset.add_sum_erase _ _ (mem_univ ⟨0, hn⟩),
        ← Finset.add_sum_erase _ _ (mem_univ ⟨0, hn⟩)]
      have hrest : ∑ i ∈ univ.erase ⟨0, hn⟩, shift hn k y i =
          ∑ i ∈ univ.erase ⟨0, hn⟩, y i :=
        Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [hrest]
      simp only [shift, Function.update_self]
      ring
    have hval : ∀ k : ZMod p,
        (1 - f (shift hn k y)) = if k = -∑ i : Fin n, y i then 1 else 0 := by
      intro k
      rw [hB _ (hshift_notMem y hy k), modDec_embed, hsum_shift k]
      by_cases hk : k = -∑ i : Fin n, y i
      · subst hk
        simp [bit]
      · have hne : (∑ i : Fin n, y i) + k ≠ 0 := by
          intro h0
          exact hk (eq_neg_of_add_eq_zero_right h0)
        simp [bit, hk, hne]
    have hRy : R y = ω ^ (∑ i : Fin n, y i).val := by
      simp only [R, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.one_apply]
      rw [Finset.sum_eq_single (-∑ i : Fin n, y i)]
      · simp [hval]
      · intro k _ hk
        simp [hval k, hk]
      · simp
    rw [hRy]
    have hprod : ∀ s : Finset (Fin n),
        ∏ i ∈ s, ω ^ (y i).val = ω ^ (∑ i ∈ s, y i).val := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_zmod_val_add hωp]
    simpa [chi] using (hprod Finset.univ).symm
  let E := B'ᶜ
  let Dtot := n * (p - 1) / 2 + (p - 1) * D
  let restrict : low (p := p) ω n Dtot →ₗ[K] (E → K) :=
    { toFun := fun g y => g.val y.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hsurj : Function.Surjective restrict := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro g _
    have hfull : (fun y : U p n => if hy : y ∈ E then g ⟨y, hy⟩ else 0) ∈
        Submodule.span K (Set.range (chi (p := p) ω (n := n))) := by
      rw [chi_span (q := q) hωp hω1 hpq]; trivial
    have hgen : ∀ F : Fn p K n,
        F ∈ Submodule.span K (Set.range (chi (p := p) ω (n := n))) →
        (fun y : E => F y.val) ∈ LinearMap.range restrict := by
      intro F hF
      induction hF using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨α, rfl⟩ := h
        obtain ⟨t, ht⟩ := exists_shift_deg_le (p := p) α
        let h_fn : Fn p K n := chi ω (α + fun _ => t) * R ^ (-t).val
        have hh_low : h_fn ∈ low ω n Dtot := by
          have h1 : chi ω (α + fun _ => t) ∈ low ω n (n * (p - 1) / 2) := chi_low ht
          have h2 : R ^ (-t).val ∈ low ω n ((p - 1) * D) :=
            low_mono (Nat.mul_le_mul_right D (Nat.le_sub_one_of_lt (ZMod.val_lt (-t))))
              (low_pow hωp (-t).val hR_low)
          exact low_mul hωp h1 h2
        refine ⟨⟨h_fn, hh_low⟩, ?_⟩
        funext y
        change h_fn y.val = chi ω α y.val
        have hyB' : y.val ∉ B' := Finset.mem_compl.mp y.property
        have hpow_chi : (chi (p := p) ω (fun _ : Fin n => (1 : ZMod p))) ^ (-t).val =
            chi ω (fun _ => -t) := by
          have haux : ∀ k : ℕ, (chi (p := p) ω (fun _ : Fin n => (1 : ZMod p))) ^ k =
              chi ω (fun _ => (k : ZMod p)) := by
            intro k
            induction k with
            | zero =>
              rw [pow_zero, Nat.cast_zero]
              change (1 : Fn p K n) = chi ω (0 : U p n)
              exact (chi_zero (p := p) ω (n := n)).symm
            | succ k ih =>
              rw [pow_succ, ih, chi_mul hωp]
              congr 1
              funext _
              simp
          simpa [ZMod.natCast_zmod_val] using haux (-t).val
        simp only [h_fn, Pi.mul_apply, Pi.pow_apply, hR_eq y.val hyB']
        change chi ω (α + fun _ => t) y.val *
          ((chi ω (fun _ : Fin n => (1 : ZMod p))) ^ (-t).val) y.val = chi ω α y.val
        rw [hpow_chi, ← Pi.mul_apply, chi_mul hωp]
        congr 1
        funext i
        simp
      | zero => exact (LinearMap.range restrict).zero_mem
      | add x y _ _ hx hy => exact (LinearMap.range restrict).add_mem hx hy
      | smul c x _ hx => exact (LinearMap.range restrict).smul_mem c hx
    have hg' := hgen _ hfull
    convert hg' using 1
    funext y
    simp [y.property]
  have hfin_le : Module.finrank K (E → K) ≤ Module.finrank K (low (p := p) ω n Dtot) :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  have hlow_le : Module.finrank K (low (p := p) ω n Dtot) ≤
      (univ.filter fun α : U p n => deg α ≤ Dtot).card := by
    let S := univ.filter fun α : U p n => deg α ≤ Dtot
    have hsp : low (p := p) ω n Dtot =
        Submodule.span K (Set.range fun α : S => chi ω α.val) := by
      simp only [low, S]
      congr 1
      ext f
      simp
    rw [hsp]
    have hle1 := finrank_span_le_card (R := K) (Set.range fun α : S => chi ω α.val)
    have hle2 : (Set.range fun α : S => chi ω α.val).toFinset.card ≤ S.card := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    exact hle1.trans hle2
  have hE : Module.finrank K (E → K) = E.card := by
    rw [Module.finrank_pi_fintype]
    simp
  refine ⟨B', hB'_card, ?_⟩
  change E.card ≤ _
  rw [← hE]
  exact hfin_le.trans hlow_le

end Characters

/-! ### Paley–Zygmund anti-concentration on `U p n` -/

section PaleyZygmund

variable {p : ℕ} [hp : Fact p.Prime]

private def X (a : ZMod p) : ℤ := 2 * (a.val : ℤ) - (p - 1 : ℤ)

private def v₂ (p : ℕ) [NeZero p] : ℤ := ∑ a : ZMod p, (X a) ^ 2

private def v₄ (p : ℕ) [NeZero p] : ℤ := ∑ a : ZMod p, (X a) ^ 4

private theorem sum_X : ∑ a : ZMod p, X a = 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hsum : 2 * ∑ a : ZMod p, a.val = p * (p - 1) := by
    have hfin : ∑ t : ZMod p, t.val = ∑ k ∈ Finset.range p, k := by
      refine Finset.sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
      · intro t _; exact Finset.mem_range.mpr (ZMod.val_lt t)
      · intro t₁ _ t₂ _ h; exact (ZMod.val_injective p) h
      · intro k hk
        exact ⟨(k : ZMod p), mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩
      · intro _ _; rfl
    rw [hfin]
    have htri := Finset.sum_range_id_mul_two p
    omega
  simp only [X, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul]
  have hsumZ : (2 : ℤ) * (∑ a : ZMod p, (a.val : ℤ)) = (p : ℤ) * ((p : ℤ) - 1) := by
    have h1 : (p : ℤ) - 1 = ((p - 1 : ℕ) : ℤ) := by
      have := hp.out.one_lt
      omega
    rw [h1]
    exact_mod_cast hsum
  linarith

private theorem v₂_pos [NeZero p] : 0 < v₂ p := by
  have h0 : 0 < (X (0 : ZMod p)) ^ 2 := by
    have hp1 : 1 < p := hp.out.one_lt
    have hX0 : X (0 : ZMod p) = -(p - 1 : ℤ) := by simp [X]
    rw [hX0]
    nlinarith
  have hle : (X (0 : ZMod p)) ^ 2 ≤ v₂ p :=
    Finset.single_le_sum (fun a _ => sq_nonneg (X a)) (mem_univ 0)
  omega

omit hp in
private theorem v₄_nonneg [NeZero p] : 0 ≤ v₄ p :=
  Finset.sum_nonneg fun a _ => by positivity

private def S {n : ℕ} (α : U p n) : ℤ := ∑ i : Fin n, X (α i)

omit hp in
private theorem S_cons {n : ℕ} (a : ZMod p) (α : U p n) :
    S (Fin.cons a α) = X a + S α := by
  simp only [S, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private theorem sum_S {n : ℕ} : ∑ α : U p n, S α = 0 := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have heq := Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => ZMod p)
      (fun x => S (Fin.cons x.1 x.2)) (fun α => S α) (fun _ => rfl)
    rw [← heq, Fintype.sum_prod_type]
    simp only [S_cons, Finset.sum_add_distrib, ih, add_zero, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, sum_X, mul_zero]

private theorem mul_sum_S_sq [NeZero p] {n : ℕ} :
    (p : ℤ) * ∑ α : U p n, (S α) ^ 2 = (n : ℤ) * (p : ℤ) ^ n * v₂ p := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have heq := Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => ZMod p)
      (fun x => (S (Fin.cons x.1 x.2)) ^ 2) (fun α => (S α) ^ 2) (fun _ => rfl)
    rw [← heq, Fintype.sum_prod_type]
    have hstep : ∀ a : ZMod p, ∀ α : U p n,
        (S (Fin.cons a α)) ^ 2 = (X a) ^ 2 + 2 * X a * S α + (S α) ^ 2 := fun a α => by
      rw [S_cons]; ring
    simp only [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, sum_S, mul_zero, add_zero]
    have hcardU : (Finset.univ : Finset (U p n)).card = p ^ n := by
      simp [U, ZMod.card]
    simp only [Finset.sum_const, hcardU, nsmul_eq_mul, Finset.card_univ, ZMod.card]
    rw [← Finset.mul_sum]
    have hv : ∑ a : ZMod p, (X a) ^ 2 = v₂ p := rfl
    rw [hv, mul_add]
    have h2 : (p : ℤ) * ((p : ℤ) * ∑ α : U p n, (S α) ^ 2) =
        (p : ℤ) * ((n : ℤ) * (p : ℤ) ^ n * v₂ p) := congrArg ((p : ℤ) * ·) ih
    push_cast
    rw [h2]
    ring

private theorem mul_sum_S_pow_four [NeZero p] {n : ℕ} :
    (p : ℤ) ^ 2 * ∑ α : U p n, (S α) ^ 4 =
      (n : ℤ) * (p : ℤ) ^ (n + 1) * v₄ p +
        3 * (n : ℤ) * ((n : ℤ) - 1) * (p : ℤ) ^ n * (v₂ p) ^ 2 := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have heq := Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => ZMod p)
      (fun x => (S (Fin.cons x.1 x.2)) ^ 4) (fun α => (S α) ^ 4) (fun _ => rfl)
    rw [← heq, Fintype.sum_prod_type]
    have hstep : ∀ a : ZMod p, ∀ α : U p n,
        (S (Fin.cons a α)) ^ 4 =
          (X a) ^ 4 + 4 * (X a) ^ 3 * S α + 6 * (X a) ^ 2 * (S α) ^ 2 +
            4 * X a * (S α) ^ 3 + (S α) ^ 4 := fun a α => by
      rw [S_cons]; ring
    simp_rw [hstep, Finset.sum_add_distrib]
    have h1 : ∀ a : ZMod p, ∑ α : U p n, 4 * (X a) ^ 3 * S α = 0 := fun a => by
      rw [← Finset.mul_sum, sum_S, mul_zero]
    have h2 : ∑ a : ZMod p, ∑ α : U p n, 4 * X a * (S α) ^ 3 = 0 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_X, mul_zero, zero_mul]
    simp_rw [h1, Finset.sum_const_zero, add_zero]
    rw [h2, add_zero]
    have hcardU : (Finset.univ : Finset (U p n)).card = p ^ n := by
      simp [U, ZMod.card]
    have hterm1 : ∑ a : ZMod p, ∑ _α : U p n, (X a) ^ 4 = (p : ℤ) ^ n * v₄ p := by
      simp only [Finset.sum_const, hcardU, nsmul_eq_mul, ← Finset.mul_sum]
      push_cast
      rfl
    have hterm2 : ∑ a : ZMod p, ∑ α : U p n, 6 * (X a) ^ 2 * (S α) ^ 2 =
        6 * v₂ p * ∑ α : U p n, (S α) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      rfl
    have hterm3 : ∑ _a : ZMod p, ∑ α : U p n, (S α) ^ 4 =
        (p : ℤ) * ∑ α : U p n, (S α) ^ 4 := by
      simp [Finset.sum_const, ZMod.card]
    rw [hterm1, hterm2, hterm3]
    have hsq := mul_sum_S_sq (p := p) (n := n)
    have h3 : (p : ℤ) ^ 2 * ((p : ℤ) * ∑ α : U p n, (S α) ^ 4) =
        (p : ℤ) * ((p : ℤ) ^ 2 * ∑ α : U p n, (S α) ^ 4) := by ring
    have h4 : (p : ℤ) ^ 2 * (6 * v₂ p * ∑ α : U p n, (S α) ^ 2) =
        6 * (p : ℤ) * v₂ p * ((p : ℤ) * ∑ α : U p n, (S α) ^ 2) := by ring
    rw [mul_add, mul_add, h3, ih, h4, hsq]
    push_cast
    ring

private def flip {n : ℕ} (α : U p n) : U p n := fun i => -(1 : ZMod p) - α i

private theorem flip_involutive {n : ℕ} : Function.Involutive (flip (p := p) (n := n)) := by
  intro α
  funext i
  simp [flip]

private theorem S_flip {n : ℕ} (α : U p n) : S (flip α) = -S α := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  simp only [S, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hval : (flip α i).val = p - 1 - (α i).val := by
    have hlt : (α i).val < p := ZMod.val_lt (α i)
    have hmod : (p - 1 - (α i).val : ℕ) < p := by omega
    have hcast : ((p - 1 - (α i).val : ℕ) : ZMod p) = flip α i := by
      have hp1 : 1 ≤ p := hp.out.pos
      have hle : (α i).val ≤ p - 1 := Nat.le_sub_one_of_lt hlt
      simp only [flip]
      rw [Nat.cast_sub hle, Nat.cast_sub hp1, ZMod.natCast_self, ZMod.natCast_zmod_val,
        Nat.cast_one, zero_sub]
    rw [← hcast, ZMod.val_natCast_of_lt hmod]
  simp only [X, hval]
  have hlt : (α i).val < p := ZMod.val_lt (α i)
  omega

/-- Paley–Zygmund anti-concentration: when `n` dominates `Δ ^ 2` and `v₄`, at most `31 / 32` of
all tuples `α : U p n` satisfy `deg α ≤ n * (p - 1) / 2 + Δ`. -/
private theorem card_deg_le_bound [NeZero p] {n Δ : ℕ}
    (hΔ : 2 * (p : ℤ) * (2 * (Δ : ℤ)) ^ 2 ≤ (n : ℤ) * v₂ p)
    (hv₄ : (p : ℤ) * v₄ p ≤ (n : ℤ) * (v₂ p) ^ 2)
    (hn : 0 < n) :
    32 * (univ.filter fun α : U p n => deg α ≤ n * (p - 1) / 2 + Δ).card ≤ 31 * p ^ n := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.out.pos
  have hv2_pos : 0 < v₂ p := v₂_pos
  let T : Finset (U p n) := univ.filter fun α => (2 * (Δ : ℤ)) ^ 2 < (S α) ^ 2
  let Tpos : Finset (U p n) := univ.filter fun α => 2 * (Δ : ℤ) < S α
  let Tneg : Finset (U p n) := univ.filter fun α => S α < -(2 * (Δ : ℤ))
  have hT_split : T.card = 2 * Tpos.card := by
    have hunion : T = Tpos ∪ Tneg := by
      ext α
      simp only [T, Tpos, Tneg, mem_union, mem_filter, mem_univ, true_and]
      have hΔ0 : (0 : ℤ) ≤ 2 * (Δ : ℤ) := by positivity
      constructor
      · intro h
        by_contra hnot
        push Not at hnot
        have : (S α) ^ 2 ≤ (2 * (Δ : ℤ)) ^ 2 := by nlinarith
        omega
      · rintro (h | h) <;> nlinarith
    have hdisj : Disjoint Tpos Tneg := by
      refine Finset.disjoint_left.mpr fun α h1 h2 => ?_
      simp only [Tpos, Tneg, mem_filter, mem_univ, true_and] at h1 h2
      omega
    have hsym : Tneg.card = Tpos.card := by
      refine Finset.card_bij (fun α _ => flip α) ?_ ?_ ?_
      · intro α hα
        simp only [Tneg, Tpos, mem_filter, mem_univ, true_and] at hα ⊢
        rw [S_flip]; omega
      · intro α₁ _ α₂ _ h
        exact flip_involutive.injective h
      · intro α hα
        refine ⟨flip α, ?_, flip_involutive α⟩
        simp only [Tneg, Tpos, mem_filter, mem_univ, true_and] at hα ⊢
        rw [S_flip]; omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, hsym, two_mul]
  -- Lower bound `∑_{α ∈ T} (S α)^2`.
  have hsumT : (n : ℤ) * (p : ℤ) ^ n * v₂ p ≤ 2 * (p : ℤ) * ∑ α ∈ T, (S α) ^ 2 := by
    have hsplit :
        ∑ α ∈ T, (S α) ^ 2 + ∑ α ∈ Tᶜ, (S α) ^ 2 = ∑ α : U p n, (S α) ^ 2 :=
      Finset.sum_add_sum_compl T _
    have hcompl : ∑ α ∈ Tᶜ, (S α) ^ 2 ≤ (p : ℤ) ^ n * (2 * (Δ : ℤ)) ^ 2 := by
      calc
        ∑ α ∈ Tᶜ, (S α) ^ 2 ≤ ∑ _α ∈ Tᶜ, (2 * (Δ : ℤ)) ^ 2 := by
          refine Finset.sum_le_sum fun α hα => ?_
          simp only [T, mem_compl, mem_filter, mem_univ, true_and, not_lt] at hα
          exact hα
        _ = (Tᶜ.card : ℤ) * (2 * (Δ : ℤ)) ^ 2 := by simp
        _ ≤ (p : ℤ) ^ n * (2 * (Δ : ℤ)) ^ 2 := by
          have hle : Tᶜ.card ≤ p ^ n := by
            have hcardU : Fintype.card (U p n) = p ^ n := by
              simp [U, ZMod.card]
            simpa [hcardU] using Tᶜ.card_le_univ
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (sq_nonneg _)
    have hsq := mul_sum_S_sq (p := p) (n := n)
    have h1 : (p : ℤ) * ∑ α ∈ T, (S α) ^ 2 + (p : ℤ) * ∑ α ∈ Tᶜ, (S α) ^ 2 =
        (n : ℤ) * (p : ℤ) ^ n * v₂ p := by
      rw [← mul_add, hsplit, hsq]
    have h2 :
        2 * ((p : ℤ) * ∑ α ∈ Tᶜ, (S α) ^ 2) ≤ (n : ℤ) * (p : ℤ) ^ n * v₂ p := by
      have hp_pow : (0 : ℤ) ≤ (p : ℤ) ^ n := by positivity
      calc
        2 * ((p : ℤ) * ∑ α ∈ Tᶜ, (S α) ^ 2)
            ≤ 2 * ((p : ℤ) * ((p : ℤ) ^ n * (2 * (Δ : ℤ)) ^ 2)) := by
              gcongr
        _ = (p : ℤ) ^ n * (2 * (p : ℤ) * (2 * (Δ : ℤ)) ^ 2) := by ring
        _ ≤ (p : ℤ) ^ n * ((n : ℤ) * v₂ p) := mul_le_mul_of_nonneg_left hΔ hp_pow
        _ = (n : ℤ) * (p : ℤ) ^ n * v₂ p := by ring
    linarith
  -- Upper bound `p^2 * ∑_{α ∈ T} (S α)^4`.
  have hfourT : (p : ℤ) ^ 2 * ∑ α ∈ T, (S α) ^ 4 ≤
      4 * (n : ℤ) ^ 2 * (p : ℤ) ^ n * (v₂ p) ^ 2 := by
    have hsub : ∑ α ∈ T, (S α) ^ 4 ≤ ∑ α : U p n, (S α) ^ 4 :=
      Finset.sum_le_univ_sum_of_nonneg fun α => by positivity
    have hmul :
        (p : ℤ) ^ 2 * ∑ α ∈ T, (S α) ^ 4 ≤ (p : ℤ) ^ 2 * ∑ α : U p n, (S α) ^ 4 :=
      mul_le_mul_of_nonneg_left hsub (sq_nonneg _)
    rw [mul_sum_S_pow_four] at hmul
    have hp_pow : (0 : ℤ) ≤ (p : ℤ) ^ n := by positivity
    have hn_nonneg : (0 : ℤ) ≤ (n : ℤ) := by positivity
    have h1 : (n : ℤ) * (p : ℤ) ^ (n + 1) * v₄ p ≤
        (n : ℤ) ^ 2 * (p : ℤ) ^ n * (v₂ p) ^ 2 := by
      calc
        (n : ℤ) * (p : ℤ) ^ (n + 1) * v₄ p =
            (n : ℤ) * (p : ℤ) ^ n * ((p : ℤ) * v₄ p) := by
          rw [pow_succ]; ring
        _ ≤ (n : ℤ) * (p : ℤ) ^ n * ((n : ℤ) * (v₂ p) ^ 2) :=
          mul_le_mul_of_nonneg_left hv₄ (mul_nonneg hn_nonneg hp_pow)
        _ = (n : ℤ) ^ 2 * (p : ℤ) ^ n * (v₂ p) ^ 2 := by ring
    have h2 : 3 * (n : ℤ) * ((n : ℤ) - 1) * (p : ℤ) ^ n * (v₂ p) ^ 2 ≤
        3 * (n : ℤ) ^ 2 * (p : ℤ) ^ n * (v₂ p) ^ 2 := by
      have : 0 ≤ 3 * (n : ℤ) * (p : ℤ) ^ n * (v₂ p) ^ 2 := by positivity
      nlinarith
    linarith
  -- Cauchy–Schwarz on `T`: `(∑_{α ∈ T} (S α)^2)^2 ≤ T.card * ∑_{α ∈ T} (S α)^4`.
  have hcs : (∑ α ∈ T, (S α) ^ 2) ^ 2 ≤ (T.card : ℤ) * ∑ α ∈ T, (S α) ^ 4 := by
    have h0 : 0 ≤ ∑ α ∈ T, ∑ β ∈ T, ((S α) ^ 2 - (S β) ^ 2) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ α ∈ T, ∑ β ∈ T, ((S α) ^ 2 - (S β) ^ 2) ^ 2 =
        2 * ((T.card : ℤ) * ∑ α ∈ T, (S α) ^ 4 - (∑ α ∈ T, (S α) ^ 2) ^ 2) := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← pow_mul]
      norm_num
      rw [← Finset.mul_sum]
      ring
    linarith
  have hT_lb : (p : ℤ) ^ n ≤ 16 * (T.card : ℤ) := by
    have hsq_lb : ((n : ℤ) * (p : ℤ) ^ n * v₂ p) ^ 2 ≤
        (2 * (p : ℤ) * ∑ α ∈ T, (S α) ^ 2) ^ 2 := by
      have hpos_l : 0 ≤ (n : ℤ) * (p : ℤ) ^ n * v₂ p := by positivity
      nlinarith
    have hchain : ((n : ℤ) * (p : ℤ) ^ n * v₂ p) ^ 2 ≤
        16 * (T.card : ℤ) * ((n : ℤ) ^ 2 * (p : ℤ) ^ n * (v₂ p) ^ 2) := by
      calc
        ((n : ℤ) * (p : ℤ) ^ n * v₂ p) ^ 2
            ≤ (2 * (p : ℤ) * ∑ α ∈ T, (S α) ^ 2) ^ 2 := hsq_lb
        _ = 4 * (p : ℤ) ^ 2 * (∑ α ∈ T, (S α) ^ 2) ^ 2 := by ring
        _ ≤ 4 * (p : ℤ) ^ 2 * ((T.card : ℤ) * ∑ α ∈ T, (S α) ^ 4) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = 4 * (T.card : ℤ) * ((p : ℤ) ^ 2 * ∑ α ∈ T, (S α) ^ 4) := by ring
        _ ≤ 4 * (T.card : ℤ) * (4 * (n : ℤ) ^ 2 * (p : ℤ) ^ n * (v₂ p) ^ 2) :=
              mul_le_mul_of_nonneg_left hfourT (by positivity)
        _ = 16 * (T.card : ℤ) * ((n : ℤ) ^ 2 * (p : ℤ) ^ n * (v₂ p) ^ 2) := by ring
    have hfac_pos : (0 : ℤ) < (n : ℤ) ^ 2 * (p : ℤ) ^ n * (v₂ p) ^ 2 := by
      have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
      positivity
    have hrew : ((n : ℤ) * (p : ℤ) ^ n * v₂ p) ^ 2 =
        (p : ℤ) ^ n * ((n : ℤ) ^ 2 * (p : ℤ) ^ n * (v₂ p) ^ 2) := by ring
    rw [hrew] at hchain
    exact le_of_mul_le_mul_right hchain hfac_pos
  -- `Tpos` is disjoint from `{α | deg α ≤ n * (p - 1) / 2 + Δ}`.
  let L := univ.filter fun α : U p n => deg α ≤ n * (p - 1) / 2 + Δ
  have hdisj : Disjoint L Tpos := by
    refine Finset.disjoint_left.mpr fun α hL hP => ?_
    simp only [L, Tpos, mem_filter, mem_univ, true_and] at hL hP
    have hS_eq : S α = 2 * (deg α : ℤ) - (n : ℤ) * ((p - 1 : ℕ) : ℤ) := by
      simp only [S, X, deg, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hp1 : 1 ≤ p := hp.out.pos
      have hcast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      rw [hcast]
      push_cast
      ring
    rw [hS_eq] at hP
    omega
  have hcard_sum : L.card + Tpos.card ≤ p ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    have hcardU : Fintype.card (U p n) = p ^ n := by
      simp [U, ZMod.card]
    simpa [hcardU] using (L ∪ Tpos).card_le_univ
  have hTpos_lb : p ^ n ≤ 32 * Tpos.card := by
    have hZ : (p : ℤ) ^ n ≤ 32 * (Tpos.card : ℤ) := by
      have : (T.card : ℤ) = 2 * (Tpos.card : ℤ) := by exact_mod_cast hT_split
      linarith
    exact_mod_cast hZ
  change 32 * L.card ≤ 31 * p ^ n
  omega

end PaleyZygmund

/-! ### Parameter choice and main theorem -/

private theorem exists_parameter (Q : Polynomial ℕ) : ∃ r > 0, Q.eval r < 2 ^ r := by
  have hP (P : Polynomial ℕ) :
      Filter.Tendsto (fun k : ℕ => ((P.eval k : ℕ) : ℝ) / 2 ^ k)
        Filter.atTop (nhds 0) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simpa [add_div] using hp.add hq
    | monomial e a =>
      have h1 : (1 : ℝ) < 2 := by norm_num
      simpa [Polynomial.eval_monomial, Nat.cast_mul, Nat.cast_pow, mul_div_assoc] using
        (tendsto_pow_const_div_const_pow_of_one_lt e h1).const_mul (a : ℝ)
  obtain ⟨k, hk, hpos⟩ := ((hP Q).eventually_lt_const (by norm_num : (0 : ℝ) < 1)
    |>.and (Filter.eventually_gt_atTop 0)).exists
  refine ⟨k, hpos, ?_⟩
  have hh := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ k)).mp hk
  exact_mod_cast (show ((Q.eval k : ℕ) : ℝ) < 2 ^ k by simpa using hh)

end SmolenskyGeneral

/-- **Razborov–Smolensky: $\mathrm{MOD}_p$ is not in $\mathsf{ACC}^0(q)$, as a statement to
prove.** For distinct primes
$p$ and $q$, the decision problem $\mathrm{MOD}_p$, which accepts a bitstring exactly when the
number of its true entries is not divisible by $p$, is not in
$\mathsf{ACC}^0(q) = \mathsf{AC}^0[q]$. That is, there are no depth bound $d$, polynomial $P$
with natural-number coefficients and family $(C_n)$ of well-formed flat Boolean
circuits, $C_n$ on $n$ inputs, built from input, constant and NOT gates, unbounded fan-in AND and
OR gates and mod gates of modulus $q$, such that for every $n$, $C_n$ has at most $P(n)$ gates and
depth at most $d$, and for every bitstring $x$ of length $n$, $\mathrm{MOD}_p(x)$ is true if and
only if $C_n$ has a last gate and its value on $x$ is true. The family need not be uniform. A mod
gate of modulus $q$ is true exactly when the number of its true inputs, counted with multiplicity,
is divisible by $q$.

Its case $p = 2$, $q = 3$ says that the parity language is not in $\mathsf{AC}^0[3]$, as
$\mathrm{MOD}_2$ is the parity language.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
2007-01-08, Section 13.2: Theorem 13.5 and its proof for parity versus $\mathsf{ACC}^0(3)$
(Steps 1 and 2). -/
public theorem modDec_notMem_ac0Mod {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : modDec p ∉ AC0Mod q := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp1 : p - 1 ≠ 0 := by have := hp.one_lt; omega
  let K := GaloisField q (p - 1)
  have : Fintype K := Fintype.ofFinite K
  have : CharP K q := charP_of_injective_algebraMap (algebraMap (ZMod q) K).injective q
  have hcardK : Fintype.card K = q ^ (p - 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card q (p - 1) hp1
  have hdvd : p ∣ Fintype.card Kˣ := by
    rw [Fintype.card_units, hcardK]
    have hcop : q.Coprime p := hq.coprime_iff_not_dvd.mpr fun h =>
      hpq ((hp.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one).symm
    have hmod := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
    exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
  obtain ⟨ωu, hωu⟩ := exists_prime_orderOf_dvd_card p hdvd
  let ω : K := ωu.val
  have hωp : ω ^ p = 1 := by
    have h := pow_orderOf_eq_one ωu
    rw [hωu] at h
    exact congrArg Units.val h
  have hω1 : ω ≠ 1 := by
    intro h1
    have hu1 : ωu = 1 := Units.ext h1
    rw [hu1, orderOf_one] at hωu
    exact hp.ne_one hωu.symm
  rintro ⟨d, size, C, hC⟩
  let M : ℕ := Fintype.card K - 1
  have hMpos : 0 < M := Nat.sub_pos_of_lt Fintype.one_lt_card
  let v₄Nat : ℕ := (v₄ p).toNat
  let DPoly : Polynomial ℕ := Polynomial.C (p - 1) * (Polynomial.C M * Polynomial.X) ^ d
  let ΔPoly : Polynomial ℕ := Polynomial.C (p - 1) * DPoly
  let NPoly : Polynomial ℕ :=
    Polynomial.C (8 * p) * (Polynomial.C 2 * ΔPoly) ^ 2 +
      Polynomial.C (p * v₄Nat + 1)
  let InputPoly : Polynomial ℕ := Polynomial.C (p - 1) * NPoly
  obtain ⟨r, hr, hparam⟩ :=
    exists_parameter (Polynomial.C (64 * p) * size.comp InputPoly)
  let D : ℕ := (p - 1) * (M * r) ^ d
  let Δ : ℕ := (p - 1) * D
  let n : ℕ := 8 * p * (2 * Δ) ^ 2 + (p * v₄Nat + 1)
  have hparam' : 64 * p * size.eval ((p - 1) * n) < 2 ^ r := by
    simpa [InputPoly, NPoly, ΔPoly, DPoly, n, Δ, D, Polynomial.eval_comp] using hparam
  have hn_pos : 0 < n := by dsimp [n]; omega
  obtain ⟨_, hmod, hsize, hdepth, hdec⟩ := hC ((p - 1) * n)
  obtain ⟨w, hw, B, hB, hagree⟩ := approx_circuit hωp hω1 hpq r hr (C ((p - 1) * n)) hmod
  let j := (C ((p - 1) * n)).length - 1
  have hfj : w j ∈ low ω n D :=
    low_mono (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.mul_pos hMpos hr) ((gate_depth_le _ _).trans hdepth))) (hw j)
  have heq : ∀ y ∉ B, w j y = bit (K := K) (modDec p (List.ofFn (embed y))) := by
    intro y hy
    rw [hagree y hy j]
    congr 1
    apply Bool.eq_iff_iff.mpr
    have hc := hdec (List.ofFn (embed y)) List.length_ofFn
    have he : (fun i : Fin ((p - 1) * n) => (List.ofFn (embed y)).getD i.val false) = embed y := by
      funext i
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rw [he, List.getLast?_eq_getElem?, length_circuitEval] at hc
    rw [List.getD_eq_getElem?_getD]
    change ((circuitEval (C ((p - 1) * n)) (embed y))[j]?.getD false = true) ↔ _
    rw [hc]
    cases (circuitEval (C ((p - 1) * n)) (embed y))[j]? with
    | none => simp
    | some b => cases b <;> simp
  obtain ⟨B', hB'_card, hgood_le⟩ :=
    card_good_le_low_card (q := q) hωp hω1 hpq hn_pos hfj B heq
  have hv2_ge : 1 ≤ v₂ p := by have := v₂_pos (p := p); omega
  have hΔ_cond : 2 * (p : ℤ) * (2 * (Δ : ℤ)) ^ 2 ≤ (n : ℤ) * v₂ p := by
    have h1 : 2 * (p : ℤ) * (2 * (Δ : ℤ)) ^ 2 ≤ (n : ℤ) := by
      have : 2 * p * (2 * Δ) ^ 2 ≤ n := by dsimp [n]; nlinarith
      exact_mod_cast this
    have h2 : (n : ℤ) ≤ (n : ℤ) * v₂ p := by nlinarith
    exact h1.trans h2
  have hv4_cond : (p : ℤ) * v₄ p ≤ (n : ℤ) * (v₂ p) ^ 2 := by
    have hv4_eq : (v₄Nat : ℤ) = v₄ p := Int.toNat_of_nonneg (v₄_nonneg (p := p))
    have h1 : (p : ℤ) * v₄ p ≤ (n : ℤ) := by
      rw [← hv4_eq]
      have : p * v₄Nat ≤ n := by dsimp [n]; omega
      exact_mod_cast this
    have hv2_sq : 1 ≤ (v₂ p) ^ 2 := by nlinarith
    have h2 : (n : ℤ) ≤ (n : ℤ) * (v₂ p) ^ 2 := by nlinarith
    exact h1.trans h2
  have hlow_ub := card_deg_le_bound (p := p) hΔ_cond hv4_cond hn_pos
  have hgood_ub : 32 * (B'ᶜ).card ≤ 31 * p ^ n :=
    (Nat.mul_le_mul_left 32 hgood_le).trans hlow_ub
  have hB'_ub : 2 ^ r * B'.card ≤ p * size.eval ((p - 1) * n) * p ^ n := by
    calc
      2 ^ r * B'.card ≤ 2 ^ r * (p * B.card) := Nat.mul_le_mul_left _ hB'_card
      _ = p * (2 ^ r * B.card) := by ring
      _ ≤ p * ((C ((p - 1) * n)).length * p ^ n) := Nat.mul_le_mul_left _ hB
      _ ≤ p * (size.eval ((p - 1) * n) * p ^ n) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsize)
      _ = p * size.eval ((p - 1) * n) * p ^ n := by ring
  have hB'_small : 64 * B'.card < p ^ n := by
    have hpow_pos : 0 < p ^ n := pow_pos hp.pos n
    have h1 : 2 ^ r * (64 * B'.card) < 2 ^ r * p ^ n := by
      calc
        2 ^ r * (64 * B'.card) = 64 * (2 ^ r * B'.card) := by ring
        _ ≤ 64 * (p * size.eval ((p - 1) * n) * p ^ n) := Nat.mul_le_mul_left 64 hB'_ub
        _ = (64 * p * size.eval ((p - 1) * n)) * p ^ n := by ring
        _ < 2 ^ r * p ^ n := Nat.mul_lt_mul_of_pos_right hparam' hpow_pos
    exact Nat.lt_of_mul_lt_mul_left h1
  have hsum : B'.card + (B'ᶜ).card = p ^ n := by
    have hcardU : Fintype.card (U p n) = p ^ n := by
      simp [U, ZMod.card]
    simp [hcardU]
  omega

end Cslib.Complexity.Classes
