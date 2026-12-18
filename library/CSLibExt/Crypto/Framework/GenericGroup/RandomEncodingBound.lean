/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.GenericGroup.RandomEncoding
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.PrimeFin

import Mathlib.Tactic.Ring

/-!
# Shoup's generic group bound with random identifiers

Proves `winProb_lt_sq_div_twice_largestPrime` (Sutherland 18.783, Lecture 11, Theorem 11.1):
for a cyclic group of order `N ≥ 2` with largest prime divisor `p`, any generic-group strategy
with query budget `q` satisfying `q + 4 * ⌈log₂ N⌉ ≤ m` succeeds with probability strictly
less than `m² / (2p)`.
-/

@[expose] public section

namespace Cslib.Crypto.Framework.GenericGroup.RandomEncoding

open Cslib.Probability.PMF (uniformOfFintype)
open scoped ENNReal

private def extCount (N n c : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (N - c), (2 ^ n - (c + i))

private lemma extCount_succ {N n c : ℕ} (hc : c < N) :
    extCount N n c = (2 ^ n - c) * extCount N n (c + 1) := by
  unfold extCount
  have hsub : N - c = (N - (c + 1)) + 1 := by omega
  rw [hsub, Finset.prod_range_succ']
  simp only [Nat.add_zero, mul_comm (2 ^ n - c)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  ring_nf

private lemma card_extensions {N n : ℕ} [NeZero N] (_hcap : N ≤ 2 ^ n) :
    ∀ (k : ℕ) (S : Finset (ZMod N)) (g : ZMod N → (Fin n → Bool)),
      N - S.card = k → Set.InjOn g S →
      (Finset.univ.filter fun enc : Encoding N n => ∀ z ∈ S, enc z = g z).card =
        extCount N n S.card := by
  intro k
  induction k with
  | zero =>
    intro S g hk hinj
    have hcard : S.card = N := by
      have : S.card ≤ N := (Finset.card_le_univ S).trans (by simp [ZMod.card])
      omega
    have huniv : S = Finset.univ := Finset.eq_univ_of_card S (by simp [ZMod.card, hcard])
    subst huniv
    have hinj' : Function.Injective g := fun a b hab => hinj (by simp) (by simp) hab
    let enc₀ : Encoding N n := ⟨g, hinj'⟩
    have hfilt : (Finset.univ.filter fun enc : Encoding N n =>
        ∀ z ∈ (Finset.univ : Finset (ZMod N)), enc z = g z) = {enc₀} := by
      ext enc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; exact DFunLike.ext enc enc₀ fun z => h z trivial
      · rintro rfl z _; rfl
    rw [hfilt, Finset.card_singleton, hcard]
    simp [extCount]
  | succ k ih =>
    intro S g hk hinj
    have hlt : S.card < N := by omega
    have hne : S ≠ Finset.univ := by
      intro h; rw [h, Finset.card_univ, ZMod.card] at hlt; omega
    have hdiff_ne : (Finset.univ \ S : Finset (ZMod N)) ≠ ∅ := by
      intro h
      apply hne
      ext x
      have hx := Finset.eq_empty_iff_forall_notMem.mp h x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hx
      simp [hx]
    obtain ⟨z, hz⟩ := Finset.nonempty_of_ne_empty hdiff_ne
    have hzS : z ∉ S := (Finset.mem_sdiff.mp hz).2
    let F := Finset.univ.filter fun enc : Encoding N n => ∀ x ∈ S, enc x = g x
    let T : Finset (Fin n → Bool) := Finset.univ \ S.image g
    have hmaps : ∀ enc ∈ F, enc z ∈ T := by
      intro enc henc
      simp only [T, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists,
        not_and]
      intro x hx heq
      have hagree := (Finset.mem_filter.mp henc).2 x hx
      rw [← hagree] at heq
      exact hzS (enc.injective heq ▸ hx)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfiber : ∀ w ∈ T, (F.filter fun enc => enc z = w).card = extCount N n (S.card + 1) := by
      intro w hw
      have hw_not : ∀ x ∈ S, g x ≠ w := by
        intro x hx heq
        simp only [T, Finset.mem_sdiff, Finset.mem_image] at hw
        exact hw.2 ⟨x, hx, heq⟩
      let g' := Function.update g z w
      have hinj' : Set.InjOn g' (insert z S : Finset (ZMod N)) := by
        intro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | haS <;> rcases hb with rfl | hbS
        · rfl
        · exfalso
          simp only [g', Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hbS hzS)]
            at hab
          exact hw_not b hbS hab.symm
        · exfalso
          simp only [g', Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem haS hzS)]
            at hab
          exact hw_not a haS hab
        · simp only [g', Function.update_of_ne (ne_of_mem_of_not_mem haS hzS),
            Function.update_of_ne (ne_of_mem_of_not_mem hbS hzS)] at hab
          exact hinj haS hbS hab
      have hcard' : (insert z S).card = S.card + 1 := Finset.card_insert_of_notMem hzS
      have hsub : N - (insert z S).card = k := by omega
      have hfilt_eq : F.filter (fun enc => enc z = w) =
          Finset.univ.filter (fun enc : Encoding N n => ∀ x ∈ insert z S, enc x = g' x) := by
        ext enc
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩ x (rfl | hx)
          · simpa [g'] using h2
          · simp [g', Function.update_of_ne (ne_of_mem_of_not_mem hx hzS), h1 x hx]
        · intro h
          refine ⟨fun x hx => ?_, ?_⟩
          · simpa [g', Function.update_of_ne (ne_of_mem_of_not_mem hx hzS)] using h x (Or.inr hx)
          · simpa [g'] using h z (Or.inl rfl)
      rw [hfilt_eq, ih (insert z S) g' hsub hinj', hcard']
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
    have hT_card : T.card = 2 ^ n - S.card := by
      have himg_sub : S.image g ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr himg_sub, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Finset.card_image_of_injOn hinj]
    rw [hT_card, extCount_succ hlt]

private lemma card_encoding_eq_extCount_zero {N n : ℕ} [NeZero N] (hcap : N ≤ 2 ^ n) :
    Fintype.card (Encoding N n) = extCount N n 0 := by
  have h := card_extensions hcap N ∅ (fun _ => fun _ => false) (by simp) (by simp)
  simpa using h

private def evalSym {N p M : ℕ} (L : ZMod N × ZMod N) (x₀ : Fin M) (y : Fin p) : ZMod N :=
  L.1 + L.2 * ((x₀.val : ZMod N) + (M : ZMod N) * (y.val : ZMod N))

private def callSym {N k : ℕ} (env : Fin k → ZMod N × ZMod N) : Call k → ZMod N × ZMod N
  | .identity => (0, 0)
  | .inverse i => (-(env i).1, -(env i).2)
  | .compose i j => ((env i).1 + (env j).1, (env i).2 + (env j).2)

private lemma callSym_eval {N p M k : ℕ} (env : Fin k → ZMod N × ZMod N) (c : Call k)
    (x₀ : Fin M) (y : Fin p) :
    c.value (fun i => evalSym (env i) x₀ y) = evalSym (callSym env c) x₀ y := by
  cases c with
  | identity => simp [Call.value, callSym, evalSym]
  | inverse i => simp [Call.value, callSym, evalSym]; ring
  | compose i j => simp [Call.value, callSym, evalSym]; ring

private lemma eq_of_two_evalSym_eq {N p M : ℕ} (hp : Nat.Prime p) (hM : 0 < M)
    (hN : N = p * M) (L₁ L₂ : ZMod N × ZMod N) (x₀ : Fin M) {y₁ y₂ : Fin p}
    (hne : y₁ ≠ y₂)
    (h1 : evalSym L₁ x₀ y₁ = evalSym L₂ x₀ y₁)
    (h2 : evalSym L₁ x₀ y₂ = evalSym L₂ x₀ y₂) :
    ∀ y : Fin p, evalSym L₁ x₀ y = evalSym L₂ x₀ y := by
  have : NeZero N := ⟨hN ▸ Nat.ne_of_gt (Nat.mul_pos hp.pos hM)⟩
  simp only [evalSym] at h1 h2
  have hdiff : (L₁.2 - L₂.2) * (M : ZMod N) * ((y₁.val : ZMod N) - (y₂.val : ZMod N)) = 0 := by
    have h1' : (L₁.1 - L₂.1) + (L₁.2 - L₂.2) * ((x₀.val : ZMod N) +
        (M : ZMod N) * (y₁.val : ZMod N)) = 0 := by
      linear_combination h1
    have h2' : (L₁.1 - L₂.1) + (L₁.2 - L₂.2) * ((x₀.val : ZMod N) +
        (M : ZMod N) * (y₂.val : ZMod N)) = 0 := by
      linear_combination h2
    linear_combination h1' - h2'
  have hz : (((L₁.2.val : ℤ) - (L₂.2.val : ℤ)) * (M : ℤ) * ((y₁.val : ℤ) - (y₂.val : ℤ)) :
      ZMod N) = 0 := by
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    exact hdiff
  have hz1 : (N : ℤ) ∣
      ((L₁.2.val : ℤ) - (L₂.2.val : ℤ)) * (M : ℤ) * ((y₁.val : ℤ) - (y₂.val : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (by simpa using hz)
  have hdvd : (p : ℤ) ∣ ((L₁.2.val : ℤ) - (L₂.2.val : ℤ)) * ((y₁.val : ℤ) - (y₂.val : ℤ)) := by
    have hN' : (N : ℤ) = (p : ℤ) * (M : ℤ) := by rw [hN, Nat.cast_mul]
    rw [hN'] at hz1
    have hz' : ((p : ℤ) * (M : ℤ)) ∣
        (((L₁.2.val : ℤ) - (L₂.2.val : ℤ)) * ((y₁.val : ℤ) - (y₂.val : ℤ))) * (M : ℤ) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hz1
    exact Int.dvd_of_mul_dvd_mul_right (by omega) hz'
  have hdvd_b : (p : ℤ) ∣ ((L₁.2.val : ℤ) - (L₂.2.val : ℤ)) := by
    have hdvd_abs : p ∣ Int.natAbs ((L₁.2.val : ℤ) - (L₂.2.val : ℤ)) *
        Int.natAbs ((y₁.val : ℤ) - (y₂.val : ℤ)) := by
      rw [← Int.natAbs_mul]
      exact Int.ofNat_dvd_left.mp hdvd
    rcases hp.dvd_mul.mp hdvd_abs with h | h
    · exact Int.ofNat_dvd_left.mpr h
    · exfalso
      have hy_lt1 : y₁.val < p := y₁.isLt
      have hy_lt2 : y₂.val < p := y₂.isLt
      have hne_val : (y₁.val : ℤ) - (y₂.val : ℤ) ≠ 0 := by
        intro h0; apply hne; ext; omega
      have habs : Int.natAbs ((y₁.val : ℤ) - (y₂.val : ℤ)) < p := by omega
      have hpos : 0 < Int.natAbs ((y₁.val : ℤ) - (y₂.val : ℤ)) := Int.natAbs_pos.mpr hne_val
      exact absurd (Nat.le_of_dvd hpos h) (not_le_of_gt habs)
  have hM_zero : (L₁.2 - L₂.2) * (M : ZMod N) = 0 := by
    have hdiv : ((((L₁.2.val : ℤ) - (L₂.2.val : ℤ)) * (M : ℤ) : ℤ) : ZMod N) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr (by
        have hN' : (N : ℤ) = (p : ℤ) * (M : ℤ) := by rw [hN, Nat.cast_mul]
        rw [hN']
        exact mul_dvd_mul_right hdvd_b (M : ℤ))
    simpa [ZMod.natCast_zmod_val] using hdiv
  intro y
  have h0 (y' : Fin p) : evalSym L₁ x₀ y' - evalSym L₂ x₀ y' =
      (L₁.1 - L₂.1) + (L₁.2 - L₂.2) * (x₀.val : ZMod N) := by
    simp only [evalSym]
    calc (L₁.1 + L₁.2 * ((x₀.val : ZMod N) + (M : ZMod N) * (y'.val : ZMod N))) -
        (L₂.1 + L₂.2 * ((x₀.val : ZMod N) + (M : ZMod N) * (y'.val : ZMod N)))
        = (L₁.1 - L₂.1) + (L₁.2 - L₂.2) * (x₀.val : ZMod N) +
          (L₁.2 - L₂.2) * (M : ZMod N) * (y'.val : ZMod N) := by ring
      _ = (L₁.1 - L₂.1) + (L₁.2 - L₂.2) * (x₀.val : ZMod N) +
          0 * (y'.val : ZMod N) := by rw [hM_zero]
      _ = (L₁.1 - L₂.1) + (L₁.2 - L₂.2) * (x₀.val : ZMod N) := by ring
  have hy1 := h0 y₁
  have hy2 := h0 y
  simp only [evalSym] at hy1
  rw [h1, sub_self] at hy1
  rw [← hy1] at hy2
  exact sub_eq_zero.mp hy2

private def GoodState {N p M k : ℕ} (env : Fin k → ZMod N × ZMod N) (x₀ : Fin M) (y : Fin p) :
    Prop :=
  ∀ i j : Fin k, (¬ ∀ y' : Fin p, evalSym (env i) x₀ y' = evalSym (env j) x₀ y') →
    evalSym (env i) x₀ y ≠ evalSym (env j) x₀ y

private lemma snocSym_eq_snocEnv {L : Type} {k : ℕ} (env : Fin k → L) (x : L) :
    snocEnv env x = Fin.snoc env x := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [snocEnv]
  · intro j
    simp [snocEnv]

private def boundF (k q : ℕ) : ℕ :=
  q * k + q * (q - 1) / 2 + 1

private lemma boundF_step_same (k q : ℕ) : boundF (k + 1) q ≤ boundF k (q + 1) := by
  simp only [boundF]
  cases q with
  | zero => simp
  | succ q' =>
    have h : (q' + 1) * q' / 2 + (q' + 1) = (q' + 2) * (q' + 1) / 2 := by
      rw [← Nat.add_mul_div_left _ _ (by decide),
        show (q' + 1) * q' + 2 * (q' + 1) = (q' + 2) * (q' + 1) by ring]
    simp only [Nat.add_sub_cancel]
    have hmul : (q' + 1) * (k + 1) + (q' + 1) * q' / 2 + 1 =
        (q' + 1) * k + ((q' + 1) * q' / 2 + (q' + 1)) + 1 := by ring
    rw [hmul, h]
    have hle : (q' + 1) * k ≤ (q' + 2) * k := Nat.mul_le_mul_right k (by omega)
    have hle2 : (q' + 1) * k + (q' + 2) * (q' + 1) / 2 + 1 ≤
        (q' + 2) * k + (q' + 2) * (q' + 1) / 2 + 1 := by omega
    simpa [Nat.add_sub_cancel] using hle2

private lemma boundF_step_new (k q : ℕ) : k + boundF (k + 1) q = boundF k (q + 1) := by
  simp only [boundF]
  cases q with
  | zero => simp
  | succ q' =>
    have h : (q' + 1) * q' / 2 + (q' + 1) = (q' + 2) * (q' + 1) / 2 := by
      rw [← Nat.add_mul_div_left _ _ (by decide),
        show (q' + 1) * q' + 2 * (q' + 1) = (q' + 2) * (q' + 1) by ring]
    simp only [Nat.add_sub_cancel]
    calc k + ((q' + 1) * (k + 1) + (q' + 1) * q' / 2 + 1)
        = (q' + 1) * k + k + ((q' + 1) * q' / 2 + (q' + 1)) + 1 := by ring
      _ = (q' + 2) * k + (q' + 2) * (q' + 1) / 2 + 1 := by rw [h]; ring

private lemma card_agree_of_good {N n p M k : ℕ} [NeZero N] (hcap : N ≤ 2 ^ n)
    (env : Fin k → ZMod N × ZMod N) (vals : Fin k → (Fin n → Bool)) (x₀ : Fin M) (y : Fin p)
    (hcompat : ∀ i j : Fin k,
      (∀ y' : Fin p, evalSym (env i) x₀ y' = evalSym (env j) x₀ y') ↔ vals i = vals j)
    (hgood : GoodState env x₀ y) :
    (Finset.univ.filter fun enc : Encoding N n =>
      ∀ i : Fin k, enc (evalSym (env i) x₀ y) = vals i).card =
      extCount N n (Finset.univ.image vals).card := by
  classical
  have hiff : ∀ i j : Fin k, evalSym (env i) x₀ y = evalSym (env j) x₀ y ↔ vals i = vals j := by
    intro i j
    constructor
    · intro heq
      by_contra hne
      have hnot : ¬ ∀ y' : Fin p, evalSym (env i) x₀ y' = evalSym (env j) x₀ y' :=
        fun h => hne ((hcompat i j).mp h)
      exact hgood i j hnot heq
    · intro hval
      exact (hcompat i j).mpr hval y
  let S := Finset.univ.image (fun i : Fin k => evalSym (env i) x₀ y)
  let g : ZMod N → (Fin n → Bool) := fun v =>
    if h : ∃ i : Fin k, evalSym (env i) x₀ y = v then vals h.choose else fun _ => false
  have hg_eval : ∀ i : Fin k, g (evalSym (env i) x₀ y) = vals i := by
    intro i
    have hex : ∃ j : Fin k, evalSym (env j) x₀ y = evalSym (env i) x₀ y := ⟨i, rfl⟩
    simp only [g]
    split_ifs
    exact (hiff hex.choose i).mp hex.choose_spec
  have hinj : Set.InjOn g S := by
    intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
    rw [hg_eval i, hg_eval j] at hab
    exact (hiff i j).mpr hab
  have hcard_S : S.card = (Finset.univ.image vals).card := by
    refine Finset.card_bij (fun v _ => g v) ?_ ?_ ?_
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      rw [hg_eval i]
      exact Finset.mem_image_of_mem vals (Finset.mem_univ i)
    · intro a ha b hb hab
      exact hinj ha hb hab
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      exact ⟨evalSym (env i) x₀ y, Finset.mem_image_of_mem _ (Finset.mem_univ i), hg_eval i⟩
  have hfilt_eq : (Finset.univ.filter fun enc : Encoding N n =>
      ∀ i : Fin k, enc (evalSym (env i) x₀ y) = vals i) =
      (Finset.univ.filter fun enc : Encoding N n => ∀ z ∈ S, enc z = g z) := by
    ext enc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_image]
    constructor
    · rintro h z ⟨i, _, rfl⟩
      rw [hg_eval i]
      exact h i
    · intro h i
      rw [← hg_eval i]
      exact h (evalSym (env i) x₀ y) ⟨i, rfl⟩
  rw [hfilt_eq, card_extensions hcap (N - S.card) S g rfl hinj, hcard_S]

open Classical in
private lemma card_win_output {N n p M k : ℕ} [NeZero N] (hp : Nat.Prime p) (hM : 0 < M)
    (hN : N = p * M) (hcap : N ≤ 2 ^ n) (x₀ : Fin M)
    (z : ZMod N) (env : Fin k → ZMod N × ZMod N) (vals : Fin k → (Fin n → Bool))
    (hcompat : ∀ i j : Fin k, (∀ y' : Fin p, evalSym (env i) x₀ y' = evalSym (env j) x₀ y') ↔
      vals i = vals j) :
    (Finset.univ.filter fun p_ey : Encoding N n × Fin p =>
      GoodState env x₀ p_ey.2 ∧
      (∀ i : Fin k, p_ey.1 (evalSym (env i) x₀ p_ey.2) = vals i) ∧
      z = (x₀.val : ZMod N) + (M : ZMod N) * (p_ey.2.val : ZMod N)).card ≤
      extCount N n (Finset.univ.image vals).card := by
  have hy_uniq : ∀ y₁ y₂ : Fin p,
      z = (x₀.val : ZMod N) + (M : ZMod N) * (y₁.val : ZMod N) →
      z = (x₀.val : ZMod N) + (M : ZMod N) * (y₂.val : ZMod N) → y₁ = y₂ := by
    intro y₁ y₂ h1 h2
    by_contra hne
    have h := eq_of_two_evalSym_eq hp hM hN (z, 0) (0, 1) x₀ hne
      (by simpa [evalSym] using h1) (by simpa [evalSym] using h2)
    have h0 := h ⟨0, hp.pos⟩
    have h1' := h ⟨1 % p, Nat.mod_lt 1 hp.pos⟩
    have hmod : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
    have hsub : (M : ZMod N) = 0 := by
      simp only [evalSym, hmod, Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one]
        at h0 h1'
      linear_combination h0 - h1'
    rw [ZMod.natCast_eq_zero_iff, hN] at hsub
    have : p * M ≤ M := Nat.le_of_dvd hM hsub
    have := hp.one_lt
    nlinarith
  by_cases hex : ∃ y : Fin p, GoodState env x₀ y ∧
      z = (x₀.val : ZMod N) + (M : ZMod N) * (y.val : ZMod N)
  · obtain ⟨y₀, hgood₀, hz₀⟩ := hex
    have hcard_enc := card_agree_of_good hcap env vals x₀ y₀ hcompat hgood₀
    rw [← hcard_enc]
    refine Finset.card_le_card_of_injOn (fun p_ey => p_ey.1) ?_ ?_
    · intro p_ey hp_ey
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp_ey ⊢
      have hy_eq : p_ey.2 = y₀ := hy_uniq p_ey.2 y₀ hp_ey.2.2 hz₀
      rw [hy_eq] at hp_ey
      exact hp_ey.2.1
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1 : p₁.2 = y₀ := hy_uniq p₁.2 y₀ hp₁.2.2 hz₀
      have h2 : p₂.2 = y₀ := hy_uniq p₂.2 y₀ hp₂.2.2 hz₀
      exact Prod.ext heq (h1.trans h2.symm)
  · have hempty : (Finset.univ.filter fun p_ey : Encoding N n × Fin p =>
        GoodState env x₀ p_ey.2 ∧
        (∀ i : Fin k, p_ey.1 (evalSym (env i) x₀ p_ey.2) = vals i) ∧
        z = (x₀.val : ZMod N) + (M : ZMod N) * (p_ey.2.val : ZMod N)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p_ey _ ⟨h1, _, h3⟩
      exact hex ⟨p_ey.2, h1, h3⟩
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

open Classical in
private lemma card_win_bad_branch {N n p M k : ℕ} [NeZero N] (hp : Nat.Prime p) (hM : 0 < M)
    (hN : N = p * M) (hcap : N ≤ 2 ^ n) (x₀ : Fin M)
    (env : Fin k → ZMod N × ZMod N) (vals : Fin k → (Fin n → Bool))
    (L_k : ZMod N × ZMod N)
    (hcompat : ∀ i j : Fin k, (∀ y' : Fin p, evalSym (env i) x₀ y' = evalSym (env j) x₀ y') ↔
      vals i = vals j)
    (hex_i : ∀ i : Fin k, ¬ ∀ y' : Fin p, evalSym L_k x₀ y' = evalSym (env i) x₀ y') :
    (Finset.univ.filter fun p_ey : Encoding N n × Fin p =>
      GoodState env x₀ p_ey.2 ∧
      (∀ i : Fin k, p_ey.1 (evalSym (env i) x₀ p_ey.2) = vals i) ∧
      ¬ GoodState (Fin.snoc env L_k) x₀ p_ey.2).card ≤
      k * extCount N n (Finset.univ.image vals).card := by
  let env' : Fin (k + 1) → ZMod N × ZMod N := Fin.snoc env L_k
  have hbad_sub : (Finset.univ.filter fun p_ey : Encoding N n × Fin p =>
      GoodState env x₀ p_ey.2 ∧
      (∀ i : Fin k, p_ey.1 (evalSym (env i) x₀ p_ey.2) = vals i) ∧
      ¬ GoodState env' x₀ p_ey.2) ⊆
      Finset.biUnion (Finset.univ : Finset (Fin k)) fun i =>
        Finset.univ.filter fun p_ey : Encoding N n × Fin p =>
          GoodState env x₀ p_ey.2 ∧
          (∀ j : Fin k, p_ey.1 (evalSym (env j) x₀ p_ey.2) = vals j) ∧
          evalSym L_k x₀ p_ey.2 = evalSym (env i) x₀ p_ey.2 := by
    intro p_ey hp_ey
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hp_ey ⊢
    rcases hp_ey with ⟨hgood, hagree, hnot_good⟩
    have hex_bad : ∃ i : Fin k, evalSym L_k x₀ p_ey.2 = evalSym (env i) x₀ p_ey.2 := by
      by_contra hnone
      push Not at hnone
      apply hnot_good
      intro i j hnot
      revert hnot
      refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
      · intro hnot'; exact absurd (fun _ => rfl) hnot'
      · intro j' _; simpa [env'] using hnone j'
      · intro i' _; simpa [env'] using (hnone i').symm
      · intro i' j' hnot'
        simp only [env', Fin.snoc_castSucc] at hnot' ⊢
        exact hgood j' i' hnot'
    obtain ⟨i, hi⟩ := hex_bad
    exact ⟨i, hgood, hagree, hi⟩
  refine (Finset.card_le_card hbad_sub).trans ((Finset.card_biUnion_le).trans ?_)
  calc ∑ i : Fin k, (Finset.univ.filter fun p_ey : Encoding N n × Fin p =>
          GoodState env x₀ p_ey.2 ∧
          (∀ j : Fin k, p_ey.1 (evalSym (env j) x₀ p_ey.2) = vals j) ∧
          evalSym L_k x₀ p_ey.2 = evalSym (env i) x₀ p_ey.2).card
      ≤ ∑ _i : Fin k, extCount N n (Finset.univ.image vals).card := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hex_y : ∃ y : Fin p, GoodState env x₀ y ∧
            evalSym L_k x₀ y = evalSym (env i) x₀ y
        · obtain ⟨y₀, hgood₀, heq₀⟩ := hex_y
          have hcard_enc := card_agree_of_good hcap env vals x₀ y₀ hcompat hgood₀
          rw [← hcard_enc]
          refine Finset.card_le_card_of_injOn (fun p_ey => p_ey.1) ?_ ?_
          · intro p_ey hp_ey
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp_ey ⊢
            have hy_eq : p_ey.2 = y₀ := by
              by_contra hne
              exact hex_i i (eq_of_two_evalSym_eq hp hM hN L_k (env i) x₀ hne hp_ey.2.2 heq₀)
            rw [hy_eq] at hp_ey
            exact hp_ey.2.1
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            have h1 : p₁.2 = y₀ := by
              by_contra hne
              exact hex_i i (eq_of_two_evalSym_eq hp hM hN L_k (env i) x₀ hne hp₁.2.2 heq₀)
            have h2 : p₂.2 = y₀ := by
              by_contra hne
              exact hex_i i (eq_of_two_evalSym_eq hp hM hN L_k (env i) x₀ hne hp₂.2.2 heq₀)
            exact Prod.ext heq (h1.trans h2.symm)
        · have hempty : (Finset.univ.filter fun p_ey : Encoding N n × Fin p =>
              GoodState env x₀ p_ey.2 ∧
              (∀ j : Fin k, p_ey.1 (evalSym (env j) x₀ p_ey.2) = vals j) ∧
              evalSym L_k x₀ p_ey.2 = evalSym (env i) x₀ p_ey.2) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro p_ey _ ⟨h1, _, h3⟩
            exact hex_y ⟨p_ey.2, h1, h3⟩
          rw [hempty, Finset.card_empty]
          exact Nat.zero_le _
    _ = k * extCount N n (Finset.univ.image vals).card := by
        simp [Finset.sum_const, smul_eq_mul]

open Classical in
private lemma card_win_bound_aux {N n p M : ℕ} [NeZero N] (hp : Nat.Prime p) (hM : 0 < M)
    (hN : N = p * M) (hcap : N ≤ 2 ^ n) (x₀ : Fin M) :
    ∀ (q k : ℕ) (t : Interaction N n k q) (env : Fin k → ZMod N × ZMod N)
      (vals : Fin k → (Fin n → Bool)),
      k + q < N →
      (∀ i j : Fin k, (∀ y' : Fin p, evalSym (env i) x₀ y' = evalSym (env j) x₀ y') ↔
        vals i = vals j) →
      (Finset.univ.filter fun p_ey : Encoding N n × Fin p =>
        GoodState env x₀ p_ey.2 ∧
        (∀ i : Fin k, p_ey.1 (evalSym (env i) x₀ p_ey.2) = vals i) ∧
        (t.run p_ey.1 (fun i => evalSym (env i) x₀ p_ey.2)).1 =
          (x₀.val : ZMod N) + (M : ZMod N) * (p_ey.2.val : ZMod N)).card ≤
        boundF k q * extCount N n (Finset.univ.image vals).card := by
  intro q
  induction q with
  | zero =>
    intro k t env vals _ hcompat
    cases t with
    | output z =>
      have h1 := card_win_output hp hM hN hcap x₀ z env vals hcompat
      simp only [boundF, zero_mul, Nat.zero_div, zero_add, one_mul, Interaction.run]
      exact (Finset.card_le_card fun _ hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩).trans h1
  | succ q ih =>
    intro k t env vals hkq hcompat
    cases t with
    | output z =>
      have h1 := card_win_output hp hM hN hcap x₀ z env vals hcompat
      have h2 : 1 ≤ boundF k (q + 1) := by simp [boundF]
      exact h1.trans (Nat.le_mul_of_pos_left _ h2)
    | query op next =>
      let L_k := callSym env op
      let env' : Fin (k + 1) → ZMod N × ZMod N := Fin.snoc env L_k
      have heval_k : ∀ y : Fin p,
          op.value (fun i => evalSym (env i) x₀ y) = evalSym L_k x₀ y :=
        fun y => callSym_eval env op x₀ y
      have hsnoc_env : ∀ y : Fin p,
          snocEnv (fun i => evalSym (env i) x₀ y) (op.value (fun i => evalSym (env i) x₀ y)) =
            fun i => evalSym (env' i) x₀ y := by
        intro y
        rw [snocSym_eq_snocEnv, heval_k y]
        ext i
        refine Fin.lastCases ?_ ?_ i <;> simp [env']
      by_cases hex_i : ∃ i₀ : Fin k, ∀ y' : Fin p, evalSym L_k x₀ y' = evalSym (env i₀) x₀ y'
      · obtain ⟨i₀, hi₀⟩ := hex_i
        let vals' : Fin (k + 1) → Fin n → Bool := Fin.snoc vals (vals i₀)
        have hcompat' : ∀ i j : Fin (k + 1),
            (∀ y' : Fin p, evalSym (env' i) x₀ y' = evalSym (env' j) x₀ y') ↔
              vals' i = vals' j := by
          intro i j
          refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
          · simp [env', vals']
          · intro j'
            simp only [env', vals', Fin.snoc_last, Fin.snoc_castSucc]
            constructor
            · intro h
              exact (hcompat i₀ j').mp (fun y' => (hi₀ y').symm.trans (h y'))
            · intro h y'
              exact (hi₀ y').trans ((hcompat i₀ j').mpr h y')
          · intro i'
            simp only [env', vals', Fin.snoc_last, Fin.snoc_castSucc]
            constructor
            · intro h
              exact (hcompat i' i₀).mp (fun y' => (h y').trans (hi₀ y'))
            · intro h y'
              exact ((hcompat i' i₀).mpr h y').trans (hi₀ y').symm
          · intro i' j'
            simpa [env', vals'] using hcompat j' i'
        have hcard_img : (Finset.univ.image vals').card = (Finset.univ.image vals).card := by
          congr 1
          ext w
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩
            refine Fin.lastCases ?_ ?_ i
            · exact ⟨i₀, by simp [vals']⟩
            · intro j; exact ⟨j, by simp [vals']⟩
          · rintro ⟨j, rfl⟩
            exact ⟨j.castSucc, by simp [vals']⟩
        have hsub : (Finset.univ.filter fun p_ey : Encoding N n × Fin p =>
            GoodState env x₀ p_ey.2 ∧
            (∀ i : Fin k, p_ey.1 (evalSym (env i) x₀ p_ey.2) = vals i) ∧
            ((Interaction.query op next).run p_ey.1 (fun i => evalSym (env i) x₀ p_ey.2)).1 =
              (x₀.val : ZMod N) + (M : ZMod N) * (p_ey.2.val : ZMod N)) ⊆
            (Finset.univ.filter fun p_ey : Encoding N n × Fin p =>
            GoodState env' x₀ p_ey.2 ∧
            (∀ i : Fin (k + 1), p_ey.1 (evalSym (env' i) x₀ p_ey.2) = vals' i) ∧
            ((next (vals i₀)).run p_ey.1 (fun i => evalSym (env' i) x₀ p_ey.2)).1 =
              (x₀.val : ZMod N) + (M : ZMod N) * (p_ey.2.val : ZMod N)) := by
          intro p_ey hp_ey
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp_ey ⊢
          rcases hp_ey with ⟨hgood, hagree, hrun⟩
          have hgood' : GoodState env' x₀ p_ey.2 := by
            intro i j hnot
            revert hnot
            refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
            · intro hnot'; exact absurd (fun _ => rfl) hnot'
            · intro j' hnot'
              have hnot'' : ¬ ∀ (y' : Fin p), evalSym (env i₀) x₀ y' = evalSym (env j') x₀ y' := by
                simp only [env', Fin.snoc_last, Fin.snoc_castSucc] at hnot'
                exact fun h => hnot' (fun y' => (hi₀ y').trans (h y'))
              simpa [env', hi₀ p_ey.2] using hgood i₀ j' hnot''
            · intro i' hnot'
              have hnot'' : ¬ ∀ (y' : Fin p), evalSym (env i') x₀ y' = evalSym (env i₀) x₀ y' := by
                simp only [env', Fin.snoc_last, Fin.snoc_castSucc] at hnot'
                exact fun h => hnot' (fun y' => (h y').trans (hi₀ y').symm)
              simpa [env', hi₀ p_ey.2] using hgood i' i₀ hnot''
            · intro i' j' hnot'
              simp only [env', Fin.snoc_castSucc] at hnot' ⊢
              exact hgood j' i' hnot'
          have hagree' : ∀ i : Fin (k + 1), p_ey.1 (evalSym (env' i) x₀ p_ey.2) = vals' i := by
            intro i
            refine Fin.lastCases ?_ ?_ i
            · simp [env', vals', hi₀ p_ey.2, hagree i₀]
            · intro j; simpa [env', vals'] using hagree j
          have hrun' : ((next (vals i₀)).run p_ey.1 (fun i => evalSym (env' i) x₀ p_ey.2)).1 =
              (x₀.val : ZMod N) + (M : ZMod N) * (p_ey.2.val : ZMod N) := by
            simp only [Interaction.run] at hrun
            have hsn := hsnoc_env p_ey.2
            rw [heval_k p_ey.2, hi₀ p_ey.2] at hsn
            rw [heval_k p_ey.2, hi₀ p_ey.2, hagree i₀, hsn] at hrun
            exact hrun
          exact ⟨hgood', hagree', hrun'⟩
        have hih := ih (k + 1) (next (vals i₀)) env' vals' (by omega) hcompat'
        rw [hcard_img] at hih
        exact (Finset.card_le_card hsub).trans
          (hih.trans (Nat.mul_le_mul_right _ (boundF_step_same k q)))
      · rw [not_exists] at hex_i
        let F_all := Finset.univ.filter fun p_ey : Encoding N n × Fin p =>
          GoodState env x₀ p_ey.2 ∧
          (∀ i : Fin k, p_ey.1 (evalSym (env i) x₀ p_ey.2) = vals i) ∧
          ((Interaction.query op next).run p_ey.1 (fun i => evalSym (env i) x₀ p_ey.2)).1 =
            (x₀.val : ZMod N) + (M : ZMod N) * (p_ey.2.val : ZMod N)
        let F_bad := F_all.filter fun p_ey => ¬ GoodState env' x₀ p_ey.2
        let F_good := F_all.filter fun p_ey => GoodState env' x₀ p_ey.2
        have hsplit_card : F_all.card = F_good.card + F_bad.card := by
          simpa [F_good, F_bad] using (Finset.card_filter_add_card_filter_not
            (s := F_all) (fun (p_ey : Encoding N n × Fin p) => GoodState env' x₀ p_ey.2)).symm
        have hbad_sub : F_bad ⊆ Finset.univ.filter fun p_ey : Encoding N n × Fin p =>
            GoodState env x₀ p_ey.2 ∧
            (∀ i : Fin k, p_ey.1 (evalSym (env i) x₀ p_ey.2) = vals i) ∧
            ¬ GoodState env' x₀ p_ey.2 := by
          intro p_ey hp_ey
          simp only [F_bad, F_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp_ey ⊢
          exact ⟨hp_ey.1.1, hp_ey.1.2.1, hp_ey.2⟩
        have hbad_bound : F_bad.card ≤ k * extCount N n (Finset.univ.image vals).card :=
          (Finset.card_le_card hbad_sub).trans
            (card_win_bad_branch hp hM hN hcap x₀ env vals L_k hcompat hex_i)
        have hgood_bound : F_good.card ≤
            boundF (k + 1) q * extCount N n (Finset.univ.image vals).card := by
          let T : Finset (Fin n → Bool) := Finset.univ \ Finset.univ.image vals
          have hmaps : ∀ p_ey ∈ F_good, p_ey.1 (evalSym L_k x₀ p_ey.2) ∈ T := by
            intro p_ey hp_ey
            simp only [F_good, F_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp_ey
            rcases hp_ey with ⟨⟨_, hagree, _⟩, hgood'⟩
            simp only [T, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and,
              not_exists]
            intro i heq
            have hne_val : evalSym (env' (Fin.last k)) x₀ p_ey.2 ≠
                evalSym (env' i.castSucc) x₀ p_ey.2 := by
              refine hgood' (Fin.last k) i.castSucc ?_
              intro h
              exact hex_i i (fun y' => by simpa [env'] using h y')
            simp only [env', Fin.snoc_last, Fin.snoc_castSucc] at hne_val
            rw [← hagree i] at heq
            exact hne_val (p_ey.1.injective heq).symm
          rw [Finset.card_eq_sum_card_fiberwise hmaps]
          have hfiber : ∀ w ∈ T,
              (F_good.filter fun p_ey => p_ey.1 (evalSym L_k x₀ p_ey.2) = w).card ≤
              boundF (k + 1) q * extCount N n ((Finset.univ.image vals).card + 1) := by
            intro w hw
            have hw_not : w ∉ Finset.univ.image vals := (Finset.mem_sdiff.mp hw).2
            let vals' : Fin (k + 1) → Fin n → Bool := Fin.snoc vals w
            have hcompat' : ∀ i j : Fin (k + 1),
                (∀ y' : Fin p, evalSym (env' i) x₀ y' = evalSym (env' j) x₀ y') ↔
                  vals' i = vals' j := by
              intro i j
              refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
              · simp [env', vals']
              · intro j'
                simp only [env', vals', Fin.snoc_last, Fin.snoc_castSucc]
                constructor
                · intro h; exact absurd h (hex_i j')
                · intro h
                  exfalso
                  apply hw_not
                  rw [h]
                  exact Finset.mem_image_of_mem vals (Finset.mem_univ j')
              · intro i'
                simp only [env', vals', Fin.snoc_last, Fin.snoc_castSucc]
                constructor
                · intro h; exact absurd (fun y' => (h y').symm) (hex_i i')
                · intro h
                  exfalso
                  apply hw_not
                  rw [← h]
                  exact Finset.mem_image_of_mem vals (Finset.mem_univ i')
              · intro i' j'
                simpa [env', vals'] using hcompat j' i'
            have hcard_img : (Finset.univ.image vals').card =
                (Finset.univ.image vals).card + 1 := by
              have himg_eq : Finset.univ.image vals' = insert w (Finset.univ.image vals) := by
                ext z
                simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · rintro ⟨i, rfl⟩
                  refine Fin.lastCases ?_ ?_ i
                  · exact Or.inl (by simp [vals'])
                  · intro j; exact Or.inr ⟨j, by simp [vals']⟩
                · rintro (rfl | ⟨j, rfl⟩)
                  · exact ⟨Fin.last k, by simp [vals']⟩
                  · exact ⟨j.castSucc, by simp [vals']⟩
              rw [himg_eq, Finset.card_insert_of_notMem hw_not]
            have hsub : (F_good.filter fun p_ey => p_ey.1 (evalSym L_k x₀ p_ey.2) = w) ⊆
                (Finset.univ.filter fun p_ey : Encoding N n × Fin p =>
                  GoodState env' x₀ p_ey.2 ∧
                  (∀ i : Fin (k + 1), p_ey.1 (evalSym (env' i) x₀ p_ey.2) = vals' i) ∧
                  ((next w).run p_ey.1 (fun i => evalSym (env' i) x₀ p_ey.2)).1 =
                    (x₀.val : ZMod N) + (M : ZMod N) * (p_ey.2.val : ZMod N)) := by
              intro p_ey hp_ey
              simp only [F_good, F_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp_ey ⊢
              rcases hp_ey with ⟨⟨⟨_, hagree, hrun⟩, hgood'⟩, hw_eq⟩
              refine ⟨hgood', ?_, ?_⟩
              · intro i
                refine Fin.lastCases ?_ ?_ i
                · simpa [env', vals'] using hw_eq
                · intro j; simpa [env', vals'] using hagree j
              · simp only [Interaction.run] at hrun
                rw [heval_k p_ey.2, hw_eq, ← heval_k p_ey.2, hsnoc_env p_ey.2] at hrun
                exact hrun
            have hih := ih (k + 1) (next w) env' vals' (by omega) hcompat'
            rw [hcard_img] at hih
            exact (Finset.card_le_card hsub).trans hih
          have hsum := Finset.sum_le_sum hfiber
          rw [Finset.sum_const, smul_eq_mul] at hsum
          have hT_card : T.card = 2 ^ n - (Finset.univ.image vals).card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
          have hlt_N : (Finset.univ.image vals).card < N := by
            have : (Finset.univ.image vals).card ≤ k :=
              Finset.card_image_le.trans (by simp)
            omega
          rw [hT_card] at hsum
          refine hsum.trans (le_of_eq ?_)
          calc (2 ^ n - (Finset.univ.image vals).card) *
                (boundF (k + 1) q * extCount N n ((Finset.univ.image vals).card + 1))
              = boundF (k + 1) q * ((2 ^ n - (Finset.univ.image vals).card) *
                extCount N n ((Finset.univ.image vals).card + 1)) := by ring
            _ = boundF (k + 1) q * extCount N n (Finset.univ.image vals).card := by
                rw [← extCount_succ hlt_N]
        calc F_all.card = F_good.card + F_bad.card := hsplit_card
          _ ≤ boundF (k + 1) q * extCount N n (Finset.univ.image vals).card +
              k * extCount N n (Finset.univ.image vals).card :=
              Nat.add_le_add hgood_bound hbad_bound
          _ = (k + boundF (k + 1) q) * extCount N n (Finset.univ.image vals).card := by ring
          _ = boundF k (q + 1) * extCount N n (Finset.univ.image vals).card := by
              rw [boundF_step_new]

private lemma winProb_le_one {α : Type*} (d : PMF α) (f : α → Bool) :
    winProb (d.map f) ≤ 1 := by
  simp only [winProb]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (d.map f).coe_le_one true)

open Classical in
private lemma deterministic_bound {N n q m : ℕ} [NeZero N] (hN : 1 < N) (hcap : N ≤ 2 ^ n)
    (hm : q + 4 * Nat.clog 2 N ≤ m) (hm2 : m ^ 2 ≤ 2 * (N.primeFactors.max'
      (Nat.nonempty_primeFactors.mpr hN))) (s : Strategy N n q) :
    let p := N.primeFactors.max' (Nat.nonempty_primeFactors.mpr hN)
    ((Finset.univ.filter fun p_ex : Encoding N n × ZMod N =>
        observedOutput s p_ex.1 p_ex.2 = p_ex.2).card : ℝ) /
      ((Fintype.card (Encoding N n) : ℝ) * N) ≤ ((boundF 2 q + 1 : ℕ) : ℝ) / p := by
  intro p
  have hp_mem : p ∈ N.primeFactors := Finset.max'_mem _ _
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp_mem
  let M := N / p
  have hN_mul : N = p * M := (Nat.mul_div_cancel' hp_dvd).symm
  have hM_pos : 0 < M := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos
  have hclog : 1 ≤ Nat.clog 2 N := Nat.clog_pos (by decide) hN
  have hm_ge : q + 4 ≤ m := by omega
  have hm_lt_N : m < N := by
    have hp_le : p ≤ N := Nat.le_of_dvd (by omega) hp_dvd
    have h16 : 16 ≤ m ^ 2 := by nlinarith
    have hN8 : 8 ≤ N := by omega
    have hlt_sq : m ^ 2 < N ^ 2 := by nlinarith
    by_contra h
    have : N ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (not_lt.mp h) 2
    nlinarith
  have hq2_lt_N : 2 + q < N := by omega
  let splitEquiv : Fin M × Fin p ≃ ZMod N := {
    toFun := fun xy => (xy.1.val : ZMod N) + (M : ZMod N) * (xy.2.val : ZMod N)
    invFun := fun z => (⟨z.val % M, Nat.mod_lt _ hM_pos⟩,
      ⟨z.val / M, (Nat.div_lt_iff_lt_mul hM_pos).mpr
        (by rw [← hN_mul]; exact ZMod.val_lt z)⟩)
    left_inv := fun ⟨x₀, y⟩ => by
      have hlt : x₀.val + M * y.val < N := by
        have hx : x₀.val < M := x₀.isLt
        have hy : y.val < p := y.isLt
        rw [hN_mul]
        nlinarith
      have hval : (((x₀.val : ZMod N) + (M : ZMod N) * (y.val : ZMod N))).val =
          x₀.val + M * y.val := by
        rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp only [hval]
      · rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x₀.isLt]
      · rw [add_comm, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt x₀.isLt, add_zero]
    right_inv := fun z => by
      have hmod : z.val % M + M * (z.val / M) = z.val := Nat.mod_add_div z.val M
      dsimp only
      rw [← Nat.cast_mul, ← Nat.cast_add, hmod, ZMod.natCast_zmod_val]
  }
  have hcard_total : (Finset.univ.filter fun p_ex : Encoding N n × ZMod N =>
      observedOutput s p_ex.1 p_ex.2 = p_ex.2).card ≤
      ∑ x₀ : Fin M, (1 + boundF 2 q) * Fintype.card (Encoding N n) := by
    have hcard_eq : (Finset.univ.filter fun p_ex : Encoding N n × ZMod N =>
        observedOutput s p_ex.1 p_ex.2 = p_ex.2).card =
        (Finset.univ.filter fun p_exy : Encoding N n × (Fin M × Fin p) =>
          observedOutput s p_exy.1 (splitEquiv p_exy.2) = splitEquiv p_exy.2).card := by
      refine Finset.card_bij (fun p_ex _ => (p_ex.1, splitEquiv.symm p_ex.2)) ?_ ?_ ?_
      · intro p_ex hp_ex
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
          at hp_ex ⊢
        exact hp_ex
      · intro a _ b _ hab
        exact Prod.ext (Prod.ext_iff.mp hab).1
          (splitEquiv.symm.injective (Prod.ext_iff.mp hab).2)
      · intro p_exy hp_exy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp_exy
        exact ⟨(p_exy.1, splitEquiv p_exy.2), by simpa using hp_exy, by simp⟩
    rw [hcard_eq]
    have hbi : (Finset.univ.filter fun p_exy : Encoding N n × (Fin M × Fin p) =>
        observedOutput s p_exy.1 (splitEquiv p_exy.2) = splitEquiv p_exy.2) ⊆
        Finset.biUnion (Finset.univ : Finset (Fin M)) fun x₀ =>
          (Finset.univ.filter fun p_ey : Encoding N n × Fin p =>
            observedOutput s p_ey.1 (splitEquiv (x₀, p_ey.2)) =
              splitEquiv (x₀, p_ey.2)).map
            ⟨fun (p_ey : Encoding N n × Fin p) => (p_ey.1, (x₀, p_ey.2)),
              fun (a b : Encoding N n × Fin p) h =>
                Prod.ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2⟩ := by
      intro ⟨enc, ⟨x₀, y⟩⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map] at hmem ⊢
      exact ⟨x₀, (enc, y), hmem, rfl⟩
    refine (Finset.card_le_card hbi).trans ((Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun x₀ _ => ?_))
    rw [Finset.card_map]
    let env₀ : Fin 2 → ZMod N × ZMod N := ![(1, 0), (0, 1)]
    have hcompat₀ : ∀ w₀ w₁ : Fin n → Bool, w₀ ≠ w₁ →
        ∀ i j : Fin 2, (∀ y' : Fin p, evalSym (env₀ i) x₀ y' = evalSym (env₀ j) x₀ y') ↔
          (![w₀, w₁] : Fin 2 → (Fin n → Bool)) i = ![w₀, w₁] j := by
      intro w₀ w₁ hw i j
      fin_cases i <;> fin_cases j
      · simp
      · constructor
        · intro h
          exfalso
          have h0 := h ⟨0, hp_prime.pos⟩
          have h1 := h ⟨1 % p, Nat.mod_lt 1 hp_prime.pos⟩
          have hmod : 1 % p = 1 := Nat.mod_eq_of_lt hp_prime.one_lt
          have hsub : (M : ZMod N) = 0 := by
            simp [env₀, evalSym, hmod] at h0 h1
            linear_combination h0 - h1
          rw [ZMod.natCast_eq_zero_iff, hN_mul] at hsub
          have : p * M ≤ M := Nat.le_of_dvd hM_pos hsub
          have := hp_prime.one_lt
          nlinarith
        · intro h; exact absurd h hw
      · constructor
        · intro h
          exfalso
          have h0 := h ⟨0, hp_prime.pos⟩
          have h1 := h ⟨1 % p, Nat.mod_lt 1 hp_prime.pos⟩
          have hmod : 1 % p = 1 := Nat.mod_eq_of_lt hp_prime.one_lt
          have hsub : (M : ZMod N) = 0 := by
            simp [env₀, evalSym, hmod] at h0 h1
            linear_combination h1 - h0
          rw [ZMod.natCast_eq_zero_iff, hN_mul] at hsub
          have : p * M ≤ M := Nat.le_of_dvd hM_pos hsub
          have := hp_prime.one_lt
          nlinarith
        · intro h; exact absurd h.symm hw
      · simp
    let F_x₀ := Finset.univ.filter fun p_ey : Encoding N n × Fin p =>
      observedOutput s p_ey.1 (splitEquiv (x₀, p_ey.2)) = splitEquiv (x₀, p_ey.2)
    let F_eq1 := F_x₀.filter fun p_ey => (1 : ZMod N) = splitEquiv (x₀, p_ey.2)
    let F_ne1 := F_x₀.filter fun p_ey => (1 : ZMod N) ≠ splitEquiv (x₀, p_ey.2)
    have hsplit_1 : F_x₀.card = F_ne1.card + F_eq1.card := by
      simpa [F_ne1, F_eq1] using (Finset.card_filter_add_card_filter_not (s := F_x₀)
        (fun (p_ey : Encoding N n × Fin p) => (1 : ZMod N) ≠ splitEquiv (x₀, p_ey.2))).symm
    have heq1_bound : F_eq1.card ≤ Fintype.card (Encoding N n) := by
      by_cases hex1 : ∃ y₁ : Fin p, (1 : ZMod N) = splitEquiv (x₀, y₁)
      · obtain ⟨y₁, hy₁⟩ := hex1
        refine (Finset.card_le_card_of_injOn (fun p_ey => p_ey.1)
          (fun _ _ => Finset.mem_univ _) ?_).trans Finset.card_univ.le
        intro a ha b hb heq
        simp only [Finset.mem_coe, F_eq1, Finset.mem_filter] at ha hb
        have hya : a.2 = y₁ := by
          have : splitEquiv (x₀, a.2) = splitEquiv (x₀, y₁) := ha.2.symm.trans hy₁
          exact congrArg Prod.snd (splitEquiv.injective this)
        have hyb : b.2 = y₁ := by
          have : splitEquiv (x₀, b.2) = splitEquiv (x₀, y₁) := hb.2.symm.trans hy₁
          exact congrArg Prod.snd (splitEquiv.injective this)
        exact Prod.ext heq (hya.trans hyb.symm)
      · have hempty : F_eq1 = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p_ey _ hmem
          exact hex1 ⟨p_ey.2, hmem⟩
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
    let pairs := (Finset.univ : Finset ((Fin n → Bool) × (Fin n → Bool))).filter
      fun w => w.1 ≠ w.2
    have hmaps_pair : ∀ p_ey ∈ F_ne1,
        (p_ey.1 1, p_ey.1 (splitEquiv (x₀, p_ey.2))) ∈ pairs := by
      intro p_ey hp_ey
      simp only [F_ne1, F_x₀, Finset.mem_filter, Finset.mem_univ, true_and, pairs] at hp_ey ⊢
      exact fun heq => hp_ey.2 (p_ey.1.injective heq)
    have hne1_bound : F_ne1.card ≤ boundF 2 q * Fintype.card (Encoding N n) := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps_pair]
      have hfib : ∀ w ∈ pairs,
          (F_ne1.filter fun p_ey => (p_ey.1 1, p_ey.1 (splitEquiv (x₀, p_ey.2))) = w).card ≤
            boundF 2 q * extCount N n 2 := by
        intro w hw
        have hw_ne : w.1 ≠ w.2 := (Finset.mem_filter.mp hw).2
        let vals₀ : Fin 2 → (Fin n → Bool) := ![w.1, w.2]
        have himg2 : (Finset.univ.image vals₀).card = 2 := by
          have : Finset.univ.image vals₀ = {w.1, w.2} := by
            ext z; simp [vals₀, Fin.exists_fin_two, eq_comm]
          rw [this, Finset.card_pair hw_ne]
        have hsub : (F_ne1.filter fun p_ey =>
            (p_ey.1 1, p_ey.1 (splitEquiv (x₀, p_ey.2))) = w) ⊆
            (Finset.univ.filter fun p_ey : Encoding N n × Fin p =>
              GoodState env₀ x₀ p_ey.2 ∧
              (∀ i : Fin 2, p_ey.1 (evalSym (env₀ i) x₀ p_ey.2) = vals₀ i) ∧
              ((s w.1 w.2).run p_ey.1 (fun i => evalSym (env₀ i) x₀ p_ey.2)).1 =
                (x₀.val : ZMod N) + (M : ZMod N) * (p_ey.2.val : ZMod N)) := by
          intro p_ey hp_ey
          simp only [F_ne1, F_x₀, Finset.mem_filter, Finset.mem_univ, true_and] at hp_ey ⊢
          rcases hp_ey with ⟨⟨hobs, hne⟩, hw_eq⟩
          have h1_eq : p_ey.1 1 = w.1 := congrArg Prod.fst hw_eq
          have h2_eq : p_ey.1 (splitEquiv (x₀, p_ey.2)) = w.2 := congrArg Prod.snd hw_eq
          refine ⟨?_, ?_, ?_⟩
          · intro i j hnot
            fin_cases i <;> fin_cases j
            · exact absurd (fun _ => rfl) hnot
            · simpa [env₀, evalSym, splitEquiv] using hne
            · simpa [env₀, evalSym, splitEquiv] using hne.symm
            · exact absurd (fun _ => rfl) hnot
          · intro i
            fin_cases i
            · simpa [env₀, evalSym, vals₀] using h1_eq
            · simpa [env₀, evalSym, splitEquiv, vals₀] using h2_eq
          · have henv_eq : (fun i : Fin 2 => evalSym (env₀ i) x₀ p_ey.2) =
                ![(1 : ZMod N), splitEquiv (x₀, p_ey.2)] := by
              ext i; fin_cases i <;> simp [env₀, evalSym, splitEquiv]
            rw [henv_eq, ← h1_eq, ← h2_eq]
            exact hobs
        have haux := card_win_bound_aux hp_prime hM_pos hN_mul hcap x₀ q 2 (s w.1 w.2) env₀ vals₀
          hq2_lt_N (hcompat₀ w.1 w.2 hw_ne)
        rw [himg2] at haux
        exact (Finset.card_le_card hsub).trans haux
      have hsum := Finset.sum_le_sum hfib
      rw [Finset.sum_const, smul_eq_mul] at hsum
      have hpairs_card : pairs.card = 2 ^ n * (2 ^ n - 1) := by
        have hcompl : pairs = Finset.univ \
            (Finset.univ.filter fun w : (Fin n → Bool) × (Fin n → Bool) => w.1 = w.2) := by
          ext w; simp [pairs]
        have hdiag_card : (Finset.univ.filter fun w : (Fin n → Bool) × (Fin n → Bool) =>
            w.1 = w.2).card = 2 ^ n := by
          have : (Finset.univ.filter fun w : (Fin n → Bool) × (Fin n → Bool) => w.1 = w.2) =
              Finset.univ.image (fun x : Fin n → Bool => (x, x)) := by
            ext ⟨a, b⟩; simp [eq_comm]
          rw [this, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
            Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
        rw [hcompl, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, hdiag_card]
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      rw [hpairs_card] at hsum
      have h_ext : 2 ^ n * (2 ^ n - 1) * extCount N n 2 = Fintype.card (Encoding N n) := by
        rw [card_encoding_eq_extCount_zero hcap, extCount_succ (by omega : 0 < N),
          extCount_succ (by omega : 1 < N), Nat.sub_zero]
        ring
      exact hsum.trans (le_of_eq (by rw [← mul_assoc, mul_comm (2 ^ n * (2 ^ n - 1)), mul_assoc,
        h_ext]))
    calc F_x₀.card = F_ne1.card + F_eq1.card := hsplit_1
      _ ≤ boundF 2 q * Fintype.card (Encoding N n) + Fintype.card (Encoding N n) :=
          Nat.add_le_add hne1_bound heq1_bound
      _ = (1 + boundF 2 q) * Fintype.card (Encoding N n) := by ring
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hcard_total
  have hcast : (Finset.univ.filter fun p_ex : Encoding N n × ZMod N =>
      observedOutput s p_ex.1 p_ex.2 = p_ex.2).card ≤
      M * (boundF 2 q + 1) * Fintype.card (Encoding N n) := by
    simpa [Nat.add_comm, mul_assoc] using hcard_total
  have hreal : ((Finset.univ.filter fun p_ex : Encoding N n × ZMod N =>
      observedOutput s p_ex.1 p_ex.2 = p_ex.2).card : ℝ) ≤
      (M : ℝ) * ((boundF 2 q + 1 : ℕ) : ℝ) * (Fintype.card (Encoding N n) : ℝ) := by
    exact_mod_cast hcast
  have hF_pos : (0 : ℝ) < Fintype.card (Encoding N n) := by
    have := encoding_nonempty (N := N) hcap
    exact_mod_cast Fintype.card_pos (α := Encoding N n)
  have hp_real : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
  have hN_real : (N : ℝ) = (p : ℝ) * (M : ℝ) := by exact_mod_cast hN_mul
  rw [div_le_div_iff₀ (mul_pos hF_pos (by exact_mod_cast (by omega : 0 < N))) hp_real]
  rw [hN_real]
  calc ((Finset.univ.filter fun p_ex : Encoding N n × ZMod N =>
          observedOutput s p_ex.1 p_ex.2 = p_ex.2).card : ℝ) * (p : ℝ)
      ≤ ((M : ℝ) * ((boundF 2 q + 1 : ℕ) : ℝ) * (Fintype.card (Encoding N n) : ℝ)) * (p : ℝ) :=
        mul_le_mul_of_nonneg_right hreal hp_real.le
    _ = ((boundF 2 q + 1 : ℕ) : ℝ) * ((Fintype.card (Encoding N n) : ℝ) * ((p : ℝ) * (M : ℝ))) :=
        by ring

/-- In a cyclic group of order `N ≥ 2` with largest prime divisor `p`, a strategy given the
random identifiers of the generator and the target succeeds with probability strictly less
than `m²/(2p)` if its call budget plus `4⌈log₂ N⌉` is at most `m`. Assume `N ≤ 2^n`, so there
are enough `n`-bit strings to label the group. Draw the secret uniformly in `ZMod N`, draw one
encoding uniformly from all injections of the group into `n`-bit strings, and draw the strategy's
coins from its own law, which need not be uniform. These three draws are mutually independent.
Identity, inversion and composition each use one call; computation on visible bits is free.

Source: A. V. Sutherland, MIT 18.783, Spring 2013, Lecture 11, Theorem 11.1. -/
theorem winProb_lt_sq_div_twice_largestPrime {N n q m : ℕ} (hN : 1 < N)
    (hcap : N ≤ 2 ^ n) (hm : q + 4 * Nat.clog 2 N ≤ m) {R : Type*}
    (coins : PMF R) (a : R → Strategy N n q) :
    let p := N.primeFactors.max' (Nat.nonempty_primeFactors.mpr hN)
    winProb ((experiment hN hcap coins a).map fun z => decide (z.2 = z.1)) <
      (m : ℝ) ^ 2 / (2 * p) := by
  intro p
  have hp_mem : p ∈ N.primeFactors := Finset.max'_mem _ _
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
  by_cases hm2 : 2 * p < m ^ 2
  · have h1 : winProb ((experiment hN hcap coins a).map fun z => decide (z.2 = z.1)) ≤ 1 :=
      winProb_le_one _ _
    have h2 : (1 : ℝ) < (m : ℝ) ^ 2 / (2 * p) := by
      rw [one_lt_div (by positivity)]
      exact_mod_cast hm2
    exact h1.trans_lt h2
  · have hm2_le : m ^ 2 ≤ 2 * p := le_of_not_gt hm2
    have hclog : 1 ≤ Nat.clog 2 N := Nat.clog_pos (by decide) hN
    have hm_ge : q + 4 ≤ m := by omega
    have hstrict_nat : 2 * (boundF 2 q + 1) < m ^ 2 := by
      simp only [boundF]
      have hdiv2 : 2 * (q * (q - 1) / 2) ≤ q * (q - 1) := Nat.mul_div_le _ 2
      have hq_sq : q * (q - 1) ≤ q * q := Nat.mul_le_mul_left q (Nat.sub_le q 1)
      have hq4 : (q + 4) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm_ge 2
      nlinarith
    have hstrict_real : ((boundF 2 q + 1 : ℕ) : ℝ) / p < (m : ℝ) ^ 2 / (2 * p) := by
      rw [div_lt_div_iff₀ hp_pos (by positivity)]
      have hsr : ((2 * (boundF 2 q + 1) : ℕ) : ℝ) < ((m ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hstrict_nat
      have hsr' : 2 * ((boundF 2 q + 1 : ℕ) : ℝ) < (m : ℝ) ^ 2 := by
        simpa [Nat.cast_mul, Nat.cast_pow] using hsr
      nlinarith
    have : NeZero N := ⟨by omega⟩
    have := encoding_nonempty (N := N) hcap
    let probOf (r : R) : ℝ :=
      ((Finset.univ.filter fun p_ex : Encoding N n × ZMod N =>
          observedOutput (a r) p_ex.1 p_ex.2 = p_ex.2).card : ℝ) /
        ((Fintype.card (Encoding N n) : ℝ) * N)
    have hdet : ∀ r : R, probOf r ≤ ((boundF 2 q + 1 : ℕ) : ℝ) / p :=
      fun r => deterministic_bound hN hcap hm hm2_le (a r)
    have hmass_r : ∀ r : R,
        ((PMF.bind (uniformOfFintype (Encoding N n)) fun enc =>
          PMF.map (fun x => decide (observedOutput (a r) enc x = x))
            (uniformOfFintype (ZMod N))) true).toReal = probOf r := by
      intro r
      simp only [PMF.bind_apply, PMF.map_apply]
      have hsum_enc : (∑' enc : Encoding N n, (uniformOfFintype (Encoding N n)) enc *
          ∑' x : ZMod N, (if true = decide (observedOutput (a r) enc x = x) then
            (uniformOfFintype (ZMod N)) x else 0)) =
          (((Finset.univ.filter fun p_ex : Encoding N n × ZMod N =>
            observedOutput (a r) p_ex.1 p_ex.2 = p_ex.2).card : ℕ) : ℝ≥0∞) *
            ((Fintype.card (Encoding N n) : ℝ≥0∞) * N)⁻¹ := by
        simp only [uniformOfFintype, Probability.PMF.uniformOfFinset, PMF.ofFinset_apply,
          Finset.mem_univ, ite_true, Finset.card_univ, ZMod.card]
        rw [tsum_fintype, ← Finset.mul_sum]
        simp_rw [tsum_fintype]
        have hsum_inner : ∀ enc : Encoding N n,
            (∑ x : ZMod N, if true = decide (observedOutput (a r) enc x = x) then
              (N : ℝ≥0∞)⁻¹ else 0) =
            (N : ℝ≥0∞)⁻¹ * ∑ x : ZMod N,
              if decide (observedOutput (a r) enc x = x) = true then 1 else 0 := by
          intro enc
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs with h1 h2 h2 <;> simp_all
        simp_rw [hsum_inner]
        have := encoding_nonempty (N := N) hcap
        rw [← Finset.mul_sum, ENNReal.mul_inv
          (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _))]
        have hsum_eq : (∑ x : Encoding N n, ∑ y : ZMod N,
            if decide (observedOutput (a r) x y = y) = true then (1 : ℝ≥0∞) else 0) =
            ((Finset.univ.filter fun p_ex : Encoding N n × ZMod N =>
              observedOutput (a r) p_ex.1 p_ex.2 = p_ex.2).card : ℝ≥0∞) := by
          rw [← Finset.sum_product']
          simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul, mul_one]
          rfl
        rw [hsum_eq]
        ring
      have hreal := congrArg ENNReal.toReal hsum_enc
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
        ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ← div_eq_mul_inv]
        at hreal
      convert hreal
    obtain ⟨r₀, _, hr₀⟩ := Cslib.Probability.PMF.exists_mem_support_bind_apply_le coins
      (fun r => (uniformOfFintype (Encoding N n)).bind fun enc =>
        (uniformOfFintype (ZMod N)).map fun x =>
          decide (observedOutput (a r) enc x = x)) true
    have hwin_le : winProb ((experiment hN hcap coins a).map fun z => decide (z.2 = z.1)) ≤
        probOf r₀ := by
      simp only [winProb, experiment, PMF.map_bind, PMF.map_comp, Function.comp_def]
      rw [← hmass_r r₀]
      exact ENNReal.toReal_mono ((PMF.coe_le_one _ _).trans_lt ENNReal.one_lt_top).ne hr₀
    exact hwin_le.trans_lt ( (hdet r₀).trans_lt hstrict_real )

end Cslib.Crypto.Framework.GenericGroup.RandomEncoding
