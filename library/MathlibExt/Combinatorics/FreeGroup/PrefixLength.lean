/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Data.List.OfFn
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Words with prescribed reduced prefix lengths

A prefix is taken in the original word, before reduction. The last letter of its normal
form determines which extension cancels, but the number of extensions depends only on the
reduced length. This allows the counts to be multiplied along a prescribed profile.
-/

open Finset FreeGroup

namespace MathlibExt

variable {d n : ℕ}

private def choices (d a b : ℕ) : ℕ :=
  if b = a + 1 then (if a = 0 then 2 * d else 2 * d - 1) else if a = b + 1 then 1 else 0

private lemma count_letters (g : FreeGroup (Fin d)) (b : ℕ) :
    Nat.card {x : Fin d × Bool // (g * mk [x]).toWord.length = b} =
      choices d g.toWord.length b := by
  have hc : #(univ : Finset (Fin d × Bool)) = 2 * d := by simp [Nat.mul_comm]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases he : g.toWord = []
  · have h (x : Fin d × Bool) : (g * mk [x]).toWord.length = 1 := by
      obtain ⟨a, s⟩ := x
      simp [toWord_mul_mk_eq, he]
    simp only [h, he, List.length_nil]
    by_cases hb : b = 1 <;> simp [choices, hb, Ne.symm, hc, Nat.mul_comm]
  -- The inverse of the last reduced letter is the unique cancelling extension.
  let y := g.toWord.getLast he
  let z := (y.1, !y.2)
  have hp : 0 < g.toWord.length := List.length_pos_of_ne_nil he
  have step (x : Fin d × Bool) : (g * mk [x]).toWord.length =
      if x = z then g.toWord.length - 1 else g.toWord.length + 1 := by
    obtain ⟨a, s⟩ := x
    have hinv : g.toWord.getLast? = some (a, !s) ↔ (a, s) = z := by
      rw [List.getLast?_eq_some_getLast he, Option.some.injEq]
      change y = (a, !s) ↔ (a, s) = (y.1, !y.2)
      cases y with
      | mk a' s' => cases s <;> cases s' <;> simp [eq_comm]
    simp only [toWord_mul_mk_eq, hinv]
    split <;> simp
  let S := univ.filter fun x : Fin d × Bool ↦ (g * mk [x]).toWord.length = b
  change S.card = _
  by_cases hu : b = g.toWord.length + 1
  · have hs : S = univ.erase z := by
      ext x
      simp only [S, mem_filter, mem_univ, true_and, mem_erase, and_true, step]
      by_cases hx : x = z <;> simp [hx] <;> omega
    rw [hs, card_erase_of_mem (mem_univ z), hc, choices, ite_eq_left hu, ite_eq_right hp.ne']
  by_cases hd : g.toWord.length = b + 1
  · have hs : S = {z} := by
      ext x
      simp only [S, mem_filter, mem_univ, true_and, mem_singleton, step]
      by_cases hx : x = z <;> simp [hx] <;> omega
    rw [hs, card_singleton, choices, ite_eq_right hu, ite_eq_left hd]
  have hs : S = ∅ := by
    ext x
    simp only [S, mem_filter, mem_univ, true_and, notMem_empty, iff_false, step]
    split <;> omega
  rw [hs, card_empty, choices, ite_eq_right hu, ite_eq_right hd]

private def realizes (h : ℕ → ℕ) (w : Fin n → Fin d × Bool) : Prop :=
  ∀ i ≤ n, (mk ((List.ofFn w).take i)).toWord.length = h i

private lemma count_succ (d n : ℕ) (h : ℕ → ℕ) :
    Nat.card {w : Fin (n + 1) → Fin d × Bool // realizes h w} =
      Nat.card {w : Fin n → Fin d × Bool // realizes h w} * choices d (h n) (h (n + 1)) := by
  classical
  let A := Fin d × Bool
  let last (w : Fin n → A) (x : A) :=
    (mk (List.ofFn w) * mk [x]).toWord.length = h (n + 1)
  -- Tag each possible last letter by the full, unreduced prefix it extends.
  let e : (Σ _ : Fin n → A, A) ≃ (Fin (n + 1) → A) :=
    (Equiv.sigmaEquivProd _ _).trans ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ ↦ A))
  have he (p : Σ _ : Fin n → A, A) : realizes h p.1 ∧ last p.1 p.2 ↔ realizes h (e p) := by
    obtain ⟨w, x⟩ := p
    have hw : List.ofFn (e ⟨w, x⟩) = List.ofFn w ++ [x] := by
      rw [List.ofFn_succ']
      simp [e, List.concat_eq_append]
    simp only [realizes, hw, last, mul_mk]
    constructor
    · rintro ⟨hw, hx⟩ i hi
      rcases hi.eq_or_lt with rfl | hi
      · rwa [List.take_of_length_le (by simp)]
      rw [List.take_append_of_le_length (by simpa using Nat.le_of_lt_succ hi)]
      exact hw i (Nat.le_of_lt_succ hi)
    · intro hfull
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · simpa only [List.take_append_of_le_length (by simpa using hi : i ≤ (List.ofFn w).length)]
          using hfull i (Nat.le_succ_of_le hi)
      · simpa only [List.take_of_length_le (by simp : (List.ofFn w ++ [x]).length ≤ n + 1)]
          using hfull (n + 1) le_rfl
  rw [← Nat.card_congr (e.subtypeEquiv he),
    Nat.card_congr (Equiv.subtypeSigmaEquivSigma (p := realizes h) (q := last)), Nat.card_sigma]
  have hcount (w : {w : Fin n → A // realizes h w}) :
      Nat.card {x : A // last w x} = choices d (h n) (h (n + 1)) := by
    have hw := w.property n le_rfl
    rw [List.take_of_length_le (by simp)] at hw
    exact (count_letters (mk (List.ofFn w.val)) (h (n + 1))).trans (by rw [hw])
  simp only [hcount, sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

private lemma count_product (d n : ℕ) (h : ℕ → ℕ) :
    Nat.card {w : Fin n → Fin d × Bool // realizes h w} =
      if h 0 = 0 then ∏ i ∈ range n, choices d (h i) (h (i + 1)) else 0 := by
  induction n with
  | zero =>
    by_cases h0 : h 0 = 0
    · simp [realizes, h0]
    · simp [realizes, h0, Ne.symm h0]
  | succ n ih =>
    rw [count_succ, ih, prod_range_succ]
    split <;> simp

/-- **Words with prescribed reduced prefix lengths.** Take all words of length $n$ on
$d\ge1$ generators and their formal inverses, allowing adjacent cancellations. For each $i$,
reduce the first $i$ letters and count the letters in the resulting normal form. A profile
$h_0,\ldots,h_n$ occurs only if it starts at zero and every step is a rise or fall by one.
For such a profile with $u$ rises, of which $r$ start at zero, the count is $(2d)^r(2d-1)^{u-r}$.
The empty word gives the single profile $(0)$ at length zero. -/
public theorem words_with_reduced_prefix_lengths (d n : ℕ) (h : ℕ → ℕ) (_hd : 1 ≤ d) :
    let W := Fin n → Fin d × Bool
    let L := fun (w : W) i ↦ (FreeGroup.mk ((List.ofFn w).take i)).toWord.length
    let good := h 0 = 0 ∧ ∀ i < n, h (i + 1) = h i + 1 ∨ h i = h (i + 1) + 1
    let U := (range n).filter (fun i ↦ h (i + 1) = h i + 1)
    let r := (U.filter (fun i ↦ h i = 0)).card
    Nat.card {w : W // ∀ i ≤ n, L w i = h i} =
      if good then (2 * d) ^ r * (2 * d - 1) ^ (U.card - r) else 0 := by
  intro W L good U r
  change Nat.card {w : Fin n → Fin d × Bool // realizes h w} = _
  rw [count_product]
  by_cases h0 : h 0 = 0
  · rw [ite_eq_left h0]
    split_ifs with hg
    · have hprod : (∏ i ∈ range n, choices d (h i) (h (i + 1))) =
          ∏ i ∈ U, if h i = 0 then 2 * d else 2 * d - 1 := by
        unfold U
        rw [prod_filter]
        apply prod_congr rfl
        intro i hi
        unfold choices
        split
        · rfl
        · exact ite_eq_left ((hg.2 i (mem_range.mp hi)).resolve_left (by assumption))
      rw [hprod, prod_ite, prod_const, prod_const]
      have hc := card_filter_add_card_filter_not (s := U) (fun i ↦ h i = 0)
      have he : U.card - r = (U.filter (fun i ↦ ¬h i = 0)).card := by unfold r; omega
      rw [he]
    · have hbad : ¬∀ i < n, h (i + 1) = h i + 1 ∨ h i = h (i + 1) + 1 :=
        fun hstep ↦ hg ⟨h0, hstep⟩
      push Not at hbad
      obtain ⟨i, hi, hu, hd⟩ := hbad
      exact prod_eq_zero (mem_range.mpr hi) (by simp [choices, hu, hd])
  · rw [ite_eq_right h0, ite_eq_right (fun hg : good ↦ h0 hg.1)]

end MathlibExt
