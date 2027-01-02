/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Logic.Equiv.Sum

/-!
# Signed inversion sequences avoiding {bar1bar0, bar0bar1, bar01, 0bar1} (class C50)

Both pattern sets have the same avoiders: the three common ascent patterns force every
barred entry to be zero, after which the fourth pattern of each set is vacuous. Decomposing
the common avoiders by their last entry gives the recurrence for their generating function.

Statements from Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of
Length-2 Signed Patterns*, INTEGERS 26 (2026), Article A74.
-/

namespace MetaMathlibExt

open Nat PowerSeries

namespace signedInvSeq_wilf_and_gf_b1b0_b0b1_b01_0b1

private abbrev Entry := ℕ × Bool

private abbrev patterns (b : Bool) : Finset SignedPattern2 :=
  {⟨.gt, true, b⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, true⟩}

-- Every ascent is unbarred at both ends.
private def Allowed (x y : Entry) : Prop :=
  x.1 < y.1 → x.2 = false ∧ y.2 = false

private def Valid {n : ℕ} (e : Fin n → Entry) : Prop :=
  ∀ i j, i < j → Allowed (e i) (e j)

private abbrev Avoiders (n : ℕ) := {e : Fin n → Entry // (∀ i, (e i).1 ≤ i) ∧ Valid e}

private theorem barred_zero {n : ℕ} {e : Fin n → Entry} (bound : ∀ i, (e i).1 ≤ i)
    (h : Valid e) {i : Fin n} (hi : (e i).2 = true) : (e i).1 = 0 := by
  by_contra hne
  have h0 : (e ⟨0, i.pos⟩).1 ≤ 0 := bound _
  have hlt : (⟨0, i.pos⟩ : Fin n) < i := (Nat.pos_of_ne_zero hne).trans_le (bound i)
  simpa [hi] using (h _ i hlt (by omega)).2

private theorem avoids_iff {n : ℕ} (b : Bool) (e : Fin n → Entry)
    (bound : ∀ i, (e i).1 ≤ i) :
    (∀ p ∈ patterns b, ¬ SignedInvSeqContains e p) ↔ Valid e := by
  rw [signedInvSeqAvoids_iff_pairs]
  constructor
  · intro h i j hij hlt
    have hp := h i j hij
    rw [compare_lt_iff_lt.mpr hlt] at hp
    cases hi : (e i).2 <;> cases hj : (e j).2 <;> simp [patterns, hi, hj] at hp ⊢
  · intro h i j hij hm
    have ha := h i j hij
    have hz := barred_zero bound h (i := i)
    cases hi : (e i).2 <;> cases hj : (e j).2 <;>
      simp_all [patterns, Allowed, compare_lt_iff_lt, compare_gt_iff_gt]

private theorem count_eq (b : Bool) (n : ℕ) :
    signedInvAvoidCount (patterns b) n = Nat.card (Avoiders n) :=
  Nat.card_congr
    (Equiv.subtypeEquivRight fun e =>
      ⟨fun h => ⟨h.1, (avoids_iff b e h.1).mp h.2⟩,
        fun h => ⟨h.1, (avoids_iff b e h.1).mpr h.2⟩⟩)

private instance avoidersFinite (n : ℕ) : Finite (Avoiders n) :=
  Finite.of_injective
    (fun (w : Avoiders n) (i : Fin n) =>
      ((⟨(w.val i).1, Nat.lt_succ_of_le (w.property.1 i)⟩ : Fin (i.val + 1)), (w.val i).2))
    (by
      intro u v h
      apply Subtype.ext
      funext i
      exact Prod.ext (congrArg (fun w => (w i).1.val) h) (congrArg (fun w => (w i).2) h))

private abbrev last {n : ℕ} (w : Avoiders (n + 1)) : Entry := w.val (Fin.last n)

private def snocWord {n : ℕ} (w : Avoiders n) (a : Entry) (ha : a.1 ≤ n)
    (hall : ∀ i, Allowed (w.val i) a) : Avoiders (n + 1) := by
  refine ⟨Fin.snoc w.val a, ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simpa using ha
    | cast i => simpa using w.property.1 i
  · intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact (lt_irrefl _ hij).elim
      | cast i => simpa using hall i
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
      | cast i => simpa using w.property.2 i j (Fin.castSucc_lt_castSucc_iff.mp hij)

private def dropLast {n : ℕ} (w : Avoiders (n + 1)) : Avoiders n :=
  ⟨Fin.init w.val, fun i => w.property.1 i.castSucc,
    fun i j h => w.property.2 i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr h)⟩

private theorem drop_snoc {n : ℕ} (w : Avoiders n) (a : Entry) (ha : a.1 ≤ n)
    (hall : ∀ i, Allowed (w.val i) a) : dropLast (snocWord w a ha hall) = w := by
  apply Subtype.ext
  exact Fin.init_snoc (α := fun _ => Entry) a w.val

private theorem snoc_drop {n : ℕ} (w : Avoiders (n + 1)) (a : Entry) (ha : a.1 ≤ n)
    (hall : ∀ i, Allowed ((dropLast w).val i) a) (h : last w = a) :
    snocWord (dropLast w) a ha hall = w := by
  apply Subtype.ext
  change Fin.snoc (Fin.init w.val) a = w.val
  rw [← h, Fin.snoc_init_self]

private abbrev ZeroLast (n : ℕ) := {w : Avoiders (n + 1) // (last w).1 = 0}

private theorem allowed_zero (x : Entry) (s : Bool) : Allowed x (0, s) :=
  fun hlt => (Nat.not_lt_zero _ hlt).elim

private def zeroEquiv (n : ℕ) : ZeroLast n ≃ Avoiders n × Bool where
  toFun w := (dropLast w.val, (last w.val).2)
  invFun p := ⟨snocWord p.1 (0, p.2) (Nat.zero_le n) (fun i => allowed_zero _ _),
    by simp [last, snocWord]⟩
  left_inv w :=
    Subtype.ext (snoc_drop w.val (0, (last w.val).2) (Nat.zero_le n) (fun i => allowed_zero _ _)
      (Prod.ext w.property rfl))
  right_inv p := by
    refine Prod.ext (drop_snoc p.1 (0, p.2) (Nat.zero_le n) (fun i => allowed_zero _ _)) ?_
    simp [last, snocWord]

private theorem card_zero (n : ℕ) : Nat.card (ZeroLast n) = 2 * Nat.card (Avoiders n) := by
  have hB : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [Nat.card_congr (zeroEquiv n), Nat.card_prod, hB, mul_comm]

private abbrev PosLast (n : ℕ) := {w : Avoiders (n + 1) // 0 < (last w).1}

private abbrev UnbarredWords (n : ℕ) := {w : Avoiders n // ∀ i, (w.val i).2 = false}

private abbrev PosVals (n : ℕ) := {v : Fin (n + 1) // 0 < v.val}

private theorem drop_unbarred {n : ℕ} (w : Avoiders (n + 1)) (hpos : 0 < (last w).1) :
    ∀ i, ((dropLast w).val i).2 = false := by
  intro i
  cases hb : (w.val i.castSucc).2
  · exact hb
  · have hz : (w.val i.castSucc).1 = 0 := barred_zero w.property.1 w.property.2 hb
    have hlt : i.castSucc < Fin.last n := Fin.castSucc_lt_last i
    have hpos' : 0 < (w.val (Fin.last n)).1 := hpos
    have hall := w.property.2 i.castSucc (Fin.last n) hlt (by omega)
    simp [hb] at hall

private theorem last_unbarred {n : ℕ} (w : Avoiders (n + 1)) (hpos : 0 < (last w).1) :
    (last w).2 = false := by
  cases hb : (last w).2
  · rfl
  · have hz : (last w).1 = 0 := barred_zero w.property.1 w.property.2 hb
    simp [hz] at hpos

private def unbarredEquiv (n : ℕ) : UnbarredWords n ≃ ((i : Fin n) → Fin (i.val + 1)) where
  toFun w i := ⟨(w.val.val i).1, Nat.lt_succ_of_le (w.val.property.1 i)⟩
  invFun a :=
    ⟨⟨fun i => ((a i).val, false), fun i => Nat.le_of_lt_succ (a i).isLt,
      fun i j _ _ => ⟨rfl, rfl⟩⟩, fun _ => rfl⟩
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact Prod.ext rfl (w.property i).symm
  right_inv a := rfl

private theorem card_unbarred (n : ℕ) : Nat.card (UnbarredWords n) = n ! := by
  rw [Nat.card_congr (unbarredEquiv n), Nat.card_pi]
  simp only [Nat.card_fin]
  rw [Fin.prod_univ_eq_prod_range fun i => i + 1, Finset.prod_range_add_one_eq_factorial]

private theorem card_posVals (n : ℕ) : Nat.card (PosVals n) = n := by
  simp [PosVals, Fintype.card_subtype, Fin.card_filter_univ_succ]

private def posEquiv (n : ℕ) : PosLast n ≃ UnbarredWords n × PosVals n where
  toFun w :=
    (⟨dropLast w.val, drop_unbarred w.val w.property⟩,
      ⟨⟨(last w.val).1, Nat.lt_succ_of_le (w.val.property.1 (Fin.last n))⟩, by
        change 0 < (last w.val).1
        exact w.property⟩)
  invFun p :=
    ⟨snocWord p.1.val (p.2.val.val, false) (Nat.le_of_lt_succ p.2.val.isLt)
        (fun i _ => ⟨p.1.property i, rfl⟩),
      by simpa only [last, snocWord, Fin.snoc_last] using p.2.property⟩
  left_inv w :=
    Subtype.ext (snoc_drop w.val ((last w.val).1, false) (w.val.property.1 (Fin.last n))
      (fun i _ => ⟨drop_unbarred w.val w.property i, rfl⟩)
      (Prod.ext rfl (last_unbarred w.val w.property)))
  right_inv p := by
    refine Prod.ext ?_ ?_
    · exact Subtype.ext (drop_snoc p.1.val (p.2.val.val, false) (Nat.le_of_lt_succ p.2.val.isLt)
        (fun i _ => ⟨p.1.property i, rfl⟩))
    · apply Subtype.ext
      rw [Fin.ext_iff]
      simp only [last, snocWord, Fin.snoc_last]

private theorem card_pos (n : ℕ) : Nat.card (PosLast n) = n ! * n := by
  rw [Nat.card_congr (posEquiv n), Nat.card_prod, card_unbarred, card_posVals]

private theorem card_succ (n : ℕ) :
    Nat.card (Avoiders (n + 1)) = 2 * Nat.card (Avoiders n) + n ! * n := by
  classical
  have hsplit : Avoiders (n + 1) ≃ ZeroLast n ⊕ {w : Avoiders (n + 1) // ¬ (last w).1 = 0} :=
    (Equiv.sumCompl (fun w : Avoiders (n + 1) => (last w).1 = 0)).symm
  have hpos : {w : Avoiders (n + 1) // ¬ (last w).1 = 0} ≃ PosLast n :=
    Equiv.subtypeEquivRight fun w => ⟨Nat.pos_of_ne_zero, fun h => by omega⟩
  rw [Nat.card_congr hsplit, Nat.card_sum, Nat.card_congr hpos, card_zero, card_pos]

private theorem recurrence (n : ℕ) :
    signedInvAvoidCount (patterns true) (n + 1) + n ! =
      2 * signedInvAvoidCount (patterns true) n + (n + 1)! := by
  rw [count_eq, count_eq, card_succ, Nat.factorial_succ]
  ring

end signedInvSeq_wilf_and_gf_b1b0_b0b1_b01_0b1

open signedInvSeq_wilf_and_gf_b1b0_b0b1_b01_0b1 in
/-- **Signed inversion sequences avoiding $\{\bar1\bar0, \bar0\bar1, \bar01, 0\bar1\}$.** For a set
$B$ of length-2 signed patterns (a bar marks a barred letter), let $|\bar I_n(B)|$ be the number of
signed inversion sequences of length $n$ avoiding every pattern of $B$, and let
$F_B(x) = \sum_{n \ge 0} |\bar I_n(B)| x^n \in \mathbb{Q}[[x]]$. Let
$B = \{\bar1\bar0, \bar0\bar1, \bar01, 0\bar1\}$ and $C = \{\bar10, \bar0\bar1, \bar01, 0\bar1\}$.
Then $|\bar I_n(B)| = |\bar I_n(C)|$ for every $n \ge 0$, and
$(1 - 2x) F_B(x) = (1 - x) \sum_{j \ge 0} j!\, x^j$, that is,
$F_B(x) = \frac{1 - x}{1 - 2x} \sum_{j \ge 0} j!\, x^j$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C50) (`integers-2026-A74-thm-3`). -/
public theorem signedInvSeq_wilf_and_gf_b1b0_b0b1_b01_0b1 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩,
        ⟨.lt, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩,
          ⟨.lt, false, true⟩} ∧
    (1 - 2 * X) * signedInvAvoidGF {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩,
        ⟨.lt, false, true⟩} =
      (1 - X) * PowerSeries.mk fun j => (j ! : ℚ) := by
  constructor
  · funext n
    exact (count_eq true n).trans (count_eq false n).symm
  · let F := signedInvAvoidGF (patterns true)
    let G : ℚ⟦X⟧ := PowerSeries.mk fun j => (j ! : ℚ)
    change (1 - 2 * X) * F = (1 - X) * G
    have expand : (1 - 2 * X) * F = F - X * F - X * F := by ring
    have rexpand : (1 - X) * G = G - X * G := by ring
    rw [expand, rexpand]
    ext n
    cases n with
    | zero =>
      simp only [map_sub, coeff_zero_X_mul, F, G, coeff_signedInvAvoidGF,
        signedInvAvoidCount_zero, coeff_mk, Nat.factorial_zero, Nat.cast_one, sub_zero]
    | succ n =>
      simp only [map_sub, coeff_succ_X_mul, F, G, coeff_signedInvAvoidGF, coeff_mk]
      have h : ((signedInvAvoidCount (patterns true) (n + 1) : ℕ) : ℚ) + ((n ! : ℕ) : ℚ) =
          2 * ((signedInvAvoidCount (patterns true) n : ℕ) : ℚ) +
            (((n + 1)! : ℕ) : ℚ) := by
        exact_mod_cast recurrence n
      linarith

end MetaMathlibExt
