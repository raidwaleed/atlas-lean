/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import MathlibExt.Combinatorics.Additive.BoseChowlaSubgroup
public import MathlibExt.Combinatorics.Additive.FiniteFieldDifferenceBases
public import MathlibExt.Combinatorics.Additive.GDifferenceBasisScaling
public import MathlibExt.Combinatorics.Additive.ZModDifferenceBasis
public import MathlibExt.Combinatorics.GDifferenceBases
public import MathlibExt.Combinatorics.GDifferenceBasesGroupDiffBasisNumberLeHundredSqrt
public import MathlibExt.Combinatorics.GDifferenceBasesTendstoGroupDiffBasisNumberEvenOdd
public import MathlibExt.Combinatorics.GDifferenceBasesExistsBoundedDiffSetCardDivSqrtTendsto
public import MathlibExt.Combinatorics.GDifferenceBasesTendstoGroupDiffBasisNumberGaloisFieldProd
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Int.ModEq

namespace MetaMathlibExt

open Filter Topology
open scoped BigOperators

namespace GDifferenceBasesCompleteHelpers

/-- A basis for a nonempty interval also represents zero with the required multiplicity. -/
private theorem le_subRepCount_zero_of_one {B : Finset ℤ} {g : ℕ} (h : g ≤ subRepCount B 1) :
    g ≤ subRepCount B 0 := by
  rw [subRepCount_zero]
  refine h.trans (Finset.card_le_card_of_injOn Prod.snd ?_ ?_)
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  · intro p hp r hr he
    have hp' := (Finset.mem_filter.mp hp).2
    have hr' := (Finset.mem_filter.mp hr).2
    exact Prod.ext (by omega) he

/-- Lifting `B`-representations of `t` via fixed Singer elements `a i, a j`. -/
private theorem subRepCount_le_singer_image (q : ℕ) (a : Fin (q + 1) → ℤ) (B : Finset ℤ)
    (i j : Fin (q + 1)) (t : ℤ) :
    subRepCount B t ≤ subRepCount
      ((Finset.univ ×ˢ B).image fun ib : Fin (q + 1) × ℤ => a ib.1 + (q ^ 2 + q + 1) * ib.2)
      ((a i - a j) + (q ^ 2 + q + 1 : ℤ) * t) := by
  set m : ℤ := (q : ℤ) ^ 2 + q + 1
  have hm : m ≠ 0 := by positivity
  apply Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => (a i + m * p.1, a j + m * p.2))
  · intro p hp
    obtain ⟨hpB, hpt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpB
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_image_of_mem _ (Finset.mk_mem_product (Finset.mem_univ i) hp1)
    · exact Finset.mem_image_of_mem _ (Finset.mk_mem_product (Finset.mem_univ j) hp2)
    · change a i + m * p.1 - (a j + m * p.2) = a i - a j + m * t
      rw [← hpt]
      ring
  · intro p _ r _ h
    exact Prod.ext
      (mul_left_cancel₀ hm (add_left_cancel (congrArg Prod.fst h)))
      (mul_left_cancel₀ hm (add_left_cancel (congrArg Prod.snd h)))

/-- Symmetry of difference representation counts: `r_{A-A}(-d) = r_{A-A}(d)`. -/
private theorem subRepCount_neg (A : Finset ℤ) (d : ℤ) :
    subRepCount A (-d) = subRepCount A d := by
  unfold subRepCount
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hprod, heq⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, by omega⟩
  · intro p _ r _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro p hp
    obtain ⟨hprod, heq⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
    exact ⟨(p.2, p.1),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, by omega⟩, rfl⟩

/-- Sliding-window sum of counts: every `a ∈ A ⊆ [1, n]` lies in exactly `m` windows
`[k, k + m - 1]` with `k ∈ [2 - m, n]`. -/
private theorem sum_window_card (A : Finset ℤ) (n m : ℕ) (hm : 1 ≤ m)
    (hA : A ⊆ Finset.Icc (1 : ℤ) n) :
    ∑ k ∈ Finset.Icc (2 - (m : ℤ)) n, (A.filter fun a => k ≤ a ∧ a ≤ k + m - 1).card =
      m * A.card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    ∑ a ∈ A, ∑ k ∈ Finset.Icc (2 - (m : ℤ)) n, (if k ≤ a ∧ a ≤ k + m - 1 then 1 else 0)
      = ∑ a ∈ A, (Finset.Icc (a - (m : ℤ) + 1) a).card := by
        refine Finset.sum_congr rfl fun a ha => ?_
        obtain ⟨ha1, han⟩ := Finset.mem_Icc.mp (hA ha)
        rw [← Finset.card_filter]
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
    _ = ∑ _a ∈ A, m := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Int.card_Icc]
        omega
    _ = m * A.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Double counting ordered distinct pairs `(a, b)` inside sliding windows `[k, k + m - 1]`. -/
private theorem sum_window_pairs_le (A : Finset ℤ) (g n m : ℕ) (hm : 1 ≤ m)
    (hA : A ⊆ Finset.Icc (1 : ℤ) n) (hrep : ∀ x : ℤ, x ≠ 0 → subRepCount A x ≤ g) :
    ∑ k ∈ Finset.Icc (2 - (m : ℤ)) n,
        (A.filter fun a => k ≤ a ∧ a ≤ k + m - 1).card *
          ((A.filter fun a => k ≤ a ∧ a ≤ k + m - 1).card - 1) ≤
      g * m * m := by
  let W (k : ℤ) : Finset ℤ := A.filter fun a => k ≤ a ∧ a ≤ k + m - 1
  let P (k : ℤ) : Finset (ℤ × ℤ) := (A ×ˢ A).filter fun p =>
    p.1 ≠ p.2 ∧ k ≤ p.1 ∧ p.1 ≤ k + m - 1 ∧ k ≤ p.2 ∧ p.2 ≤ k + m - 1
  have hcardP : ∀ k : ℤ, (W k).card * ((W k).card - 1) = (P k).card := by
    intro k
    have hdiag : (W k).offDiag.card = (W k).card * ((W k).card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    rw [← hdiag]
    congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product, W, P]
    tauto
  have hsumP : ∑ k ∈ Finset.Icc (2 - (m : ℤ)) n, (P k).card =
      ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ |p.1 - p.2| < (m : ℤ)),
        ((m : ℤ) - |p.1 - p.2|).toNat := by
    simp_rw [P, Finset.card_filter]
    rw [Finset.sum_comm]
    rw [← Finset.sum_filter_add_sum_filter_not (A ×ˢ A)
      (fun p : ℤ × ℤ => p.1 ≠ p.2 ∧ |p.1 - p.2| < (m : ℤ))]
    have hzero : ∑ p ∈ (A ×ˢ A).filter (fun p => ¬(p.1 ≠ p.2 ∧ |p.1 - p.2| < (m : ℤ))),
        ∑ k ∈ Finset.Icc (2 - (m : ℤ)) n,
          (if p.1 ≠ p.2 ∧ k ≤ p.1 ∧ p.1 ≤ k + m - 1 ∧ k ≤ p.2 ∧ p.2 ≤ k + m - 1 then 1 else 0) =
        0 := by
      refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun k _ => ?_
      have hnot := (Finset.mem_filter.mp hp).2
      split_ifs with hc
      · exfalso
        apply hnot
        refine ⟨hc.1, ?_⟩
        rw [abs_lt]
        omega
      · rfl
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hprod, hne, hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
    obtain ⟨h1lo, h1hi⟩ := Finset.mem_Icc.mp (hA hp1)
    obtain ⟨h2lo, h2hi⟩ := Finset.mem_Icc.mp (hA hp2)
    rw [← Finset.card_filter]
    have hset : (Finset.Icc (2 - (m : ℤ)) n).filter
        (fun k => p.1 ≠ p.2 ∧ k ≤ p.1 ∧ p.1 ≤ k + m - 1 ∧ k ≤ p.2 ∧ p.2 ≤ k + m - 1) =
        Finset.Icc (max p.1 p.2 - m + 1) (min p.1 p.2) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
      constructor
      · intro ⟨_, _, h1, h2, h3, h4⟩; omega
      · intro ⟨hlo, hhi⟩; exact ⟨⟨by omega, by omega⟩, hne, by omega, by omega, by omega, by omega⟩
    rw [hset, Int.card_Icc]
    have hdiff : min p.1 p.2 + 1 - (max p.1 p.2 - m + 1) = (m : ℤ) - |p.1 - p.2| := by
      rcases le_total p.1 p.2 with h | h
      · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by omega)]
        omega
      · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by omega)]
        omega
    rw [hdiff]
  have hfiber : ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ |p.1 - p.2| < (m : ℤ)),
        ((m : ℤ) - |p.1 - p.2|).toNat =
      ∑ d ∈ Finset.Ico (1 : ℤ) m,
        ((m : ℤ) - d).toNat * (subRepCount A d + subRepCount A (-d)) := by
    have hpart : ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ |p.1 - p.2| < (m : ℤ)),
          ((m : ℤ) - |p.1 - p.2|).toNat =
        ∑ d ∈ Finset.Ico (1 : ℤ) m,
          ∑ p ∈ ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ |p.1 - p.2| < (m : ℤ))).filter
              (fun p => |p.1 - p.2| = d),
            ((m : ℤ) - |p.1 - p.2|).toNat := by
      symm
      apply Finset.sum_fiberwise_of_maps_to
      intro p hp
      obtain ⟨_, hne, hlt⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_Ico.mpr ⟨?_, hlt⟩
      have hpos : 0 < |p.1 - p.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
      omega
    rw [hpart]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd1, hdm⟩ := Finset.mem_Ico.mp hd
    have hconst : ∑ p ∈ ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ |p.1 - p.2| < (m : ℤ))).filter
          (fun p => |p.1 - p.2| = d), ((m : ℤ) - |p.1 - p.2|).toNat =
        (((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ |p.1 - p.2| < (m : ℤ))).filter
          (fun p => |p.1 - p.2| = d)).card * ((m : ℤ) - d).toNat := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hconst, mul_comm]
    congr 1
    have hdisj : Disjoint ((A ×ˢ A).filter fun p => p.1 - p.2 = d)
        ((A ×ˢ A).filter fun p => p.1 - p.2 = -d) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      omega
    rw [subRepCount, subRepCount, ← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · intro ⟨⟨hpA, _, _⟩, habs⟩
      rcases eq_or_eq_neg_of_abs_eq habs with h | h
      · exact Or.inl ⟨hpA, h⟩
      · exact Or.inr ⟨hpA, h⟩
    · rintro (⟨hpA, h⟩ | ⟨hpA, h⟩)
      · refine ⟨⟨hpA, by omega, ?_⟩, ?_⟩
        · rw [h, abs_of_pos (by omega)]; exact hdm
        · rw [h, abs_of_pos (by omega)]
      · refine ⟨⟨hpA, by omega, ?_⟩, ?_⟩
        · rw [h, abs_neg, abs_of_pos (by omega)]; exact hdm
        · rw [h, abs_neg, abs_of_pos (by omega)]
  have hsum_le : ∑ d ∈ Finset.Ico (1 : ℤ) m,
        (m - d).toNat * (subRepCount A d + subRepCount A (-d)) ≤
      g * m * m := by
    have hstep1 : ∑ d ∈ Finset.Ico (1 : ℤ) m,
          (m - d).toNat * (subRepCount A d + subRepCount A (-d)) ≤
        ∑ d ∈ Finset.Ico (1 : ℤ) m, (m - d).toNat * (2 * g) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hdne : d ≠ 0 := by have := (Finset.mem_Ico.mp hd).1; omega
      have h1 := hrep d hdne
      have h2 : subRepCount A (-d) ≤ g := by rw [subRepCount_neg]; exact h1
      exact Nat.mul_le_mul_left _ (by omega)
    have hstep2 : ∑ d ∈ Finset.Ico (1 : ℤ) m, (m - d).toNat * (2 * g) =
        (2 * g) * ∑ d ∈ Finset.Ico (1 : ℤ) m, (m - d).toNat := by
      rw [← Finset.sum_mul, mul_comm]
    have hstep3 : 2 * ∑ d ∈ Finset.Ico (1 : ℤ) m, (m - d).toNat = m * (m - 1) := by
      have hsum_nat : ∑ d ∈ Finset.Ico (1 : ℤ) m, (m - d).toNat = ∑ k ∈ Finset.range m, k := by
        rw [Finset.sum_range_eq_add_Ico _ hm]
        simp only [zero_add]
        refine Finset.sum_bij (fun d _ => (m - d).toNat) ?_ ?_ ?_ ?_
        · intro d hd
          obtain ⟨hd1, hdm⟩ := Finset.mem_Ico.mp hd
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro d1 hd1 d2 hd2 heq
          obtain ⟨_, h1⟩ := Finset.mem_Ico.mp hd1
          obtain ⟨_, h2⟩ := Finset.mem_Ico.mp hd2
          omega
        · intro k hk
          obtain ⟨hk1, hkm⟩ := Finset.mem_Ico.mp hk
          exact ⟨(m : ℤ) - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hsum_nat]
      have := Finset.sum_range_id_mul_two m
      omega
    calc
      ∑ d ∈ Finset.Ico (1 : ℤ) m,
          (m - d).toNat * (subRepCount A d + subRepCount A (-d))
        ≤ (2 * g) * ∑ d ∈ Finset.Ico (1 : ℤ) m, (m - d).toNat := by
          rw [← hstep2]; exact hstep1
      _ = g * (2 * ∑ d ∈ Finset.Ico (1 : ℤ) m, (m - d).toNat) := by ring
      _ = g * (m * (m - 1)) := by rw [hstep3]
      _ ≤ g * (m * m) := Nat.mul_le_mul_left g (Nat.mul_le_mul_left m (Nat.sub_le m 1))
      _ = g * m * m := by ring
  calc
    ∑ k ∈ Finset.Icc (2 - (m : ℤ)) n, (W k).card * ((W k).card - 1)
      = ∑ k ∈ Finset.Icc (2 - (m : ℤ)) n, (P k).card := Finset.sum_congr rfl fun k _ => hcardP k
    _ = ∑ d ∈ Finset.Ico (1 : ℤ) m,
          (m - d).toNat * (subRepCount A d + subRepCount A (-d)) := hsumP.trans hfiber
    _ ≤ g * m * m := hsum_le

/-- Sliding-window cardinality bound for any `g`-difference-bounded set `A ⊆ [1, n]`. -/
private theorem card_le_sqrt_add_div (A : Finset ℤ) (g n m : ℕ) (hm : 1 ≤ m)
    (hA : A ⊆ Finset.Icc (1 : ℤ) n) (hrep : ∀ x : ℤ, x ≠ 0 → subRepCount A x ≤ g) :
    (A.card : ℝ) ≤ Real.sqrt ((g : ℝ) * (n + m)) + ((n : ℝ) + m) / m := by
  let I := Finset.Icc (2 - (m : ℤ)) n
  let c (k : ℤ) : ℕ := (A.filter fun a => k ≤ a ∧ a ≤ k + m - 1).card
  have hsum1 : ∑ k ∈ I, c k = m * A.card := sum_window_card A n m hm hA
  have hsum2 : ∑ k ∈ I, c k * (c k - 1) ≤ g * m * m := sum_window_pairs_le A g n m hm hA hrep
  have hsq_nat : ∑ k ∈ I, c k ^ 2 ≤ g * m * m + m * A.card := by
    have hsplit : ∑ k ∈ I, c k ^ 2 = ∑ k ∈ I, c k * (c k - 1) + ∑ k ∈ I, c k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      cases hck : c k with
      | zero => simp
      | succ t => simp [sq]; ring
    rw [hsplit, hsum1]
    exact Nat.add_le_add_right hsum2 _
  have hcardI : I.card ≤ n + m := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  have hcs : (∑ k ∈ I, (c k : ℝ)) ^ 2 ≤ (I.card : ℝ) * ∑ k ∈ I, (c k : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsum1R : ∑ k ∈ I, (c k : ℝ) = (m : ℝ) * A.card := by exact_mod_cast hsum1
  have hsum2R : ∑ k ∈ I, (c k : ℝ) ^ 2 ≤ (g : ℝ) * m * m + m * A.card := by exact_mod_cast hsq_nat
  have hcardIR : (I.card : ℝ) ≤ (n : ℝ) + m := by exact_mod_cast hcardI
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hquad : ((m : ℝ) * A.card) ^ 2 ≤
      ((n : ℝ) + m) * ((g : ℝ) * m * m + m * A.card) := by
    calc
      ((m : ℝ) * A.card) ^ 2 = (∑ k ∈ I, (c k : ℝ)) ^ 2 := by rw [hsum1R]
      _ ≤ (I.card : ℝ) * ∑ k ∈ I, (c k : ℝ) ^ 2 := hcs
      _ ≤ ((n : ℝ) + m) * ((g : ℝ) * m * m + m * A.card) :=
        mul_le_mul hcardIR hsum2R (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hdiv : (A.card : ℝ) ^ 2 ≤
      (g : ℝ) * (n + m) + ((n : ℝ) + m) / m * A.card := by
    have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
    have hmul : (A.card : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤
        ((g : ℝ) * (n + m) + ((n : ℝ) + m) / m * A.card) * (m : ℝ) ^ 2 := by
      have hlhs : (A.card : ℝ) ^ 2 * (m : ℝ) ^ 2 = ((m : ℝ) * A.card) ^ 2 := by ring
      have hrhs : ((g : ℝ) * (n + m) + ((n : ℝ) + m) / m * A.card) * (m : ℝ) ^ 2 =
          ((n : ℝ) + m) * ((g : ℝ) * m * m + m * A.card) := by
        field_simp [hm_pos.ne']
      rw [hlhs, hrhs]
      exact hquad
    exact le_of_mul_le_mul_right hmul hm2
  set B : ℝ := (g : ℝ) * (n + m)
  set C : ℝ := ((n : ℝ) + m) / m
  have hB : 0 ≤ B := by positivity
  have hC : 0 ≤ C := by positivity
  have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
  by_contra hgt
  push Not at hgt
  have h1 : Real.sqrt B < (A.card : ℝ) - C := by linarith
  have h2 : Real.sqrt B + C < (A.card : ℝ) := hgt
  nlinarith [Real.sqrt_nonneg B]

end GDifferenceBasesCompleteHelpers

@[expose] public section

open GDifferenceBasesCompleteHelpers in
/-- **Singer product construction of difference bases.** Let $g, q, v \in \mathbb{N}$ and
$m = q^2 + q + 1$. Let $a_0, \dots, a_q$ be integers in $\{1, \dots, m\}$ such that every
$r \in \{1, \dots, m - 1\}$ is congruent modulo $m$ to $a_i - a_j$ for exactly one ordered pair
$(i, j)$ with $i \ne j$ (a Singer difference set modulo $m$). Let $B$ be a finite set of
integers such that every $x \in \{1, \dots, v\}$ equals $b - b'$ for at least $g$ ordered pairs
$(b, b') \in B \times B$. Then, with $F = \{a_i + mb : 0 \le i \le q,\ b \in B\}$, every
$s \in \{1, \dots, mv\}$ equals $f - f'$ for at least $g$ ordered pairs $(f, f') \in F \times F$.

All $q + 1$ Singer elements are used; the paper prints $1 \le i \le q$, for which the statement
fails.

Source: Eric Schmutz and Michael Tait, *Cardinalities of g-Difference Sets*, INTEGERS 25
(2025), Article A77, Lemma 4 (`integers-2025-A77-lem-4`). -/
public theorem singer_product_diffBasis (g q v : ℕ) (a : Fin (q + 1) → ℤ)
    (ha : ∀ i, a i ∈ Finset.Icc (1 : ℤ) (q ^ 2 + q + 1))
    (hsinger : ∀ r ∈ Finset.Icc (1 : ℤ) (q ^ 2 + q),
      ∃! ij : Fin (q + 1) × Fin (q + 1),
        ij.1 ≠ ij.2 ∧ a ij.1 - a ij.2 ≡ r [ZMOD (q ^ 2 + q + 1 : ℤ)])
    (B : Finset ℤ) (hB : ∀ x ∈ Finset.Icc (1 : ℤ) v, g ≤ subRepCount B x) :
    ∀ s ∈ Finset.Icc (1 : ℤ) ((q ^ 2 + q + 1) * v),
      g ≤ subRepCount
        ((Finset.univ ×ˢ B).image fun ib : Fin (q + 1) × ℤ => a ib.1 + (q ^ 2 + q + 1) * ib.2) s
    := by
  intro s hs
  obtain ⟨hs1, hsmv⟩ := Finset.mem_Icc.mp hs
  set m : ℤ := (q : ℤ) ^ 2 + q + 1
  have hm_pos : 0 < m := by positivity
  have hv_pos : 1 ≤ (v : ℤ) := by nlinarith
  set r : ℤ := s % m
  have hr0 : 0 ≤ r := Int.emod_nonneg s hm_pos.ne'
  have hrm : r < m := Int.emod_lt_of_pos s hm_pos
  by_cases hr : r = 0
  · let t : ℤ := s / m
    have hst : s = (a 0 - a 0) + m * t := by
      have hdiv := Int.emod_add_mul_ediv s m
      rw [show s % m = 0 from hr, zero_add] at hdiv
      dsimp [t]
      omega
    have ht1 : 1 ≤ t := by nlinarith
    have htv : t ≤ v := by nlinarith
    have hBt : g ≤ subRepCount B t := hB t (Finset.mem_Icc.mpr ⟨ht1, htv⟩)
    rw [hst]
    exact hBt.trans (subRepCount_le_singer_image q a B 0 0 t)
  · have hr_mem : r ∈ Finset.Icc (1 : ℤ) ((q : ℤ) ^ 2 + q) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    obtain ⟨⟨i, j⟩, ⟨_, hmod⟩, _⟩ := hsinger r hr_mem
    have hmod_s : a i - a j ≡ s [ZMOD m] := hmod.trans (Int.mod_modEq s m)
    have hdvd : m ∣ s - (a i - a j) := (Int.modEq_iff_dvd.mp hmod_s)
    obtain ⟨t, ht⟩ := hdvd
    have hst : s = (a i - a j) + m * t := by omega
    obtain ⟨hai1, haim⟩ := Finset.mem_Icc.mp (ha i)
    obtain ⟨haj1, hajm⟩ := Finset.mem_Icc.mp (ha j)
    have ht0 : 0 ≤ t := by nlinarith
    have htv : t ≤ v := by nlinarith
    have hBt : g ≤ subRepCount B t := by
      rcases ht0.eq_or_lt with rfl | htpos
      · exact le_subRepCount_zero_of_one (hB 1 (Finset.mem_Icc.mpr ⟨le_rfl, hv_pos⟩))
      · exact hB t (Finset.mem_Icc.mpr ⟨by omega, htv⟩)
    rw [hst]
    exact hBt.trans (subRepCount_le_singer_image q a B i j t)

open GDifferenceBasesCompleteHelpers in
/-- **Upper bound for sets with bounded difference multiplicities.** For natural numbers $g$ and
$n$, let $\alpha_g(n)$ be the largest size of a set $A \subseteq \{1, \dots, n\}$ such that every
nonzero integer $x$ is the difference $a - a'$ of at most $g$ ordered pairs
$(a, a') \in A \times A$. If $g \ge 1$, then for every real $\varepsilon > 0$ we have
$\alpha_g(n) \le (1 + \varepsilon)\sqrt{gn}$ for all sufficiently large $n$; that is,
$\alpha_g(n) \le (1 + o(1))\sqrt{gn}$.

Source: Eric Schmutz and Michael Tait, *Cardinalities of g-Difference Sets*, INTEGERS 25
(2025), Article A77, Proposition 1 (`integers-2025-A77-prop-1`). -/
public theorem boundedDiffSetNumber_le_one_add_mul_sqrt (g : ℕ) (hg : 0 < g) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (boundedDiffSetNumber g n : ℝ) ≤ (1 + ε) * Real.sqrt (g * n) := by
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := by positivity
  set N0 : ℕ := max 1 (max ⌈1 / δ⌉₊ ⌈((1 / δ + 1) / δ) ^ 2⌉₊)
  filter_upwards [Filter.eventually_ge_atTop N0] with n hn
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hn_d1 : 1 / δ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  have hn_d2 : ((1 / δ + 1) / δ) ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  set m : ℕ := ⌈δ * n⌉₊
  have hm_ge : δ * n ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt : (m : ℝ) < δ * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm_ge
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h1_le_δn : 1 ≤ δ * n := by
    have := mul_le_mul_of_nonneg_left hn_d1 hδ.le
    rwa [mul_one_div_cancel hδ.ne'] at this
  have hnm_le : (n : ℝ) + m ≤ (1 + δ) ^ 2 * n := by
    have hsq : (1 + δ) ^ 2 = 1 + 2 * δ + δ ^ 2 := by ring
    nlinarith [sq_nonneg δ]
  have hsqrt_bound : Real.sqrt ((g : ℝ) * (n + m)) ≤ (1 + δ) * Real.sqrt ((g : ℝ) * n) := by
    have hmul : (g : ℝ) * (n + m) ≤ (1 + δ) ^ 2 * ((g : ℝ) * n) := by nlinarith
    calc
      Real.sqrt ((g : ℝ) * (n + m)) ≤ Real.sqrt ((1 + δ) ^ 2 * ((g : ℝ) * n)) :=
        Real.sqrt_le_sqrt hmul
      _ = Real.sqrt ((1 + δ) ^ 2) * Real.sqrt ((g : ℝ) * n) := Real.sqrt_mul (sq_nonneg _) _
      _ = (1 + δ) * Real.sqrt ((g : ℝ) * n) := by rw [Real.sqrt_sq (by linarith)]
  have hdiv_bound : ((n : ℝ) + m) / m ≤ 1 / δ + 1 := by
    rw [add_div, div_self hm_pos.ne']
    have : (n : ℝ) / m ≤ 1 / δ := by
      rw [div_le_div_iff₀ hm_pos hδ]
      linarith
    linarith
  have hconst_le : 1 / δ + 1 ≤ δ * Real.sqrt ((g : ℝ) * n) := by
    have h1 : (1 / δ + 1) / δ ≤ Real.sqrt n := by
      have hsq := Real.sqrt_le_sqrt hn_d2
      rwa [Real.sqrt_sq (by positivity)] at hsq
    have h2 : Real.sqrt n ≤ Real.sqrt ((g : ℝ) * n) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have h3 : (1 / δ + 1) / δ ≤ Real.sqrt ((g : ℝ) * n) := h1.trans h2
    exact (div_le_iff₀ hδ).mp h3 |>.trans_eq (mul_comm _ _)
  have hbound_all : ∀ k ∈ {k | ∃ A : Finset ℤ, A ⊆ Finset.Icc (1 : ℤ) n ∧ A.card = k ∧
      ∀ x : ℤ, x ≠ 0 → subRepCount A x ≤ g},
      (k : ℝ) ≤ (1 + ε) * Real.sqrt ((g : ℝ) * n) := by
    rintro k ⟨A, hA, rfl, hrep⟩
    have hcard := card_le_sqrt_add_div A g n m hm1 hA hrep
    have hε2 : 1 + ε = (1 + δ) + δ := by dsimp [δ]; ring
    rw [hε2, add_mul]
    linarith
  have hne : {k | ∃ A : Finset ℤ, A ⊆ Finset.Icc (1 : ℤ) n ∧ A.card = k ∧
      ∀ x : ℤ, x ≠ 0 → subRepCount A x ≤ g}.Nonempty :=
    ⟨0, ∅, by simp, by simp, by simp [subRepCount]⟩
  have hbdd : BddAbove {k | ∃ A : Finset ℤ, A ⊆ Finset.Icc (1 : ℤ) n ∧ A.card = k ∧
      ∀ x : ℤ, x ≠ 0 → subRepCount A x ≤ g} := by
    refine ⟨n, ?_⟩
    rintro k ⟨A, hA, rfl, -⟩
    simpa using Finset.card_le_card hA
  have hmem : boundedDiffSetNumber g n ∈ {k | ∃ A : Finset ℤ, A ⊆ Finset.Icc (1 : ℤ) n ∧
      A.card = k ∧ ∀ x : ℤ, x ≠ 0 → subRepCount A x ≤ g} :=
    Nat.sSup_mem hne hbdd
  exact hbound_all _ hmem

/-- **Asymptotics of the largest sets with bounded difference counts.** For a finite set $A$ of
integers and an integer $x$, write $r_{A-A}(x)$ for the number of ordered pairs
$(a, a') \in A \times A$ with $a - a' = x$. For every integer $g \ge 1$, let $\alpha_g(n)$ be the
largest size of a set $A$ of integers in the interval $[1, n]$ with $r_{A-A}(x) \le g$ for every
nonzero integer $x$. Then $\alpha_g(n) / \sqrt{gn} \to 1$ as $n \to \infty$, that is,
$\alpha_g(n) = (1 + o_g(1)) \sqrt{gn}$.

Source: Eric Schmutz and Michael Tait, *Cardinalities of g-Difference Sets*, INTEGERS 25
(2025), Article A77, Theorem 3 (`integers-2025-A77-thm-3`). -/
public theorem tendsto_boundedDiffSetNumber_div_sqrt (g : ℕ) (hg : 0 < g) :
    Tendsto (fun n : ℕ => (boundedDiffSetNumber g n : ℝ) / Real.sqrt (g * n)) atTop (𝓝 1) := by
  obtain ⟨A, hA, hAtend⟩ := exists_boundedDiffSet_card_div_sqrt_tendsto g hg
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro c hc
    filter_upwards [hAtend.eventually (lt_mem_nhds hc), Filter.eventually_gt_atTop 0] with n hn hn0
    have hbdd : BddAbove {k | ∃ B : Finset ℤ, B ⊆ Finset.Icc (1 : ℤ) n ∧ B.card = k ∧
        ∀ x : ℤ, x ≠ 0 → subRepCount B x ≤ g} := by
      refine ⟨n, ?_⟩
      rintro k ⟨B, hB, rfl, -⟩
      simpa using Finset.card_le_card hB
    have hle : (A n).card ≤ boundedDiffSetNumber g n :=
      le_csSup hbdd ⟨A n, (hA n).1, rfl, (hA n).2⟩
    have hleR : ((A n).card : ℝ) / Real.sqrt (g * n) ≤
        (boundedDiffSetNumber g n : ℝ) / Real.sqrt (g * n) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hle) (Real.sqrt_nonneg _)
    exact hn.trans_le hleR
  · intro c hc
    let ε : ℝ := (c - 1) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [boundedDiffSetNumber_le_one_add_mul_sqrt g hg ε hε,
      Filter.eventually_gt_atTop 0] with n hn hn0
    have hsqrt_pos : 0 < Real.sqrt ((g : ℝ) * n) := by positivity
    have hdiv : (boundedDiffSetNumber g n : ℝ) / Real.sqrt (g * n) ≤ 1 + ε :=
      (div_le_iff₀ hsqrt_pos).mpr hn
    dsimp [ε] at hdiv
    linarith

end

end MetaMathlibExt
