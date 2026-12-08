/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Centralizers of relatively convex subgroups (Kourovka Notebook Problem 1.43)

Kourovka Notebook, Archive of Solved Problems, Problem 1.43 (A. I. Kokorin): is the centralizer of a
relatively convex subgroup relatively convex?

Resolved negatively (Kokorin and Kopytov, 1968): we construct an explicit orderable group
`G = (ℤ →₀ ℚ) ⋊ ((ℤ →₀ ℤ) ⋊ ℤ)` in which the normal subgroup `H = ℤ →₀ ℚ` is convex for a
bi-invariant lexicographic order, while `C_G(H)` contains a generalized torsion relation
`g * (x * g * x⁻¹) ∈ C_G(H)` with `g ∉ C_G(H)`, obstructing convexity in any bi-invariant order.
-/

module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import MathlibExt.GroupTheory.Orderability

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.GroupTheory.CentralizerRelativelyConvexKourovka1Problem43Wanted

export MathlibExt.GroupTheory
  (IsBiInvariantOrder IsOrderable IsRelativelyConvex)

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.43 (A. I.
Kokorin). UnsolvedMath record UM-00700038 (`KOU-1.43`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

"Orderable" is the Kokorin-Kopytov sense of the problem list (fully ordered): `G` admits a linear
order invariant under multiplication on both sides (`IsOrderable`). A subgroup is relatively convex
(Kourovka Archive 1.41) if it is convex for some such order of `G`; for a subgroup, convexity is the
condition `1 ≤ g ≤ h`, `h ∈ H` implies `g ∈ H`. The centralizer is taken in `G`.
-/

/-- Kourovka 1.43 (A. I. Kokorin): the centralizer in `G` of a relatively convex subgroup `H` of an
orderable group `G` is relatively convex in `G`. -/
def centralizerOfRelativelyConvexIsRelativelyConvex : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G), IsRelativelyConvex H →
    IsRelativelyConvex (Subgroup.centralizer (H : Set G))

noncomputable section Counterexample

private def signInt (n : ℤ) : ℤ :=
  if n % 2 = 0 then 1 else -1

private lemma signInt_add (n k : ℤ) : signInt (n + k) = signInt n * signInt k := by
  unfold signInt
  split_ifs <;> omega

private lemma signInt_sub (n k : ℤ) : signInt (n - k) = signInt n * signInt k := by
  unfold signInt
  split_ifs <;> omega

private def shift {α : Type} [AddCommGroup α] (k : ℤ) (f : ℤ →₀ α) : ℤ →₀ α :=
  Finsupp.equivMapDomain (Equiv.addRight k) f

private lemma shift_apply {α : Type} [AddCommGroup α] (k : ℤ) (f : ℤ →₀ α) (n : ℤ) :
    shift k f n = f (n - k) := by
  simp [shift, Finsupp.equivMapDomain_apply, sub_eq_add_neg]

private lemma shift_zero_left {α : Type} [AddCommGroup α] (f : ℤ →₀ α) :
    shift 0 f = f := by
  ext n
  simp [shift_apply]

private lemma shift_add_left {α : Type} [AddCommGroup α] (k₁ k₂ : ℤ) (f : ℤ →₀ α) :
    shift (k₁ + k₂) f = shift k₁ (shift k₂ f) := by
  ext n
  simp [shift_apply, sub_add_eq_sub_sub]

private lemma shift_zero {α : Type} [AddCommGroup α] (k : ℤ) :
    shift k (0 : ℤ →₀ α) = 0 := by
  ext n
  simp [shift_apply]

private lemma shift_add {α : Type} [AddCommGroup α] (k : ℤ) (f g : ℤ →₀ α) :
    shift k (f + g) = shift k f + shift k g := by
  ext n
  simp [shift_apply]

private lemma shift_neg {α : Type} [AddCommGroup α] (k : ℤ) (f : ℤ →₀ α) :
    shift k (-f) = -shift k f := by
  ext n
  simp [shift_apply]

private lemma shift_single {α : Type} [AddCommGroup α] (k n : ℤ) (a : α) :
    shift k (Finsupp.single n a) = Finsupp.single (n + k) a := by
  ext m
  simp only [shift_apply, Finsupp.single_apply]
  have hiff : n = m - k ↔ n + k = m := by omega
  simp [hiff]

private def altSum (b : ℤ →₀ ℤ) : ℤ :=
  b.sum fun n v => signInt n * v

private lemma altSum_zero : altSum 0 = 0 := by
  simp [altSum]

private lemma altSum_add (b₁ b₂ : ℤ →₀ ℤ) : altSum (b₁ + b₂) = altSum b₁ + altSum b₂ := by
  unfold altSum
  exact Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)

private lemma altSum_single (n v : ℤ) : altSum (Finsupp.single n v) = signInt n * v := by
  unfold altSum
  exact Finsupp.sum_single_index (mul_zero _)

private lemma altSum_shift (k : ℤ) (b : ℤ →₀ ℤ) :
    altSum (shift k b) = signInt k * altSum b := by
  refine Finsupp.induction_linear b ?_ ?_ ?_
  · simp [shift_zero, altSum_zero]
  · intro f g hf hg
    rw [shift_add, altSum_add, altSum_add, hf, hg, mul_add]
  · intro n v
    rw [shift_single, altSum_single, altSum_single, signInt_add]
    ring

private def actH (b : ℤ →₀ ℤ) (k : ℤ) (h : ℤ →₀ ℚ) : ℤ →₀ ℚ :=
  Finsupp.onFinset (shift k h).support
    (fun n => (2 : ℚ) ^ (signInt n * altSum b) * shift k h n)
    (by
      intro n hn
      simp only [Finsupp.mem_support_iff, ne_eq]
      intro h0
      exact hn (by simp [h0]))

private lemma actH_apply (b : ℤ →₀ ℤ) (k : ℤ) (h : ℤ →₀ ℚ) (n : ℤ) :
    actH b k h n = (2 : ℚ) ^ (signInt n * altSum b) * h (n - k) := by
  simp [actH, shift_apply]

private lemma actH_one (h : ℤ →₀ ℚ) : actH 0 0 h = h := by
  ext n
  simp [actH_apply, altSum_zero]

private lemma actH_mul (b₁ b₂ : ℤ →₀ ℤ) (k₁ k₂ : ℤ) (h : ℤ →₀ ℚ) :
    actH (b₁ + shift k₁ b₂) (k₁ + k₂) h = actH b₁ k₁ (actH b₂ k₂ h) := by
  ext n
  rw [actH_apply, actH_apply, actH_apply, altSum_add, altSum_shift, signInt_sub,
    ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), sub_add_eq_sub_sub]
  congr 2
  ring

private lemma actH_zero (b : ℤ →₀ ℤ) (k : ℤ) : actH b k 0 = 0 := by
  ext n
  simp [actH_apply]

private lemma actH_add (b : ℤ →₀ ℤ) (k : ℤ) (h₁ h₂ : ℤ →₀ ℚ) :
    actH b k (h₁ + h₂) = actH b k h₁ + actH b k h₂ := by
  ext n
  simp [actH_apply, mul_add]

private lemma actH_neg (b : ℤ →₀ ℤ) (k : ℤ) (h : ℤ →₀ ℚ) :
    actH b k (-h) = -actH b k h := by
  ext n
  simp [actH_apply]

@[ext]
private structure KKGroup where
  h : ℤ →₀ ℚ
  b : ℤ →₀ ℤ
  k : ℤ

private instance : Group KKGroup where
  mul x y := ⟨x.h + actH x.b x.k y.h, x.b + shift x.k y.b, x.k + y.k⟩
  one := ⟨0, 0, 0⟩
  inv x := ⟨-actH (-shift (-x.k) x.b) (-x.k) x.h, -shift (-x.k) x.b, -x.k⟩
  mul_assoc x y z := by
    apply KKGroup.ext
    · change x.h + actH x.b x.k y.h + actH (x.b + shift x.k y.b) (x.k + y.k) z.h =
        x.h + actH x.b x.k (y.h + actH y.b y.k z.h)
      rw [actH_add, actH_mul, add_assoc]
    · change x.b + shift x.k y.b + shift (x.k + y.k) z.b =
        x.b + shift x.k (y.b + shift y.k z.b)
      rw [shift_add, shift_add_left, add_assoc]
    · exact add_assoc x.k y.k z.k
  one_mul x := by
    apply KKGroup.ext
    · change 0 + actH 0 0 x.h = x.h
      rw [zero_add, actH_one]
    · change 0 + shift 0 x.b = x.b
      rw [zero_add, shift_zero_left]
    · exact zero_add x.k
  mul_one x := by
    apply KKGroup.ext
    · change x.h + actH x.b x.k 0 = x.h
      rw [actH_zero, add_zero]
    · change x.b + shift x.k 0 = x.b
      rw [shift_zero, add_zero]
    · exact add_zero x.k
  inv_mul_cancel x := by
    apply KKGroup.ext
    · change -actH (-shift (-x.k) x.b) (-x.k) x.h +
        actH (-shift (-x.k) x.b) (-x.k) x.h = 0
      exact neg_add_cancel _
    · change -shift (-x.k) x.b + shift (-x.k) x.b = 0
      exact neg_add_cancel _
    · exact neg_add_cancel x.k

private lemma kk_mul_h (x y : KKGroup) : (x * y).h = x.h + actH x.b x.k y.h := rfl
private lemma kk_mul_b (x y : KKGroup) : (x * y).b = x.b + shift x.k y.b := rfl
private lemma kk_mul_k (x y : KKGroup) : (x * y).k = x.k + y.k := rfl
private lemma kk_one_h : (1 : KKGroup).h = 0 := rfl
private lemma kk_one_b : (1 : KKGroup).b = 0 := rfl
private lemma kk_one_k : (1 : KKGroup).k = 0 := rfl
private lemma kk_inv_h (x : KKGroup) :
    (x⁻¹).h = -actH (-shift (-x.k) x.b) (-x.k) x.h := rfl
private lemma kk_inv_b (x : KKGroup) : (x⁻¹).b = -shift (-x.k) x.b := rfl
private lemma kk_inv_k (x : KKGroup) : (x⁻¹).k = -x.k := rfl

/-- Positive cone on `ℤ →₀ α` ordered lexicographically by largest nonzero coordinate. -/
private def finsuppPos {α : Type} [AddCommGroup α] [LinearOrder α] (f : ℤ →₀ α) : Prop :=
  ∃ h : f.support.Nonempty, 0 < f (f.support.max' h)

private lemma finsuppPos_ne_zero {α : Type} [AddCommGroup α] [LinearOrder α]
    {f : ℤ →₀ α} (hf : finsuppPos f) : f ≠ 0 := by
  rcases hf with ⟨h, _⟩
  intro h0
  simp [h0] at h

private lemma not_finsuppPos_zero {α : Type} [AddCommGroup α] [LinearOrder α] :
    ¬ finsuppPos (0 : ℤ →₀ α) :=
  fun h => finsuppPos_ne_zero h rfl

private lemma finsuppPos_trichotomy {α : Type} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] (f : ℤ →₀ α) :
    f = 0 ∨ finsuppPos f ∨ finsuppPos (-f) := by
  by_cases h0 : f = 0
  · exact Or.inl h0
  · have hne : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr h0
    have hmem : f.support.max' hne ∈ f.support := Finset.max'_mem _ hne
    have hval : f (f.support.max' hne) ≠ 0 := Finsupp.mem_support_iff.mp hmem
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · right; right
      have hne' : (-f).support.Nonempty := by simpa [Finsupp.support_neg] using hne
      refine ⟨hne', ?_⟩
      have hmax : (-f).support.max' hne' = f.support.max' hne := by simp [Finsupp.support_neg]
      rw [hmax, Finsupp.neg_apply, neg_pos]
      exact hlt
    · exact Or.inr (Or.inl ⟨hne, hgt⟩)

private lemma not_finsuppPos_and_neg {α : Type} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] (f : ℤ →₀ α) :
    ¬ (finsuppPos f ∧ finsuppPos (-f)) := by
  rintro ⟨⟨h1, hp1⟩, ⟨h2, hp2⟩⟩
  have hmax : (-f).support.max' h2 = f.support.max' h1 := by simp [Finsupp.support_neg]
  rw [hmax, Finsupp.neg_apply, neg_pos] at hp2
  exact lt_asymm hp1 hp2

private lemma finsuppPos_of_max {α : Type} [AddCommGroup α] [LinearOrder α]
    {f : ℤ →₀ α} {m : ℤ} (hm : 0 < f m) (hgt : ∀ n, m < n → f n = 0) :
    finsuppPos f := by
  have hmem : m ∈ f.support := Finsupp.mem_support_iff.mpr (ne_of_gt hm)
  have hne : f.support.Nonempty := ⟨m, hmem⟩
  have hmax : f.support.max' hne = m := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun n hn => ?_
      by_contra hlt
      exact Finsupp.mem_support_iff.mp hn (hgt n (lt_of_not_ge hlt))
    · exact Finset.le_max' _ _ hmem
  exact ⟨hne, hmax ▸ hm⟩

private lemma finsuppPos_add {α : Type} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] {f g : ℤ →₀ α}
    (hf : finsuppPos f) (hg : finsuppPos g) : finsuppPos (f + g) := by
  rcases hf with ⟨h1, hp1⟩
  rcases hg with ⟨h2, hp2⟩
  set m₁ := f.support.max' h1
  set m₂ := g.support.max' h2
  have hzero1 : ∀ n, m₁ < n → f n = 0 := fun n hn => by
    by_contra hne
    exact not_lt_of_ge (Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hne)) hn
  have hzero2 : ∀ n, m₂ < n → g n = 0 := fun n hn => by
    by_contra hne
    exact not_lt_of_ge (Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hne)) hn
  rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
  · refine finsuppPos_of_max (m := m₂) ?_ ?_
    · rw [Finsupp.add_apply, hzero1 m₂ hlt, zero_add]; exact hp2
    · intro n hn
      rw [Finsupp.add_apply, hzero1 n (lt_trans hlt hn), hzero2 n hn, add_zero]
  · refine finsuppPos_of_max (m := m₁) ?_ ?_
    · rw [Finsupp.add_apply, heq]; exact add_pos (heq ▸ hp1) hp2
    · intro n hn
      rw [Finsupp.add_apply, hzero1 n hn, hzero2 n (heq ▸ hn), add_zero]
  · refine finsuppPos_of_max (m := m₁) ?_ ?_
    · rw [Finsupp.add_apply, hzero2 m₁ hgt, add_zero]; exact hp1
    · intro n hn
      rw [Finsupp.add_apply, hzero1 n hn, hzero2 n (lt_trans hgt hn), add_zero]

private lemma finsuppPos_shift {α : Type} [AddCommGroup α] [LinearOrder α]
    (k : ℤ) {f : ℤ →₀ α} (hf : finsuppPos f) : finsuppPos (shift k f) := by
  rcases hf with ⟨h1, hp1⟩
  set m := f.support.max' h1
  refine finsuppPos_of_max (m := m + k) ?_ ?_
  · rw [shift_apply, add_sub_cancel_right]; exact hp1
  · intro n hn
    rw [shift_apply]
    by_contra hne
    have hle : n - k ≤ m := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hne)
    omega

private lemma finsuppPos_actH (b : ℤ →₀ ℤ) (k : ℤ) {h : ℤ →₀ ℚ}
    (hh : finsuppPos h) : finsuppPos (actH b k h) := by
  rcases hh with ⟨h1, hp1⟩
  set m := h.support.max' h1
  refine finsuppPos_of_max (m := m + k) ?_ ?_
  · rw [actH_apply, add_sub_cancel_right]
    exact mul_pos (zpow_pos (by norm_num : (0 : ℚ) < 2) _) hp1
  · intro n hn
    rw [actH_apply]
    have h0 : h (n - k) = 0 := by
      by_contra hne
      have hle : n - k ≤ m := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hne)
      omega
    simp [h0]

/-- Positive cone for the lexicographic bi-invariant order on `KKGroup`. -/
private def kkPos (x : KKGroup) : Prop :=
  0 < x.k ∨ (x.k = 0 ∧ finsuppPos x.b) ∨ (x.k = 0 ∧ x.b = 0 ∧ finsuppPos x.h)

private lemma not_kkPos_one : ¬ kkPos 1 := by
  rintro (hk | ⟨_, hb⟩ | ⟨_, _, hh⟩)
  · exact lt_irrefl _ hk
  · exact not_finsuppPos_zero hb
  · exact not_finsuppPos_zero hh

private lemma kkPos_trichotomy (x : KKGroup) : x = 1 ∨ kkPos x ∨ kkPos x⁻¹ := by
  rcases lt_trichotomy 0 x.k with hpos | hzero | hneg
  · exact Or.inr (Or.inl (Or.inl hpos))
  · have hk : x.k = 0 := hzero.symm
    rcases finsuppPos_trichotomy x.b with hb0 | hbpos | hbneg
    · rcases finsuppPos_trichotomy x.h with hh0 | hhpos | hhneg
      · left; ext <;> simp [hk, hb0, hh0, kk_one_h, kk_one_b, kk_one_k]
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨hk, hb0, hhpos⟩)))
      · right; right; right; right
        refine ⟨by simp [kk_inv_k, hk], by simp [kk_inv_b, hk, hb0, shift_zero], ?_⟩
        have hinv : x⁻¹.h = -x.h := by
          change -actH (-shift (-x.k) x.b) (-x.k) x.h = -x.h
          simp [hk, hb0, shift_zero, actH_one]
        rw [hinv]
        exact hhneg
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hk, hbpos⟩)))
    · right; right; right; left
      refine ⟨by simp [kk_inv_k, hk], ?_⟩
      simp [kk_inv_b, hk, shift_zero_left, hbneg]
  · right; right; left
    rw [kk_inv_k]
    linarith

private lemma not_kkPos_and_inv (x : KKGroup) : ¬ (kkPos x ∧ kkPos x⁻¹) := by
  rintro ⟨hx, hxi⟩
  rcases hx with hk | ⟨hk, hb⟩ | ⟨hk, hb, hh⟩
  · rcases hxi with hki | ⟨hki, _⟩ | ⟨hki, _, _⟩
    · rw [kk_inv_k] at hki; linarith
    · rw [kk_inv_k] at hki; linarith
    · rw [kk_inv_k] at hki; linarith
  · rcases hxi with hki | ⟨_, hbi⟩ | ⟨_, hbi, _⟩
    · rw [kk_inv_k, hk] at hki; linarith
    · rw [kk_inv_b, hk, neg_zero, shift_zero_left] at hbi
      exact not_finsuppPos_and_neg x.b ⟨hb, hbi⟩
    · rw [kk_inv_b, hk, neg_zero, shift_zero_left, neg_eq_zero] at hbi
      exact finsuppPos_ne_zero hb hbi
  · rcases hxi with hki | ⟨_, hbi⟩ | ⟨_, _, hhi⟩
    · rw [kk_inv_k, hk] at hki; linarith
    · rw [kk_inv_b, hk, hb, shift_zero, neg_zero] at hbi
      exact not_finsuppPos_zero hbi
    · have hinv : x⁻¹.h = -x.h := by
        change -actH (-shift (-x.k) x.b) (-x.k) x.h = -x.h
        simp [hk, hb, shift_zero, actH_one]
      rw [hinv] at hhi
      exact not_finsuppPos_and_neg x.h ⟨hh, hhi⟩

private lemma kkPos_mul {x y : KKGroup} (hx : kkPos x) (hy : kkPos y) : kkPos (x * y) := by
  rcases hx with hxk | ⟨hxk, hxb⟩ | ⟨hxk, hxb, hxh⟩
  · left; rw [kk_mul_k]
    rcases hy with hyk | ⟨hyk, _⟩ | ⟨hyk, _, _⟩ <;> linarith
  · rcases hy with hyk | ⟨hyk, hyb⟩ | ⟨hyk, hyb, _⟩
    · left; rw [kk_mul_k]; linarith
    · right; left
      refine ⟨by rw [kk_mul_k, hxk, hyk]; ring, ?_⟩
      rw [kk_mul_b, hxk, shift_zero_left]
      exact finsuppPos_add hxb hyb
    · right; left
      refine ⟨by rw [kk_mul_k, hxk, hyk]; ring, ?_⟩
      rw [kk_mul_b, hxk, hyb, shift_zero, add_zero]
      exact hxb
  · rcases hy with hyk | ⟨hyk, hyb⟩ | ⟨hyk, hyb, hyh⟩
    · left; rw [kk_mul_k]; linarith
    · right; left
      refine ⟨by rw [kk_mul_k, hxk, hyk]; ring, ?_⟩
      rw [kk_mul_b, hxk, hxb, zero_add, shift_zero_left]
      exact hyb
    · right; right
      refine ⟨by rw [kk_mul_k, hxk, hyk]; ring,
        by rw [kk_mul_b, hxk, hxb, hyb, shift_zero, add_zero], ?_⟩
      rw [kk_mul_h, hxk, hxb, actH_one]
      exact finsuppPos_add hxh hyh

private lemma kkPos_conj (x : KKGroup) {y : KKGroup} (hy : kkPos y) :
    kkPos (x * y * x⁻¹) := by
  have hk_conj : (x * y * x⁻¹).k = y.k := by
    rw [kk_mul_k, kk_mul_k, kk_inv_k]; ring
  rcases hy with hyk | ⟨hyk, hyb⟩ | ⟨hyk, hyb, hyh⟩
  · left; rw [hk_conj]; exact hyk
  · right; left
    refine ⟨by rw [hk_conj, hyk], ?_⟩
    have hb_conj : (x * y * x⁻¹).b = shift x.k y.b := by
      rw [kk_mul_b, kk_mul_b, kk_mul_k, hyk, add_zero, kk_inv_b, shift_neg,
        ← shift_add_left, add_neg_cancel, shift_zero_left]
      abel
    rw [hb_conj]
    exact finsuppPos_shift x.k hyb
  · right; right
    have hb_conj : (x * y * x⁻¹).b = 0 := by
      rw [kk_mul_b, kk_mul_b, kk_mul_k, hyk, add_zero, hyb, shift_zero, add_zero,
        kk_inv_b, shift_neg, ← shift_add_left, add_neg_cancel, shift_zero_left, add_neg_cancel]
    refine ⟨by rw [hk_conj, hyk], hb_conj, ?_⟩
    have hh_conj : (x * y * x⁻¹).h = actH x.b x.k y.h := by
      have h1 : x * y = ⟨x.h + actH x.b x.k y.h, x.b, x.k⟩ := by
        ext <;> simp [kk_mul_h, kk_mul_b, kk_mul_k, hyk, hyb, shift_zero]
      have h2 : actH x.b x.k (x⁻¹.h) = -x.h := by
        have hmul : (x * x⁻¹).h = 0 := by rw [mul_inv_cancel]; rfl
        rw [kk_mul_h] at hmul
        exact eq_neg_of_add_eq_zero_right hmul
      rw [h1, kk_mul_h, h2, add_comm x.h, add_assoc, add_neg_cancel, add_zero]
    rw [hh_conj]
    exact finsuppPos_actH x.b x.k hyh

private def kkLE (x y : KKGroup) : Prop :=
  x = y ∨ kkPos (x⁻¹ * y)

private lemma kkLE_refl (x : KKGroup) : kkLE x x :=
  Or.inl rfl

private lemma kkLE_trans {x y z : KKGroup} (hxy : kkLE x y) (hyz : kkLE y z) :
    kkLE x z := by
  rcases hxy with rfl | hxy
  · exact hyz
  · rcases hyz with rfl | hyz
    · exact Or.inr hxy
    · right
      have hprod : (x⁻¹ * y) * (y⁻¹ * z) = x⁻¹ * z := by group
      rw [← hprod]
      exact kkPos_mul hxy hyz

private lemma kkLE_antisymm {x y : KKGroup} (hxy : kkLE x y) (hyx : kkLE y x) :
    x = y := by
  rcases hxy with rfl | hxy
  · rfl
  · rcases hyx with rfl | hyx
    · rfl
    · exfalso
      have hinv : (x⁻¹ * y)⁻¹ = y⁻¹ * x := by group
      exact not_kkPos_and_inv (x⁻¹ * y) ⟨hxy, hinv ▸ hyx⟩

private lemma kkLE_total (x y : KKGroup) : kkLE x y ∨ kkLE y x := by
  rcases kkPos_trichotomy (x⁻¹ * y) with h1 | hpos | hneg
  · left; left
    exact eq_of_inv_mul_eq_one h1
  · exact Or.inl (Or.inr hpos)
  · right; right
    have hinv : (x⁻¹ * y)⁻¹ = y⁻¹ * x := by group
    exact hinv ▸ hneg

@[instance_reducible]
private def kkLinearOrder : LinearOrder KKGroup :=
  letI : PartialOrder KKGroup :=
    { le := kkLE
      le_refl := kkLE_refl
      le_trans := fun _ _ _ => kkLE_trans
      le_antisymm := fun _ _ => kkLE_antisymm }
  { le := kkLE
    le_refl := kkLE_refl
    le_trans := fun _ _ _ => kkLE_trans
    le_antisymm := fun _ _ => kkLE_antisymm
    le_total := kkLE_total
    toDecidableLE := Classical.decRel kkLE }

private lemma isBiInvariantOrder_kkLinearOrder : IsBiInvariantOrder kkLinearOrder := by
  intro a b hab c
  constructor
  · rcases hab with rfl | hpos
    · exact Or.inl rfl
    · right
      have h : (c * a)⁻¹ * (c * b) = a⁻¹ * b := by group
      rw [h]; exact hpos
  · rcases hab with rfl | hpos
    · exact Or.inl rfl
    · right
      have h : (a * c)⁻¹ * (b * c) = c⁻¹ * (a⁻¹ * b) * (c⁻¹)⁻¹ := by group
      rw [h]; exact kkPos_conj c⁻¹ hpos

private def Hsub : Subgroup KKGroup where
  carrier := {x : KKGroup | x.b = 0 ∧ x.k = 0}
  mul_mem' {x y} hx hy := by
    refine ⟨?_, ?_⟩
    · rw [kk_mul_b, hx.1, hy.1, shift_zero, add_zero]
    · rw [kk_mul_k, hx.2, hy.2, add_zero]
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' {x} hx := by
    refine ⟨?_, ?_⟩
    · rw [kk_inv_b, hx.1, shift_zero, neg_zero]
    · rw [kk_inv_k, hx.2, neg_zero]

private lemma isRelativelyConvex_Hsub : IsRelativelyConvex Hsub := by
  refine IsRelativelyConvex.intro kkLinearOrder isBiInvariantOrder_kkLinearOrder ?_
  intro h hh g h1g hgh
  have h1g' : g = 1 ∨ kkPos g := by
    rcases h1g with h0 | hpos
    · exact Or.inl h0.symm
    · exact Or.inr (by simpa using hpos)
  have hgk_nonneg : 0 ≤ g.k := by
    rcases h1g' with rfl | (hk | ⟨hk, _⟩ | ⟨hk, _, _⟩)
    · exact le_refl 0
    · omega
    · omega
    · omega
  have hgk_nonpos : g.k ≤ 0 := by
    rcases hgh with rfl | (hk | ⟨hk, _⟩ | ⟨hk, _, _⟩)
    · rw [hh.2]
    · rw [kk_mul_k, kk_inv_k, hh.2] at hk; omega
    · rw [kk_mul_k, kk_inv_k, hh.2] at hk; omega
    · rw [kk_mul_k, kk_inv_k, hh.2] at hk; omega
  have hgk : g.k = 0 := le_antisymm hgk_nonpos hgk_nonneg
  have hgb1 : g.b = 0 ∨ finsuppPos g.b := by
    rcases h1g' with rfl | (hk | ⟨_, hb⟩ | ⟨_, hb, _⟩)
    · exact Or.inl rfl
    · omega
    · exact Or.inr hb
    · exact Or.inl hb
  have hgb2 : g.b = 0 ∨ finsuppPos (-g.b) := by
    rcases hgh with rfl | (hk | ⟨_, hb⟩ | ⟨_, hb, _⟩)
    · exact Or.inl hh.1
    · rw [kk_mul_k, kk_inv_k, hgk, hh.2] at hk; omega
    · rw [kk_mul_b, kk_inv_b, kk_inv_k, hgk, hh.1, neg_zero, shift_zero_left,
        shift_zero, add_zero] at hb
      exact Or.inr hb
    · rw [kk_mul_b, kk_inv_b, kk_inv_k, hgk, hh.1, neg_zero, shift_zero_left,
        shift_zero, add_zero, neg_eq_zero] at hb
      exact Or.inl hb
  have hgb : g.b = 0 := by
    rcases hgb1 with h0 | hp1
    · exact h0
    · rcases hgb2 with h0 | hp2
      · exact h0
      · exact False.elim (not_finsuppPos_and_neg g.b ⟨hp1, hp2⟩)
  exact ⟨hgb, hgk⟩

private lemma not_isRelativelyConvex_of_mul_conj_mem {G : Type*} [Group G] {C : Subgroup G}
    {g x : G} (hg : g ∉ C) (hmem : g * (x * g * x⁻¹) ∈ C) :
    ¬ IsRelativelyConvex C := by
  intro hC
  refine hC.elim fun o ho hconv => ?_
  rcases o.le_total 1 g with h1g | hg1
  · have hconj : o.le 1 (x * g * x⁻¹) := by
      have h1 : o.le (x * 1 * x⁻¹) (x * g * x⁻¹) :=
        ho.mul_le_mul_right (ho.mul_le_mul_left h1g x) x⁻¹
      simpa using h1
    have hgle : o.le g (g * (x * g * x⁻¹)) := by
      simpa using ho.mul_le_mul_left hconj g
    exact hg (hconv _ hmem g h1g hgle)
  · have h1gi : o.le 1 g⁻¹ := by
      simpa using ho.mul_le_mul_right hg1 g⁻¹
    have hconj : o.le 1 (x * g⁻¹ * x⁻¹) := by
      have h1 : o.le (x * 1 * x⁻¹) (x * g⁻¹ * x⁻¹) :=
        ho.mul_le_mul_right (ho.mul_le_mul_left h1gi x) x⁻¹
      simpa using h1
    have hgle : o.le g⁻¹ ((x * g⁻¹ * x⁻¹) * g⁻¹) := by
      simpa using ho.mul_le_mul_right hconj g⁻¹
    have hinv_eq : (x * g⁻¹ * x⁻¹) * g⁻¹ = (g * (x * g * x⁻¹))⁻¹ := by group
    rw [hinv_eq] at hgle
    have hgi_mem : g⁻¹ ∈ C := hconv _ (C.inv_mem hmem) g⁻¹ h1gi hgle
    exact hg (by simpa using C.inv_mem hgi_mem)

private def gElem : KKGroup := ⟨0, Finsupp.single 0 1, 0⟩
private def xElem : KKGroup := ⟨0, 0, 1⟩

private lemma gElem_not_mem_centralizer :
    gElem ∉ Subgroup.centralizer (Hsub : Set KKGroup) := by
  intro hmem
  have hh0 : (⟨Finsupp.single 0 1, 0, 0⟩ : KKGroup) ∈ (Hsub : Set KKGroup) := ⟨rfl, rfl⟩
  have hcomm := hmem ⟨Finsupp.single 0 1, 0, 0⟩ hh0
  have hval := congrArg (fun z : KKGroup => z.h 0) hcomm
  simp [gElem, kk_mul_h, actH_apply, altSum_single, signInt] at hval

private lemma gElem_mul_conj_mem_centralizer :
    gElem * (xElem * gElem * xElem⁻¹) ∈ Subgroup.centralizer (Hsub : Set KKGroup) := by
  have hprod :
      gElem * (xElem * gElem * xElem⁻¹) =
        ⟨0, Finsupp.single 0 1 + Finsupp.single 1 1, 0⟩ := by
    ext n
    · simp [gElem, xElem, kk_mul_h, kk_inv_h, actH_zero]
    · simp [gElem, xElem, kk_mul_b, kk_mul_k, kk_inv_b, shift_zero, shift_single]
    · simp [gElem, xElem, kk_mul_k, kk_inv_k]
  have halt : altSum (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 := by
    rw [altSum_add, altSum_single, altSum_single]
    norm_num [signInt]
  intro y hy
  rw [hprod]
  rcases hy with ⟨hyb, hyk⟩
  ext n
  · simp [kk_mul_h, actH_apply, halt]
  · simp [kk_mul_b, hyb, hyk, shift_zero, shift_zero_left]
  · simp [kk_mul_k, hyk]

end Counterexample

/--
Resolved false: the Kourovka Archive answers 1.43 "Not always", citing Kokorin and Kopytov (1968):
the centralizer of a relatively convex subgroup need not be relatively convex. Source: E. I. Khukhro
and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.43 (A. I. Kokorin); resolution: A.
I. Kokorin and V. M. Kopytov, Siberian Math. J. 9 (1968), 622-626, Kourovka Archive, Problem 1.43
(Not always).
-/
public theorem centralizerOfRelativelyConvexIsRelativelyConvex_refuted :
    ¬ centralizerOfRelativelyConvexIsRelativelyConvex := by
  intro h
  exact not_isRelativelyConvex_of_mul_conj_mem
    gElem_not_mem_centralizer gElem_mul_conj_mem_centralizer
    (h KKGroup Hsub isRelativelyConvex_Hsub)

end MathlibExt.GroupTheory.CentralizerRelativelyConvexKourovka1Problem43Wanted
