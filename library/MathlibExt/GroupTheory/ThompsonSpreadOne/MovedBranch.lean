/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ThompsonSpreadOne.Faithful
import MathlibExt.GroupTheory.HigmanInfiniteSimple.Codes
import Mathlib.Tactic.Linarith

/-!
# The first moved branch of an ordered tree pair

Before the first unequal pair of leaves, the two lists describe identical intervals. The next
leaves thus have the same left endpoint, so the longer address extends the shorter one by zeros.
This gives a nontrivial one-sided dilation without a choice of a real orbit.
-/

@[expose] public section
namespace ThompsonSpreadOne

open ThompsonV ThompsonV.Cantor ThompsonV.PrefixTree CannonFloydParry

private def half (b : Bool) (t : ℚ) : ℚ := ((if b then 1 else 0) + t) / 2
private def coord (w : List Bool) (t : ℚ) : ℚ := w.foldr half t

private theorem bounds (w : List Bool) : 0 ≤ coord w 0 ∧ coord w 0 < 1 := by
  induction w with
  | nil => norm_num [coord]
  | cons b w ih =>
    change 0 ≤ half b (coord w 0) ∧ half b (coord w 0) < 1
    cases b <;> simp only [half, Bool.false_eq_true, ↓reduceIte] <;> constructor <;>
      linarith [ih.1, ih.2]

private theorem zeros {w : List Bool} (hw : coord w 0 = 0) : w = List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change half b (coord w 0) = 0 at hw
    cases b
    · have h : coord w 0 = 0 := by simpa [half] using hw
      simp [List.replicate_succ, ← ih h]
    · simp only [half, ↓reduceIte] at hw
      linarith [(bounds w).1]

private theorem pad {u v : List Bool} (he : coord u 0 = coord v 0) :
    ∃ k, u = v ++ List.replicate k false ∨ v = u ++ List.replicate k false := by
  induction u generalizing v with
  | nil => exact ⟨v.length, Or.inr (zeros he.symm)⟩
  | cons b u ih =>
    cases v with
    | nil => exact ⟨(b :: u).length, Or.inl (by simpa using zeros he)⟩
    | cons c v =>
      change half b (coord u 0) = half c (coord v 0) at he
      have hbc : b = c := by
        cases b <;> cases c <;> simp_all only [half, ↓reduceIte, Bool.false_eq_true] <;>
          linarith [(bounds u).1, (bounds u).2, (bounds v).1, (bounds v).2]
      subst c
      have ht : coord u 0 = coord v 0 := by unfold half at he; linarith
      obtain ⟨k, h | h⟩ := ih ht
      · exact ⟨k, Or.inl (congrArg (b :: ·) h)⟩
      · exact ⟨k, Or.inr (congrArg (b :: ·) h)⟩

private def Tiles : List (List Bool) → ℚ → ℚ → Prop
  | [], a, b => a = b
  | w :: ws, a, b => coord w 0 = a ∧ Tiles ws (coord w 1) b

private theorem tiles_append {l m : List (List Bool)} {a b c : ℚ} (hl : Tiles l a b)
    (hm : Tiles m b c) : Tiles (l ++ m) a c := by
  induction l generalizing a with
  | nil => exact (show a = b from hl) ▸ hm
  | cons w ws ih => exact ⟨hl.1, ih hl.2⟩

private theorem tiles_prepend (d : Bool) {l : List (List Bool)} {a b : ℚ} (h : Tiles l a b) :
    Tiles (l.map (d :: ·)) (half d a) (half d b) := by
  induction l generalizing a with
  | nil => exact congrArg (half d) h
  | cons w ws ih => exact ⟨congrArg (half d) h.1, ih h.2⟩

private theorem tiles_tree (T : PrefixTree) : Tiles T.leaves 0 1 := by
  induction T with
  | leaf => exact ⟨rfl, rfl⟩
  | node L R hl hr =>
    have hL := tiles_prepend false hl
    have hR := tiles_prepend true hr
    norm_num [half] at hL hR
    exact tiles_append hL hR

private def HasInitialDilation (f : Equiv.Perm Cantor) : Prop :=
  ∃ q : List Bool, ∃ k : ℕ, 0 < k ∧ (Rule f (q ++ List.replicate k false) q ∨
    Rule f q (q ++ List.replicate k false))

private theorem compare_tiles {f : Equiv.Perm Cantor} {l m : List (List Bool)}
    (h : List.Forall₂ (Rule f) l m) {a b : ℚ} (hl : Tiles l a b) (hm : Tiles m a b) :
    l = m ∨ HasInitialDilation f := by
  induction h generalizing a with
  | nil => exact Or.inl rfl
  | @cons u v us vs huv _ ih =>
    by_cases he : u = v
    · subst v
      exact (ih hl.2 hm.2).imp_left (congrArg (u :: ·))
    · right
      obtain ⟨k, hk | hk⟩ := pad (hl.1.trans hm.1.symm)
      · refine ⟨v, k, ?_, Or.inl (hk ▸ huv)⟩
        by_contra! hzero
        exact he (by simpa [Nat.eq_zero_of_le_zero hzero] using hk)
      · refine ⟨u, k, ?_, Or.inr (hk ▸ huv)⟩
        by_contra! hzero
        exact he (by simpa [Nat.eq_zero_of_le_zero hzero] using hk.symm)

/-- A branch of a nonidentity element or of its inverse erases a positive number of zeros. -/
theorem exists_dilating_branch {g : ThompsonGroupF} (hg : g ≠ 1) :
    ∃ e ∈ ({g, g⁻¹} : Set ThompsonGroupF), ∃ q : List Bool, ∃ k : ℕ,
      0 < k ∧ Rule (treeAction e) (q ++ List.replicate k false) q := by
  have hm : treeAction g ∈ treeGroup := range_treeAction ▸ ⟨g, rfl⟩
  obtain ⟨A, B, hd⟩ := hm
  rcases compare_tiles hd (tiles_tree A) (tiles_tree B) with he | ⟨q, k, hk, hr | hr⟩
  · exfalso
    apply hg; apply treeAction_injective; rw [map_one]
    apply eq_of_rules (T := A); intro i
    refine ⟨A.addr i, ?_, fun _ => rfl⟩
    have hl : List.Forall₂ (Rule (treeAction g)) A.leaves B.leaves := hd
    rw [← he] at hl
    exact (List.forall₂_iff_get.mp hl).2 i.val (by simp) (by simp)
  · exact ⟨g, Set.mem_insert .., q, k, hk, hr⟩
  · exact ⟨g⁻¹, by simp, q, k, hk, by simpa only [map_inv] using hr.inv⟩

/-- A zero child of a common prefix on the left and a one child on the right separate the two
cones, regardless of their remaining suffixes. -/
def ConeBefore (u v : List Bool) : Prop :=
  ∃ p s t : List Bool, u = p ++ false :: s ∧ v = p ++ true :: t

/-- Three successive, strictly ordered inner cones of any nonidentity word, up to inversion. -/
theorem three_branches {g : ThompsonGroupF} (hg : g ≠ 1) :
    ∃ e ∈ ({g, g⁻¹} : Set ThompsonGroupF), ∃ u v w : List Bool,
      Rule (treeAction e) u v ∧ Rule (treeAction e) v w ∧ ConeBefore u v ∧ ConeBefore v w ∧
      (∀ t ∈ [u, v, w], false ∈ t ∧ true ∈ t) := by
  obtain ⟨e, he, q, k, hk, hb⟩ := exists_dilating_branch hg
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let z := List.replicate n.succ false
  let s : List Bool := [true, false]
  refine ⟨e, he, (q ++ z) ++ (z ++ s), (q ++ z) ++ s, q ++ s, ?_, hb.append s, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using hb.append (z ++ s)
  · exact ⟨q ++ z, List.replicate n false ++ s, [false], by simp [z, List.replicate_succ], rfl⟩
  · exact ⟨q, List.replicate n false ++ s, [false], by simp [z, List.replicate_succ], rfl⟩
  · simp [s]

end ThompsonSpreadOne
