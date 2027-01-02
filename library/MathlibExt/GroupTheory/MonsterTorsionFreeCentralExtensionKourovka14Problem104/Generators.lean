/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104.Charts
public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Data.List.ProdSigma

/-!
# Bounded generators and commutators of the prefix group

After separating a one-bit endpoint into its children, conjugation by exchanges at
depth at most three can shorten a long endpoint by two without lengthening the other.
Each basic exchange is also a commutator, by interchanging its two child exchanges.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PrefixPerm

local notation "Word" => List Bool
local notation "R" => Set.range
local notation "Sym" => Equiv.Perm ℕ
attribute [local instance] commutatorElement

variable {u v : Word} {a : Sym} {L : Subgroup Sym}

/-- Words that differ in their first bit have disjoint cylinders. -/
theorem other_bit {b c : Bool} (h : b ≠ c) (u v : Word) :
    Disjoint (R (put (b :: u))) (R (put (c :: v))) :=
  Set.disjoint_range_iff.mpr fun _ _ e ↦ h (bit_eq.mp e).1

private def Short (L : Subgroup Sym) : Prop :=
  ∀ ⦃u v : Word⦄, u.length ≤ 3 → v.length ≤ 3 → Disjoint (R (put u)) (R (put v)) →
    HasTrade L (put u) (put v)

private theorem Short.exchange (h : Short L) (hu : u.length ≤ 3) (hv : v.length ≤ 3)
    (d : Disjoint (R (put u)) (R (put v))) : ∃ a ∈ L, Trades (put u) (put v) a := by
  obtain ⟨a, ha⟩ := trade_exists (put_inj _) (put_inj _) d
  exact ⟨a, h hu hv d ha, ha⟩

private theorem shorten_same (h : Short L) (b c d : Bool) (t r : Word)
    (dis : Disjoint (R (put (b :: c :: d :: t))) (R (put (b :: r)))) :
    ∃ a ∈ L, ∃ v : Word, v.length ≤ (b :: r).length ∧
      a ∘ put (b :: c :: d :: t) = put ((!b) :: t) ∧ a ∘ put (b :: r) = put v := by
  have ne : b ≠ !b := by cases b <;> decide
  obtain ⟨a, ha, tr⟩ := h.exchange (by simp : [b, c, d].length ≤ 3)
    (by simp : [!b].length ≤ 3) (other_bit ne _ _)
  have hu : a ∘ put (b :: c :: d :: t) = put ((!b) :: t) :=
    funext fun x ↦ tr.left (put t x)
  have fixed (hd : Disjoint (R (put (b :: r))) (R (put [b, c, d]))) :
      a ∘ put (b :: r) = put (b :: r) := by
    exact funext fun x ↦ tr.off _ (Set.disjoint_left.mp hd (Set.mem_range_self x))
      (Set.disjoint_left.mp (other_bit ne r []) (Set.mem_range_self x))
  refine ⟨a, ha, ?_⟩
  rcases le_total [b, c, d].length (b :: r).length with le | le
  · rcases compare_words le with ⟨w, hw⟩ | hd
    · refine ⟨(!b) :: w, by rw [hw]; simp, hu, ?_⟩
      rw [hw, put_append]
      exact funext fun x ↦ tr.left (put w x)
    exact ⟨_, le_rfl, hu, fixed hd.symm⟩
  · rcases compare_words le with ⟨w, hw⟩ | hd
    · have bad : R (put (b :: c :: d :: t)) ⊆ R (put (b :: r)) :=
        (child_sub [b, c, d] t).trans (by rw [hw]; exact child_sub _ _)
      exact (Set.disjoint_left.mp dis (Set.mem_range_self 0) (bad (Set.mem_range_self _))).elim
    exact ⟨_, le_rfl, hu, fixed hd⟩

private theorem shorten (h : Short L) (hu : 4 ≤ u.length) (hv : 2 ≤ v.length)
    (dis : Disjoint (R (put u)) (R (put v))) :
    ∃ a ∈ L, ∃ x y : Word, x.length + 2 = u.length ∧ y.length ≤ v.length ∧
      a ∘ put u = put x ∧ a ∘ put v = put y := by
  match u, v with
  | b :: c :: d :: t, e :: f :: r =>
    by_cases eq : b = e
    · subst e
      obtain ⟨a, ha, y, hy, hx, hg⟩ := shorten_same h b c d t (f :: r) dis
      exact ⟨a, ha, _, y, by simp, hy, hx, hg⟩
    have ne : c ≠ !c := by cases c <;> decide
    obtain ⟨a, ha, tr⟩ := h.exchange (by simp : [e, f].length ≤ 3)
      (by simp : [b, !c].length ≤ 3) (other_bit (Ne.symm eq) _ _)
    have sep (t r : Word) : Disjoint (R (put (b :: c :: t))) (R (put (b :: (!c) :: r))) :=
      Set.disjoint_range_iff.mpr fun _ _ k ↦ ne (bit_eq.mp (bit_eq.mp k).2).1
    have fix (x : ℕ) : a (put (b :: c :: d :: t) x) = put (b :: c :: d :: t) x :=
      tr.off _ (Set.disjoint_left.mp (other_bit eq (c :: d :: t) [f]) (Set.mem_range_self _))
        (Set.disjoint_left.mp (sep (d :: t) []) (Set.mem_range_self _))
    obtain ⟨z, hz, y, hy, hx, hg⟩ := shorten_same h b c d t ((!c) :: r) (sep _ _)
    refine ⟨z * a, L.mul_mem hz ha, (!b) :: t, y, by simp, hy, ?_, ?_⟩
    · exact (funext fun x ↦ congrArg z (fix x)).trans hx
    · exact (funext fun x ↦ congrArg z (tr.left (put r x))).trans hg
  | [], _ | [_], _ | [_, _], _ | _, [] | _, [_] => simp_all

private def cost (u v : Word) := max 2 u.length + max 2 v.length

private theorem long_end (h : Short L) (hu : 4 ≤ u.length)
    (d : Disjoint (R (put u)) (R (put v)))
    (ih : ∀ x y, cost x y < cost u v → Disjoint (R (put x)) (R (put y)) →
      HasTrade L (put x) (put y)) : HasTrade L (put u) (put v) := by
  have pos : 1 ≤ v.length := by
    cases v with
    | nil => exact (Set.disjoint_range_iff.mp d 0 (put u 0) rfl).elim
    | cons => simp
  have go (x y : Word) (hx : 4 ≤ x.length) (hy : 2 ≤ y.length)
      (lt : x.length + y.length ≤ cost u v + 1)
      (dx : Disjoint (R (put x)) (R (put y))) : HasTrade L (put x) (put y) := by
    obtain ⟨a, ha, m, n, hm, hn, em, en⟩ := shorten h hx hy dx
    have dd : Disjoint (R (put m)) (R (put n)) := by
      rw [← em, ← en, Set.range_comp, Set.range_comp, Set.disjoint_image_iff a.injective]
      exact dx
    intro b hb
    have tr := hb.conj a
    rw [em, en] at tr
    have key := ih m n (by unfold cost at *; omega) dd tr
    simpa [mul_assoc] using L.mul_mem (L.inv_mem ha) (L.mul_mem key ha)
  by_cases hv : 2 ≤ v.length
  · exact go u v hu hv (by unfold cost; omega) d
  have child (b : Bool) : HasTrade L (put u ∘ Nat.bit b) (put v ∘ Nat.bit b) := by
    have a := go (u ++ [b]) (v ++ [b]) (by simp; omega) (by simp; omega)
      (by simp [cost]; omega) (d.mono (child_sub _ _) (child_sub _ _))
    rw [put_append, put_append] at a
    exact a
  exact combine_trades (put_inj u) (put_inj v) d (child _) (child _)

private theorem all_trades {u v : Word} (h : Short L) (d : Disjoint (R (put u)) (R (put v))) :
    HasTrade L (put u) (put v) := by
  by_cases hu : 4 ≤ u.length
  · exact long_end h hu d fun _ _ lt hd ↦ all_trades h hd
  by_cases hv : 4 ≤ v.length
  · intro a ha
    apply long_end h hv d.symm _ ha.symm
    intro x y lt hd
    exact all_trades h hd
  exact h (by omega) (by omega) d
termination_by cost u v
decreasing_by
  · assumption
  · unfold cost at *; omega

private def words : ℕ → List Word
  | 0 => [[]]
  | n + 1 => [] :: ((words n).map (false :: ·) ++ (words n).map (true :: ·))

private theorem in_words (n : ℕ) (u : Word) (h : u.length ≤ n) : u ∈ words n := by
  induction n generalizing u with
  | zero => simp [words, List.eq_nil_of_length_eq_zero (by omega : u.length = 0)]
  | succ n ih =>
    cases u with
    | nil => simp [words]
    | cons b u =>
      have k := ih u (by simpa using h)
      cases b <;> simp [words, k]

private theorem choice (uv : Word × Word) :
    ∃ a ∈ groupV, Function.Involutive a ∧
      (Disjoint (R (put uv.1)) (R (put uv.2)) → Trades (put uv.1) (put uv.2) a) := by
  by_cases d : Disjoint (R (put uv.1)) (R (put uv.2))
  · obtain ⟨a, ha, ht⟩ := chart_trade (put_inj _) (put_inj _) (table_put _) (table_put _) d
    exact ⟨a, ha, ht.invol, fun _ ↦ ht⟩
  exact ⟨1, groupV.one_mem, fun _ ↦ rfl, fun h ↦ (d h).elim⟩

/-- There exists a sequence of involutive permutations in the binary prefix group
whose first 225 members generate the group. Identity permutations are allowed. -/
theorem generators : ∃ g : ℕ → Sym, (∀ i, g i ∈ groupV) ∧ (∀ i, Function.Involutive (g i)) ∧
    Subgroup.closure (g '' Set.Iio 225) = groupV := by
  choose a ha using choice
  let l := List.product (words 3) (words 3)
  let g (i : ℕ) := a (l.getD i ([], []))
  have mem (i : ℕ) : g i ∈ groupV := (ha _).1
  refine ⟨g, mem, fun i ↦ (ha _).2.1, le_antisymm ?_ ?_⟩
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, _, rfl⟩
    exact mem i
  have h : Short (Subgroup.closure (g '' Set.Iio 225)) := by
    intro u v hu hv d b hb
    have hl : (u, v) ∈ l := List.mem_product.mpr ⟨in_words _ _ hu, in_words _ _ hv⟩
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hl
    apply Subgroup.subset_closure
    refine ⟨i, show i < 225 from (show l.length = 225 by rfl) ▸ hi, ?_⟩
    unfold g
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, he]
    exact ((ha (u, v)).2.2 d).unique hb
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨u, v, d, tr⟩
  exact all_trades h d tr

private theorem flip_halves (u : Word) : ∃ a ∈ groupV,
    Trades (put u ∘ Nat.bit false) (put u ∘ Nat.bit true) a := by
  have h (b : Bool) : Function.Injective (put u ∘ Nat.bit b) :=
    (put_inj u).comp fun _ _ e ↦ (bit_eq.mp e).2
  exact chart_trade (h _) (h _) ((table_put u).comp (table_put [false]))
    ((table_put u).comp (table_put [true])) (halves (put_inj u))

/-- Every basic exchange equals a commutator of two members of the binary prefix group. -/
theorem swap_commutator (ha : a ∈ swaps) : ∃ s ∈ groupV, ∃ t ∈ groupV, a = ⁅s, t⁆ := by
  obtain ⟨u, v, d, ht⟩ := ha
  obtain ⟨f, hf, ef⟩ := flip_halves u
  obtain ⟨g, hg, eg⟩ := flip_halves v
  have dis := d.mono (child_sub u [false]) (child_sub v [false])
  obtain ⟨s, hs, es⟩ := chart_trade (put_inj _) (put_inj _) (table_put _) (table_put _) dis
  rw [put_append, put_append] at es
  let t := f * g
  have first : ⇑t ∘ (put u ∘ put [false]) = put u ∘ Nat.bit true := by
    funext x
    have out (b : Bool) : put u (Nat.bit false x) ∉ R (put v ∘ Nat.bit b) :=
      fun hx ↦ Set.disjoint_left.mp d (Set.mem_range_self _) (Set.range_comp_subset_range _ _ hx)
    change f (g (put u (Nat.bit false x))) = _
    rw [eg.off _ (out false) (out true)]
    exact ef.left x
  have second : ⇑t ∘ (put v ∘ put [false]) = put v ∘ Nat.bit true := by
    funext x
    have out (b : Bool) : put v (Nat.bit true x) ∉ R (put u ∘ Nat.bit b) :=
      fun hx ↦ Set.disjoint_left.mp d.symm (Set.mem_range_self _)
        (Set.range_comp_subset_range _ _ hx)
    exact (congrArg f (eg.left x)).trans (ef.off _ (out false) (out true))
  have et := es.conj t
  rw [first, second] at et
  refine ⟨s, hs, t, groupV.mul_mem hf hg, ?_⟩
  have si : s⁻¹ = s := inv_eq_of_mul_eq_one_right (Equiv.Perm.ext es.invol)
  rw [commutatorElement_def, si, mul_assoc s t, mul_assoc s (t * s)]
  exact ht.unique (Trades.merge (put_inj u) (put_inj v) d es et)

end MathlibExt.GroupTheory.PrefixPerm
