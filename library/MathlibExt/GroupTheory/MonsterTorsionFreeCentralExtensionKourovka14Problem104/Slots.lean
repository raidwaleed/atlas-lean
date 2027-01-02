/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104.Charts
public import MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104.Tours

/-!
# Finite rows of charted slots

Split a cylinder into any positive number of slots with a cylinder in position 0.
Exchanges realize a cyclic shift, and embeddings realize simultaneous coordinate actions.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PrefixPerm

local notation "Sym" => Equiv.Perm ℕ
local notation "R" => Set.range

/-- A partition of `U` into chart images numbered from 0 through `n`. -/
structure Row (s : ℕ → ℕ ↪ ℕ) (n : ℕ) (U : Set ℕ) : Prop where
  table : ∀ i ≤ n, Table (s i)
  dis : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → Disjoint (R (s i)) (R (s j))
  sub : ∀ i ≤ n, R (s i) ⊆ U
  cover : ∀ x ∈ U, ∃ i ≤ n, x ∈ R (s i)

variable {s : ℕ → ℕ ↪ ℕ} {n : ℕ} {U : Set ℕ} {p : Sym}

/-- A cylinder splits into `n + 1` charted slots with a cylinder in position 0. -/
theorem partition (n : ℕ) (u : List Bool) :
    ∃ s, Row s n (R (put u)) ∧ ∃ w, ⇑(s 0) = put w := by
  induction n generalizing u with
  | zero =>
    refine ⟨fun _ ↦ ⟨_, put_inj u⟩,
      ⟨fun _ _ ↦ table_put u, ?_, fun _ _ ↦ Set.Subset.rfl, fun x hx ↦ ⟨0, le_rfl, hx⟩⟩, u, rfl⟩
    intro i hi j hj h
    omega
  | succ n ih =>
    obtain ⟨s, hs, _⟩ := ih (u ++ [true])
    let f : ℕ ↪ ℕ := ⟨_, put_inj (u ++ [false])⟩
    let t : ℕ → ℕ ↪ ℕ := fun i ↦ Nat.casesOn i f s
    have split : R (put u) = R f ∪ R (put (u ++ [true])) := by
      change _ = R (put (u ++ [false])) ∪ _
      rw [put_append, put_append]
      exact split_range _
    have dis : Disjoint (R f) (R (put (u ++ [true]))) := by
      change Disjoint (R (put (u ++ [false]))) _
      rw [put_append, put_append]
      exact halves (put_inj u)
    refine ⟨t, ⟨?_, ?_, ?_, ?_⟩, u ++ [false], rfl⟩
    · rintro (_ | i) hi
      · exact table_put _
      exact hs.table i (by omega)
    · rintro (_ | i) hi (_ | j) hj hij
      · contradiction
      · exact dis.mono_right (hs.sub j (by omega))
      · exact dis.symm.mono_left (hs.sub i (by omega))
      exact hs.dis i (by omega) j (by omega) (by omega)
    · rw [split]
      rintro (_ | i) hi
      · exact Set.subset_union_left
      exact (hs.sub i (by omega)).trans Set.subset_union_right
    · rw [split]
      rintro x (hx | hx)
      · exact ⟨0, by omega, hx⟩
      obtain ⟨i, hi, hx⟩ := hs.cover x hx
      exact ⟨i + 1, by omega, hx⟩

/-- Applying `p ∈ groupV` to every slot of a row covering `U` gives a row with the same
indices covering `p '' U`. -/
theorem Row.image (h : Row s n U) (ha : p ∈ groupV) :
    Row (fun i ↦ (s i).trans p.toEmbedding) n (p '' U) := by
  constructor
  · exact fun i hi ↦ (table_of_mem ha).comp (h.table i hi)
  · intro i hi j hj ne
    change Disjoint (R (p ∘ s i)) (R (p ∘ s j))
    rw [Set.range_comp, Set.range_comp, Set.disjoint_image_iff p.injective]
    exact h.dis i hi j hj ne
  · intro i hi
    change R (p ∘ s i) ⊆ _
    rw [Set.range_comp]
    exact Set.image_mono (h.sub i hi)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi, y, rfl⟩ := h.cover x hx
    exact ⟨i, hi, y, rfl⟩

/-- For distinct indices `i, j ≤ n` of a row, no value of slot `i` lies in slot `j`. -/
theorem Row.miss (h : Row s n U) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (ne : i ≠ j) (x : ℕ) :
    s i x ∉ R (s j) := Set.disjoint_left.mp (h.dis i hi j hj ne) (Set.mem_range_self _)

private theorem cycle_aux (h : Row s n U) (m : ℕ) (hm : m ≤ n) :
    ∃ p ∈ groupV, (∀ i < m, ∀ x, p (s i x) = s (i + 1) x) ∧
      (∀ x, p (s m x) = s 0 x) ∧ ∀ x, (∀ i ≤ m, x ∉ R (s i)) → p x = x := by
  induction m with
  | zero => exact ⟨1, groupV.one_mem, fun _ h ↦ by omega, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  | succ m ih =>
    obtain ⟨a, ha, up, last, idle⟩ := ih (by omega)
    obtain ⟨b, hb, tr⟩ := chart_trade (s m).injective (s (m + 1)).injective
      (h.table m (by omega)) (h.table _ hm) (h.dis _ (by omega) _ hm (by omega))
    refine ⟨a * b, groupV.mul_mem ha hb, ?_, ?_, ?_⟩
    · intro i hi x
      rw [Equiv.Perm.mul_apply]
      by_cases he : i = m
      · subst i
        rw [tr.left]
        exact idle _ fun j hj ↦ h.miss hm (by omega) (by omega) _
      rw [tr.off _ (h.miss (by omega) (by omega) he _)
        (h.miss (by omega) hm (by omega) _), up _ (by omega)]
    · intro x
      rw [Equiv.Perm.mul_apply, tr.right, last]
    · intro x hx
      rw [Equiv.Perm.mul_apply, tr.off _ (hx _ (by omega)) (hx _ le_rfl)]
      exact idle x fun j hj ↦ hx j (by omega)

/-- The prefix group realizes the cyclic shift of a row with unchanged coordinates
and fixes everything outside its union. -/
theorem Row.cycle (h : Row s n U) :
    ∃ p ∈ groupV, (∀ i < n, ∀ x, p (s i x) = s (i + 1) x) ∧
      (∀ x, p (s n x) = s 0 x) ∧ ∀ x ∉ U, p x = x := by
  obtain ⟨p, hp, up, last, idle⟩ := cycle_aux h n le_rfl
  exact ⟨p, hp, up, last, fun x hx ↦ idle x fun i hi hy ↦ hx (h.sub i hi hy)⟩

private theorem actions_aux (h : Row s n U) (f : ℕ → Sym) (mem : ∀ i, f i ∈ groupV)
    (m : ℕ) (hm : m ≤ n) :
    ∃ a ∈ groupV, (∀ i ≤ m, ∀ x, a (s i x) = s i (f i x)) ∧
      ∀ x, (∀ i ≤ m, x ∉ R (s i)) → a x = x := by
  induction m with
  | zero =>
    refine ⟨_, lift_mem (e := s 0) (h.table 0 hm) (mem 0), ?_,
      fun x hx ↦ (f 0).viaEmbedding_apply_of_notMem (s 0) x (hx 0 le_rfl)⟩
    intro i hi x
    obtain rfl : i = 0 := by omega
    exact (f 0).viaEmbedding_apply _ x
  | succ m ih =>
    obtain ⟨a, ha, act, off⟩ := ih (by omega)
    have hb := lift_mem (e := s (m + 1)) (h.table _ hm) (mem (m + 1))
    refine ⟨_, groupV.mul_mem ha hb, ?_, ?_⟩
    · intro i hi x
      rw [Equiv.Perm.mul_apply, Equiv.Perm.viaEmbeddingHom_apply]
      rcases Nat.eq_or_lt_of_le hi with rfl | lt
      · rw [Equiv.Perm.viaEmbedding_apply]
        exact off _ fun j hj ↦ h.miss hm (by omega) (by omega) _
      rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ (h.miss (hi.trans hm) hm (by omega) _)]
      exact act i (by omega) x
    · intro x hx
      rw [Equiv.Perm.mul_apply, Equiv.Perm.viaEmbeddingHom_apply,
        Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ (hx _ le_rfl)]
      exact off x fun j hj ↦ hx j (by omega)

/-- Any sequence of prefix group elements acts simultaneously in the slots of a row,
with the complement fixed. -/
private theorem Row.actions (h : Row s n U) (f : ℕ → Sym) (mem : ∀ i, f i ∈ groupV) :
    ∃ a ∈ groupV, (∀ i ≤ n, ∀ x, a (s i x) = s i (f i x)) ∧ ∀ x ∉ U, a x = x := by
  obtain ⟨a, ha, act, off⟩ := actions_aux h f mem n le_rfl
  exact ⟨a, ha, act, fun x hx ↦ off x fun i hi hy ↦ hx (h.sub i hi hy)⟩

/-- An involution interchanges slots 0 and 5 and acts by the paired permutations
on other slots below 1506. It sends `J` into slot 1506, fixes at least one point in that
slot, sends every moved point of that slot into `J`, and fixes the complement of `U ∪ J`. -/
structure Encoding (s : ℕ → ℕ ↪ ℕ) (U J : Set ℕ) (g : ℕ → Sym) (q : Sym) : Prop where
  first : ∀ x, q (s 0 x) = s 5 x
  fifth : ∀ x, q (s 5 x) = s 0 x
  act : ∀ j < 1506, j ≠ 0 → j ≠ 5 → ∀ x, q (s j x) = s j (payload g j x)
  last : ∀ x, q (s 1506 x) = s 1506 x ∨ q (s 1506 x) ∈ J
  enter : ∀ y ∈ J, q y ∈ R (s 1506)
  stay : ∃ x, q (s 1506 x) = s 1506 x
  idle : ∀ y ∉ U, y ∉ J → q y = y
  back : Function.Involutive q

private theorem payload_inv {g : ℕ → Sym} (hg : ∀ i, Function.Involutive (g i)) (j : ℕ) :
    Function.Involutive (payload g j) := by
  intro x
  simp only [payload, Equiv.Perm.mul_apply, mark]
  split_ifs <;> first | omega | exact hg _ x | rfl

private theorem portal {J : Set ℕ} (h : Row s 1506 U) (dis : Disjoint U J)
    (pj : Patch J) (nj : J.Nonempty) :
    ∃ b ∈ groupV, (∀ y ∉ R (s 1506), y ∉ J → b y = y) ∧
      (∀ x, b (s 1506 x) = s 1506 x ∨ b (s 1506 x) ∈ J) ∧
      (∀ y ∈ J, b y ∈ R (s 1506)) ∧ (∃ x, b (s 1506 x) = s 1506 x) ∧
      Function.Involutive b := by
  obtain ⟨e, he, rfl⟩ := pj.chart nj
  let f := s 1506
  have sub : R (f ∘ Nat.bit false) ⊆ R f := Set.range_comp_subset_range _ _
  have out (x : ℕ) : f x ∉ R e := Set.disjoint_left.mp dis
    (h.sub _ le_rfl (Set.mem_range_self x))
  obtain ⟨b, hb, tr⟩ := chart_trade
    (f.injective.comp (show Function.Injective (Nat.bit false) from fun _ _ hh ↦ (bit_eq.mp hh).2))
    e.injective ((h.table _ le_rfl).comp (table_put [false])) he
    (dis.mono_left (sub.trans (h.sub _ le_rfl)))
  have fixed (y : ℕ) : b (f (Nat.bit true y)) = f (Nat.bit true y) :=
    tr.off _ (Set.disjoint_left.mp (halves f.injective).symm (Set.mem_range_self y)) (out _)
  refine ⟨b, hb, fun y hy ↦ tr.off _ (fun hh ↦ hy (sub hh)), ?_, ?_,
    ⟨Nat.bit true 0, fixed 0⟩, tr.invol⟩
  · intro x
    cases x using Nat.bitCasesOn
    rename_i c y
    cases c
    · exact .inr ⟨y, (tr.left y).symm⟩
    exact .inl (fixed y)
  · rintro _ ⟨y, rfl⟩
    exact ⟨Nat.bit false y, (tr.right y).symm⟩

/-- On a row of 1507 slots and a disjoint nonempty patch, the prefix group realizes
the encoding for any sequence of involutions in the group. -/
theorem Row.encode {J : Set ℕ} (h : Row s 1506 U) (dis : Disjoint U J)
    (pj : Patch J) (nj : J.Nonempty) (g : ℕ → Sym) (mem : ∀ i, g i ∈ groupV)
    (inv : ∀ i, Function.Involutive (g i)) :
    ∃ q ∈ groupV, Encoding s U J g q := by
  have mm (j : ℕ) : mark g j ∈ groupV := by
    unfold mark
    split
    · exact mem _
    exact groupV.one_mem
  obtain ⟨a, ha, act, off⟩ := h.actions (payload g) fun j ↦ groupV.mul_mem (mm j) (mm (j + 1))
  obtain ⟨t, ht, tr⟩ := chart_trade (s 0).injective (s 5).injective
    (h.table 0 (by decide)) (h.table 5 (by decide)) (h.dis _ (by decide) _ (by decide) (by decide))
  obtain ⟨b, hb, idle, endAct, enter, stay, twice⟩ := portal h dis pj nj
  let q := b * t * a
  have bi (i : ℕ) (hi : i < 1506) (x : ℕ) : b (s i x) = s i x :=
    idle _ (h.miss hi.le le_rfl (by omega) _)
      (Set.disjoint_left.mp dis (h.sub _ hi.le (Set.mem_range_self x)))
  have first (x : ℕ) : q (s 0 x) = s 5 x := by
    have eq : payload g 0 = 1 := by simp [payload, mark]
    simp only [q, Equiv.Perm.mul_apply, act 0 (by decide), eq, Equiv.Perm.one_apply, tr.left,
      bi 5 (by decide)]
  have fifth (x : ℕ) : q (s 5 x) = s 0 x := by
    have eq : payload g 5 = 1 := by simp [payload, mark]
    simp only [q, Equiv.Perm.mul_apply, act 5 (by decide), eq, Equiv.Perm.one_apply, tr.right,
      bi 0 (by decide)]
  have rest (i : ℕ) (hi : i ≤ 1506) (h₀ : i ≠ 0) (h₅ : i ≠ 5) (x : ℕ) :
      q (s i x) = b (s i (payload g i x)) := by
    unfold q
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, act i hi, tr.off _
      (h.miss hi (by decide) h₀ _) (h.miss hi (by decide) h₅ _)]
  have mid (i : ℕ) (hi : i < 1506) (h₀ : i ≠ 0) (h₅ : i ≠ 5) (x : ℕ) :
      q (s i x) = s i (payload g i x) := (rest i hi.le h₀ h₅ x).trans (bi i hi _)
  have last (x : ℕ) : q (s 1506 x) = b (s 1506 x) := by
    rw [rest _ le_rfl (by decide) (by decide)]
    simp [payload, mark]
  have out (y : ℕ) (hy : y ∉ U) : q y = b y := by
    unfold q
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, off y hy, tr.off _
      (fun hh ↦ hy (h.sub _ (by decide) hh)) (fun hh ↦ hy (h.sub _ (by decide) hh))]
  have extJ (y : ℕ) (hy : y ∈ J) : q y = b y := out y (Set.disjoint_left.mp dis.symm hy)
  refine ⟨q, groupV.mul_mem (groupV.mul_mem hb ht) ha, first, fifth, mid,
    fun x ↦ by rw [last]; exact endAct x, fun y hy ↦ by rw [extJ y hy]; exact enter y hy,
    ?_, fun y hy hj ↦ (out y hy).trans (idle y (fun ht ↦ hy (h.sub _ le_rfl ht)) hj), ?_⟩
  · obtain ⟨x, hx⟩ := stay
    exact ⟨x, (last x).trans hx⟩
  intro x
  by_cases hx : x ∈ U
  · obtain ⟨i, hi, z, rfl⟩ := h.cover x hx
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · rw [last]
      rcases endAct z with hfix | hj
      · rw [hfix, last, hfix]
      rw [extJ _ hj, twice]
    by_cases e : i = 0
    · subst i; rw [first, fifth]
    by_cases e' : i = 5
    · subst i; rw [fifth, first]
    rw [mid _ lt e e', mid _ lt e e', payload_inv inv i]
  rw [out _ hx]
  by_cases hy : x ∈ J
  · obtain ⟨z, hz⟩ := enter _ hy
    rw [← hz, last, hz, twice]
  rw [idle _ (fun ht ↦ hx (h.sub _ le_rfl ht)) hy, out _ hx,
    idle _ (fun ht ↦ hx (h.sub _ le_rfl ht)) hy]

end MathlibExt.GroupTheory.PrefixPerm
