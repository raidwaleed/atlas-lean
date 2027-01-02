/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics.MarkedCodes
public import Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics.NetworkMatrix
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin

/-!
# Choosing one incoming arc per reticulation

A deletion records the parent vertex, not the name of an edge. The two incoming arcs
need not be distinct as pairs of endpoints. For a valid tree-child matrix they are
distinct, and every ordering of the heads and choice of parents gives a regular code.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics
open WantedExt.Biology.GeneralPhylogeneticNetworkCountWanted Function Finset Relation

variable {n k ℓ : ℕ} {M : NetworkMatrix n}

/-- Positions of the ordered heads (left) and tails (right) of the removed arcs. -/
abbrev Index (k : ℕ) := Fin k ⊕ Fin k

/-- A mark tuple on the vertex labels, not necessarily injective. -/
abbrev Tuple (k n : ℕ) := Index k → Fin n

/-- Parent vertices of `v`, ignoring the multiplicities. -/
abbrev Parents (M : NetworkMatrix n) (v : Fin n) := {u // M u v ≠ 0}

/-- An ordering of all heads and one parent vertex per head. -/
abbrev Selection (k : ℕ) (M : NetworkMatrix n) :=
  (Fin k ≃ Heads M) × (∀ b : Heads M, Parents M b.val)

/-- Read the heads, then their selected parents, in the specified order. -/
def tuple (s : Selection k M) : Tuple k n :=
  Sum.elim (fun i => (s.1 i).val) (fun i => (s.2 (s.1 i)).val)

/-- The multiplicity of `u → v` among the removed arcs. -/
def extra (m : Tuple k n) (u v : Fin n) :=
  ∑ i : Fin k, if m (.inl i) = v ∧ m (.inr i) = u then 1 else 0

/-- Restoring the tuple of removed arcs to a parent map gives exactly `M`. -/
def Restores (M : NetworkMatrix n) (m : Tuple k n) (p : Fin n → Option (Fin n)) : Prop :=
  ∀ u v, (M u v).val = (if p v = some u then 1 else 0) + extra m u v

variable {m : Tuple k n} {p : Fin n → Option (Fin n)}

/-- Reinstating the same tuple in the same parent map determines the matrix. -/
theorem Restores.matrix {N : NetworkMatrix n} (h : Restores M m p) (g : Restores N m p) :
    M = N := by
  exact funext fun u => funext fun v => Fin.ext ((h u v).trans (g u v).symm)

/-- A matrix and removed arcs uniquely determine the parent map. -/
theorem Restores.parent {q : Fin n → Option (Fin n)} (h : Restores M m p) (g : Restores M m q) :
    p = q := by
  refine funext fun v => Option.ext fun u => ?_
  have e := Nat.add_right_cancel ((h u v).symm.trans (g u v))
  split_ifs at e <;> simp_all

/-- The ordered tuple of selected arcs determines the ordering and all parent choices. -/
theorem tuple_injective : Injective (tuple (k := k) (M := M)) := by
  rintro ⟨e, t⟩ ⟨f, u⟩ h
  have he : e = f := Equiv.ext fun i => Subtype.ext (congrFun h (.inl i))
  subst f
  refine Prod.ext rfl (funext fun v => ?_)
  obtain ⟨i, rfl⟩ := e.surjective v
  exact Subtype.ext (congrFun h (.inr i))

/-- The extra multiplicity is positive exactly when a mark pair has tail `u` and head `v`. -/
theorem extra_pos (m : Tuple k n) (u v : Fin n) :
    0 < extra m u v ↔ ∃ i : Fin k, m (.inl i) = v ∧ m (.inr i) = u := by
  simp [extra, Finset.Nonempty]

/-- Summing extra arcs into a vertex counts occurrences among the heads. -/
theorem extra_col (m : Tuple k n) (v : Fin n) :
    ∑ u, extra m u v = visits (fun i => m (.inl i)) v := by
  unfold extra visits
  rw [sum_comm, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : m (.inl i) = v <;> simp [h]

private theorem extra_row (m : Tuple k n) (u : Fin n) :
    ∑ v, extra m u v = visits (fun i => m (.inr i)) u := by
  unfold extra visits
  rw [sum_comm, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : m (.inr i) = u <;> simp [h]

/-- The full visit count is the sum of the counts in the two halves of the tuple. -/
theorem visits_tuple (m : Tuple k n) (u : Fin n) : visits m u =
    visits (fun i => m (.inl i)) u + visits (fun i => m (.inr i)) u := by
  simp only [visits, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter,
    Fintype.sum_sum_type]

/-- A restored row consists of tree children and the extra outgoing arcs. -/
theorem Restores.row_eq (h : Restores M m p) (u : Fin n) :
    row M u = degree p u + visits (fun i => m (.inr i)) u := by
  simp only [row, h u, sum_add_distrib, extra_row, degree, Nat.card_eq_fintype_card,
    Fintype.card_subtype, card_filter]

/-- A restored column consists of the parent, if present, and the extra incoming arcs. -/
theorem Restores.col_eq (h : Restores M m p) (v : Fin n) :
    col M v = (if p v = none then 0 else 1) + visits (fun i => m (.inl i)) v := by
  unfold col
  simp_rw [fun u => h u v]
  rw [sum_add_distrib, extra_col]
  cases hp : p v <;> simp

/-- An entry is bounded by its column sum, by `Finset.single_le_sum`. -/
theorem le_col (M : NetworkMatrix n) (u v : Fin n) : (M u v).val ≤ col M v :=
  single_le_sum (f := fun x => (M x v).val) (fun _ _ => Nat.zero_le _) (mem_univ u)

/-- An entry is bounded by its row sum, by `Finset.single_le_sum`. -/
theorem le_row (M : NetworkMatrix n) (u v : Fin n) : (M u v).val ≤ row M u :=
  single_le_sum (f := fun x => (M u x).val) (fun _ _ => Nat.zero_le _) (mem_univ v)

/-- A column of sum one has at most one parent, by `Finset.sum_le_one_iff`. -/
theorem parent_unique {u w v : Fin n} (hc : col M v = 1) (hu : M u v ≠ 0) (hw : M w v ≠ 0) :
    u = w :=
  (Finset.sum_le_one_iff.mp (show ∑ i, (M i v).val ≤ 1 from hc.le) u w
    (mem_univ _) (mem_univ _) (Fin.val_ne_zero_iff.mpr hu) (Fin.val_ne_zero_iff.mpr hw)).1

/-- Tree-child matrices of valid networks have no parallel edges. -/
theorem Valid.simple (h : Valid k M) (ht : TreeChild M) : ¬ HasParallelEdges M := by
  rintro ⟨u, v, hv⟩
  obtain ⟨w, hw, hc⟩ := ht u ⟨v, by omega⟩
  change col M w = 1 at hc
  have hne : w ≠ v := fun e => by subst w; have := le_col M u v; omega
  have he := add_sum_erase univ (fun x => (M u x).val) (mem_univ v)
  have hl := single_le_sum (f := fun x => (M u x).val) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hne, mem_univ w⟩)
  have hs := h.shape u
  unfold row at hs
  omega

/-- A valid tree-child network with `k` reticulations has `2^k k!` ordered selections. -/
theorem card_selection (h : Valid k M) (ht : TreeChild M) :
    Nat.card (Selection k M) = 2 ^ k * k.factorial := by
  have each (b : Heads M) : Nat.card (Parents M b.val) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
    refine Eq.trans ?_ b.property
    refine sum_congr rfl fun u _ => ?_
    have hn : (M u b.val).val ≠ 2 := fun e => h.simple ht ⟨u, b.val, e⟩
    split <;> omega
  have hc : Fintype.card (Heads M) = k := Nat.card_eq_fintype_card.symm.trans h.heads
  let e := (Fintype.equivFinOfCardEq hc).symm
  rw [Nat.card_prod, Nat.card_pi, Nat.card_eq_fintype_card (α := Fin k ≃ Heads M),
    Fintype.card_equiv e, Fintype.card_fin]
  simp only [each, prod_const, card_univ, hc, mul_comm]

/-- Every valid network permits at least one choice, even with parallel edges. -/
theorem Valid.selection (h : Valid k M) : Nonempty (Selection k M) := by
  have hc : Fintype.card (Heads M) = k := Nat.card_eq_fintype_card.symm.trans h.heads
  refine ⟨(Fintype.equivFinOfCardEq hc).symm, fun b => Classical.choice ?_⟩
  have he : ∑ u, (M u b.val).val ≠ 0 := b.property.trans_ne (by decide : (2 : ℕ) ≠ 0)
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero he
  exact ⟨u, Fin.val_ne_zero_iff.mp hu⟩

private theorem heads_visits (s : Selection k M) (v : Fin n) :
    visits (fun i => tuple s (.inl i)) v = if col M v = 2 then 1 else 0 := by
  classical
  have hin : Injective (fun i => tuple s (.inl i)) := Subtype.val_injective.comp s.1.injective
  have hr : v ∈ Set.range (fun i => tuple s (.inl i)) ↔ col M v = 2 := by
    constructor
    · rintro ⟨i, rfl⟩
      exact (s.1 i).property
    · intro hv
      obtain ⟨i, hi⟩ := s.1.surjective ⟨v, hv⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  simp only [visits_inj hin, hr]

/-- Encode the possible nonzero entry from `Finset.sum_le_one_iff` as an optional index. -/
private theorem unit_column (f : Fin n → ℕ) (hf : ∑ u, f u ≤ 1) :
    ∃ w : Option (Fin n), ∀ u, f u = if w = some u then 1 else 0 := by
  by_cases h : ∃ i, f i ≠ 0
  · obtain ⟨i, hi⟩ := h
    refine ⟨some i, fun u => ?_⟩
    by_cases hu : f u = 0
    · have hne : i ≠ u := fun e => hi (e.symm ▸ hu)
      simp [hne, hu]
    obtain ⟨rfl, ho⟩ := Finset.sum_le_one_iff.mp hf i u (mem_univ _) (mem_univ _) hi hu
    simp [ho]
  · exact ⟨none, by simpa using not_exists.mp h⟩

private theorem remove_parents (h : Valid k M) (s : Selection k M) :
    ∃ p, Restores M (tuple s) p := by
  have bound (v : Fin n) : ∑ u, extra (tuple s) u v = if col M v = 2 then 1 else 0 :=
    (extra_col _ _).trans (heads_visits s v)
  have le (u v : Fin n) : extra (tuple s) u v ≤ (M u v).val := by
    have h1 := single_le_sum (f := fun w => extra (tuple s) w v) (fun _ _ => Nat.zero_le _)
      (mem_univ u)
    rw [bound] at h1
    by_cases h0 : 0 < extra (tuple s) u v
    · have hne : M u v ≠ 0 := by
        obtain ⟨i, rfl, rfl⟩ := (extra_pos _ _ _).mp h0
        exact (s.2 (s.1 i)).property
      split at h1 <;> omega
    · omega
  let f := fun v u => (M u v).val - extra (tuple s) u v
  have sum (v : Fin n) : (∑ u, f v u) ≤ 1 := by
    have he : (∑ u, f v u) + (∑ u, extra (tuple s) u v) = col M v := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun u _ => Nat.sub_add_cancel (le u v)
    rw [bound] at he
    have := h.shape v
    split at he <;> omega
  choose p hp using fun v => unit_column (f v) (sum v)
  refine ⟨p, fun u v => ?_⟩
  rw [← hp]
  exact (Nat.sub_add_cancel (le u v)).symm

/-- If restoring a selected tuple gives a valid network, the parent map is ranked with
one root. No original sink is marked. At each vertex the child count plus the number
of marks is zero for an original sink and two otherwise. -/
theorem deleted_shape (h : Valid k M) (s : Selection k M) (g : Restores M (tuple s) p) :
    Ranked p ∧ (∃! v, p v = none) ∧ (∀ i, row M (tuple s i) ≠ 0) ∧
      ∀ v, degree p v + visits (tuple s) v = if row M v = 0 then 0 else 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let G : Digraph (Fin n) := ⟨fun u v => M u v ≠ 0⟩
    have hg : G.IsAcyclic := h.acyclic
    obtain ⟨e, he⟩ := hg.exists_isTopologicalOrder
    refine ⟨fun v => (e v).val, fun u v hp => he ?_⟩
    change M u v ≠ 0
    rw [← Fin.val_ne_zero_iff, g u v, ite_eq_left hp]
    omega
  · have iff' (v : Fin n) : p v = none ↔ col M v = 0 := by
      have he := g.col_eq v
      rw [heads_visits] at he
      by_cases hp : p v = none
      · rw [ite_eq_left hp] at he
        exact iff_of_true hp (by split at he <;> omega)
      · rw [ite_eq_right hp] at he
        exact iff_of_false hp (by omega)
    simp_rw [iff']
    exact h.root
  · rintro (i | i)
    · have hx : col M (tuple s (.inl i)) = 2 := (s.1 i).property
      have := h.shape (tuple s (.inl i))
      omega
    · have he : M (tuple s (.inr i)) (tuple s (.inl i)) ≠ 0 := (s.2 (s.1 i)).property
      have := le_row M (tuple s (.inr i)) (tuple s (.inl i))
      omega
  · intro v
    rw [visits_tuple, heads_visits]
    have := h.shape v
    have he := g.row_eq v
    split_ifs <;> omega

private theorem tc_injective (h : Valid k M) (ht : TreeChild M) (s : Selection k M)
    (g : Restores M (tuple s) p) : Injective (tuple s) := by
  have bd (v : Fin n) : visits (tuple s) v ≤ 1 := by
    have hd := (deleted_shape h s g).2.2.2 v
    by_cases hv : row M v = 0
    · rw [ite_eq_left hv] at hd
      omega
    rw [ite_eq_right hv] at hd
    obtain ⟨w, -, hw⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ w, (M v w).val ≠ 0 from hv)
    obtain ⟨b, hb, hc⟩ := ht v ⟨w, Fin.val_ne_zero_iff.mp hw⟩
    have he : extra (tuple s) v b = 0 := by
      by_contra! hp
      obtain ⟨i, rfl, -⟩ := (extra_pos _ _ _).mp (Nat.pos_of_ne_zero hp)
      exact absurd ((s.1 i).property.symm.trans hc) (by decide : (2 : ℕ) ≠ 1)
    have hpar : p b = some v := by
      have eq := g v b
      split at eq <;> first | assumption | omega
    have hpos : 0 < degree p v := Nat.card_pos_iff.mpr ⟨⟨⟨b, hpar⟩⟩, inferInstance⟩
    omega
  intro i j he
  have hi := bd (tuple s j)
  rw [visits, Nat.card_eq_fintype_card] at hi
  exact congrArg Subtype.val (Fintype.card_le_one_iff.mp hi ⟨i, he⟩ ⟨j, rfl⟩)

private theorem regular_deletion (h : Valid k M) (s : Selection k M)
    (g : Restores M (tuple s) p) (hi : Injective (tuple s)) :
    ∃ c : Code (Fin n) (Index k), c.val = (tuple s, p) := by
  classical
  obtain ⟨hr, hu, hm, hd⟩ := deleted_shape h s g
  refine ⟨⟨(tuple s, p), hi, hr, hu, ?_, ?_⟩, rfl⟩
  · intro i
    have he := hd (tuple s i)
    rw [visits_inj hi, ite_eq_left (Set.mem_range_self i), ite_eq_right (hm i)] at he
    exact Nat.add_right_cancel (show degree p (tuple s i) + 1 = 1 + 1 from he)
  · intro v hv
    have he := hd v
    change v ∉ Set.range (tuple s) at hv
    rw [visits_inj hi, ite_eq_right hv, add_zero] at he
    change degree p v = 0 ∨ degree p v = 2
    split at he <;> simp [he]

/-- The code reconstructed from a tree-child network by a given selection is regular,
without assuming the marks are apart. -/
theorem tc_deletion (h : Valid k M) (ht : TreeChild M) (s : Selection k M) :
    ∃ c : Code (Fin n) (Index k), c.val.1 = tuple s ∧ Restores M c.val.1 c.val.2 := by
  obtain ⟨p, hp⟩ := remove_parents h s
  obtain ⟨c, hc⟩ := regular_deletion h s hp (tc_injective h ht s hp)
  exact ⟨c, by rw [hc], by rw [hc]; exact hp⟩

/-- Every valid matrix with `n + 1 = 2ℓ + 2k` can be reconstructed from a regular code
or from a collision record carrying `ℓ` original leaves. -/
theorem any_deletion (h : Valid k M) (hn : n + 1 = 2 * ℓ + 2 * k) :
    (∃ c : Code (Fin n) (Index k), Restores M c.val.1 c.val.2) ∨
    ∃ z : Collision (Fin n) (Index k) ℓ, Restores M (marks z.2.1.val) z.2.2.val.val := by
  obtain ⟨s⟩ := h.selection
  obtain ⟨p, hp⟩ := remove_parents h s
  by_cases hi : Injective (tuple s)
  · obtain ⟨c, hc⟩ := regular_deletion h s hp hi
    exact .inl ⟨c, by rw [hc]; exact hp⟩
  right
  obtain ⟨hr, hu, hm, hd⟩ := deleted_shape h s hp
  have hs := h.size
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hs
  let L : Leaves (Fin n) ℓ := ⟨univ.filter (fun v => row M v = 0), by omega⟩
  let t : Index k → Inner L := fun i => ⟨tuple s i, by simp [L, hm]⟩
  have ht : ¬ Injective t := fun e => hi fun i j he => e (Subtype.ext he)
  have hdeg (v : Fin n) : degree p v = profile L.val (marks t) v := by
    have hv := hd v
    change degree p v = profile L.val (tuple s) v
    simp only [profile, L, mem_filter, mem_univ, true_and]
    split_ifs at * <;> omega
  exact ⟨⟨L, ⟨t, ht⟩, ⟨p, hr, hdeg⟩, hu⟩, hp⟩

end Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics
