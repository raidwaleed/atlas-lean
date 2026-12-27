/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics.ParentChoices

/-!
# Separated marks and the full reconstruction fiber

For positive `k`, separation guarantees a valid tree-child reconstruction. The converse
need not hold: the fiber of a tree-child matrix counts every regular code restoring it,
good or not.
-/

@[expose] public noncomputable section
namespace Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics
open WantedExt.Biology.GeneralPhylogeneticNetworkCountWanted Function Finset Relation

/-- Regular codes with paired marks for `k` arcs on `n` vertices. -/
abbrev Regular (k n : ℕ) := Code (Fin n) (Index k)

/-- Every two distinct marks are incomparable and have different parents. -/
def Good {I V : Type} (c : Code V I) : Prop :=
  ∀ i j, i ≠ j → Apart c.val.2 (c.val.1 i) (c.val.1 j)

/-- The regular codes that reconstruct a specified matrix, with no separation condition. -/
abbrev Fiber (k : ℕ) {n : ℕ} (M : NetworkMatrix n) :=
  {c : Regular k n // Restores M c.val.1 c.val.2}

variable {n k : ℕ} {M : NetworkMatrix n} {c : Regular k n}

private theorem head_inj (c : Regular k n) : Injective (fun i => c.val.1 (.inl i)) :=
  fun _ _ h => Sum.inl.inj (c.property.1 h)

private theorem head_iff (g : Restores M c.val.1 c.val.2)
    (hr : ∀ v, c.val.2 v = none → col M v = 0) (v : Fin n) :
    col M v = 2 ↔ v ∈ Set.range (fun i => c.val.1 (.inl i)) := by
  classical
  have he := g.col_eq v
  rw [visits_inj (head_inj c)] at he
  by_cases h : c.val.2 v = none
  · have := hr v h
    rw [ite_eq_left h] at he
    split at he <;> simp_all
  · rw [ite_eq_right h] at he
    rw [he]
    split <;> simp_all

private theorem selected (h : Valid k M) (g : Restores M c.val.1 c.val.2) :
    ∃ s : Selection k M, c.val.1 = tuple s := by
  have hr (v : Fin n) (hv : c.val.2 v = none) : col M v = 0 := by
    obtain ⟨r, hr, -⟩ := h.root
    have hp : c.val.2 r = none := by
      by_contra hn
      have he := g.col_eq r
      rw [ite_eq_right hn] at he
      omega
    exact (c.property.2.2.1.unique hv hp).symm ▸ hr
  have he := head_iff g hr
  let e : Fin k ≃ Heads M := by
    refine Equiv.ofBijective (fun i => ⟨c.val.1 (.inl i), (he _).2 ⟨i, rfl⟩⟩) ⟨?_, ?_⟩
    · exact fun _ _ hij => head_inj c (congrArg Subtype.val hij)
    · intro b
      obtain ⟨i, hi⟩ := (he _).mp b.property
      exact ⟨i, Subtype.ext hi⟩
  have tail (i : Fin k) : M (c.val.1 (.inr i)) (e i).val ≠ 0 := by
    rw [← Fin.val_ne_zero_iff, g]
    have hx : 0 < extra c.val.1 (c.val.1 (.inr i)) (e i).val :=
      (extra_pos _ _ _).mpr ⟨i, rfl, rfl⟩
    omega
  let t : ∀ b : Heads M, Parents M b.val := fun b =>
    ⟨c.val.1 (.inr (e.symm b)), by simpa only [e.apply_symm_apply] using tail (e.symm b)⟩
  refine ⟨⟨e, t⟩, funext ?_⟩
  rintro (i | i)
  · rfl
  · change c.val.1 (.inr i) = c.val.1 (.inr (e.symm (e i)))
    rw [e.symm_apply_apply]

/-- A tree-child matrix of a valid network is reconstructed by exactly `2^k k!` regular
codes: the choice of an order and one parent per head. -/
theorem card_fiber (h : Valid k M) (ht : TreeChild M) :
    Nat.card (Fiber k M) = 2 ^ k * k.factorial := by
  choose f hf using tc_deletion h ht
  let F : Selection k M → Fiber k M := fun s => ⟨f s, (hf s).2⟩
  rw [← card_selection h ht]
  symm
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
  · intro s t e
    exact tuple_injective ((hf s).1.symm.trans ((congrArg (fun x => x.val.val.1) e).trans (hf t).1))
  · rintro ⟨d, hd⟩
    obtain ⟨s, hs⟩ := selected h hd
    have he := (hf s).1.trans hs.symm
    have hg := (hf s).2
    rw [he] at hg
    exact ⟨s, Subtype.ext (Subtype.ext (Prod.ext he (hg.parent hd)))⟩

private theorem restore_exists (c : Regular k n) : ∃ M, Restores M c.val.1 c.val.2 := by
  classical
  have bound (u v : Fin n) : extra c.val.1 u v ≤ 1 := by
    have he := single_le_sum (f := fun x => extra c.val.1 x v) (fun _ _ => Nat.zero_le _)
      (mem_univ u)
    rw [extra_col, visits_inj (head_inj c)] at he
    split at he <;> omega
  exact ⟨fun u v => ⟨(if c.val.2 v = some u then 1 else 0) + extra c.val.1 u v, by
    have := bound u v
    split <;> omega⟩, fun _ _ => rfl⟩

private theorem reach_root (c : Regular k n) {r : Fin n} (hr : c.val.2 r = none) (v : Fin n) :
    ReflTransGen (fun x y => c.val.2 x = some y) v r := by
  obtain ⟨f, hf⟩ := c.property.2.1
  induction v using (measure f).wf.induction with
  | h v ih =>
    cases hv : c.val.2 v with
    | none => rw [c.property.2.2.1.unique hv hr]
    | some u => exact .head hv (ih u (hf u v hv))

private theorem unmarked_root (hk : 1 ≤ k) (hc : Good c) {r : Fin n} (hr : c.val.2 r = none) :
    r ∉ Set.range c.val.1 ∧ degree c.val.2 r = 2 := by
  let i : Fin k := ⟨0, hk⟩
  have hn : r ∉ Set.range c.val.1 := by
    rintro ⟨j, rfl⟩
    rcases j with j | j
    · exact (hc (.inr i) (.inl j) (by simp)).1 (reach_root c hr _)
    · exact (hc (.inl i) (.inr j) (by simp)).1 (reach_root c hr _)
  have ht := reach_root c hr (c.val.1 (.inl i))
  obtain ⟨v, -, hv⟩ := ht.cases_tail.resolve_left (fun e => hn ⟨_, e.symm⟩)
  have hpos : 0 < degree c.val.2 r := Nat.card_pos_iff.mpr ⟨⟨⟨v, hv⟩⟩, inferInstance⟩
  exact ⟨hn, (c.property.2.2.2.2 r hn).resolve_left hpos.ne'⟩

private theorem root_col (hk : 1 ≤ k) (hc : Good c) (g : Restores M c.val.1 c.val.2) (v : Fin n) :
    c.val.2 v = none ↔ col M v = 0 := by
  classical
  rw [g.col_eq v, visits_inj (head_inj c)]
  by_cases h : c.val.2 v = none
  · have hn : v ∉ Set.range (fun i => c.val.1 (.inl i)) := by
      rintro ⟨i, hi⟩
      exact (unmarked_root hk hc h).1 ⟨.inl i, hi⟩
    simp [h, hn]
  · simp [h]

private theorem augment {V : Type} (T E : V → V → Prop)
    (hT : ∀ v, ¬ TransGen T v v)
    (hE : ∀ a b c d, E a b → E c d → ¬ ReflTransGen T b c) :
    ∀ v, ¬ TransGen (fun x y => T x y ∨ E x y) v v := by
  let R : V → V → Prop := fun x y => T x y ∨ E x y
  have trail : ∀ {x y}, TransGen R x y → TransGen T x y ∨
      ∃ a b, ReflTransGen T x a ∧ E a b ∧ ReflTransGen T b y := by
    intro x y h
    induction h with
    | single e =>
      rcases e with e | e
      · exact .inl (.single e)
      · exact .inr ⟨_, _, .refl, e, .refl⟩
    | tail _ e ih =>
      rcases ih with H | ⟨a, b, ha, hb, hpath⟩ <;> rcases e with e | e
      · exact .inl (H.tail e)
      · exact .inr ⟨_, _, H.to_reflTransGen, e, .refl⟩
      · exact .inr ⟨a, b, ha, hb, hpath.tail e⟩
      · exact (hE _ _ _ _ hb e hpath).elim
  intro v h
  rcases trail h with path | ⟨a, b, ha, hb, hpath⟩
  · exact hT v path
  · exact hE _ _ _ _ hb hb (hpath.trans ha)

private theorem acyclic (hc : Good c) (g : Restores M c.val.1 c.val.2) :
    ∀ v, ¬ TransGen (fun a b => M a b ≠ 0) v v := by
  let T := fun u v => c.val.2 v = some u
  let E := fun u v => 0 < extra c.val.1 u v
  have ht (v : Fin n) : ¬ TransGen T v v := by
    obtain ⟨r, hr⟩ := c.property.2.1
    have hlt {a b : Fin n} (e : TransGen T a b) : r a < r b := by
      induction e with
      | single e => exact hr _ _ e
      | tail _ e ih => exact ih.trans (hr _ _ e)
    exact fun e => (lt_irrefl _) (hlt e)
  have he (a b d e : Fin n) (h₁ : E a b) (h₂ : E d e) : ¬ ReflTransGen T b d := by
    obtain ⟨i, rfl, -⟩ := (extra_pos _ _ _).mp h₁
    obtain ⟨j, -, rfl⟩ := (extra_pos _ _ _).mp h₂
    exact fun h => (hc (.inr j) (.inl i) (by simp)).1 (reflTransGen_swap.mp h)
  have sub (u v : Fin n) (h : M u v ≠ 0) : T u v ∨ E u v := by
    rw [← Fin.val_ne_zero_iff, g] at h
    unfold T E
    split at h
    · exact .inl (by assumption)
    · exact .inr (by omega)
  exact fun v h => augment T E ht he v (TransGen.mono sub _ _ h)

private theorem vertex_types (hk : 1 ≤ k) (hc : Good c) (g : Restores M c.val.1 c.val.2)
    (v : Fin n) : (col M v = 0 ∧ row M v = 2) ∨ (col M v = 1 ∧ row M v = 0) ∨
      (col M v = 1 ∧ row M v = 2) ∨ (col M v = 2 ∧ row M v = 1) := by
  classical
  have hv := visits_tuple c.val.1 v
  rw [visits_inj c.property.1] at hv
  have hr := g.row_eq v
  have hd := g.col_eq v
  by_cases hm : v ∈ Set.range c.val.1
  · rw [ite_eq_left hm] at hv
    have hn : c.val.2 v ≠ none := fun h => (unmarked_root hk hc h).1 hm
    rw [ite_eq_right hn] at hd
    obtain ⟨i, hi⟩ := hm
    have he : degree c.val.2 v = 1 := hi ▸ c.property.2.2.2.1 i
    omega
  · rw [ite_eq_right hm] at hv
    by_cases h : c.val.2 v = none
    · have := (unmarked_root hk hc h).2
      rw [ite_eq_left h] at hd
      omega
    · have := c.property.2.2.2.2 v hm
      rw [ite_eq_right h] at hd
      omega

private theorem tree_child (hk : 1 ≤ k) (hc : Good c) (g : Restores M c.val.1 c.val.2) :
    TreeChild M := by
  classical
  rintro v ⟨u, hu⟩
  have pos : 0 < degree c.val.2 v := by
    by_cases hm : v ∈ Set.range c.val.1
    · obtain ⟨i, rfl⟩ := hm
      rw [c.property.2.2.2.1]
      decide
    have hv := visits_tuple c.val.1 v
    rw [visits_inj c.property.1, ite_eq_right hm] at hv
    have := le_row M v u
    rw [g.row_eq] at this
    omega
  by_contra! hn
  have marked (w : Fin n) (hw : c.val.2 w = some v) : ∃ i, c.val.1 i = w := by
    have he : M v w ≠ 0 := by rw [← Fin.val_ne_zero_iff, g, ite_eq_left hw]; omega
    have hne : col M w ≠ 1 := hn w he
    have hcol : col M w = 2 := by
      have := le_col M v w
      have := vertex_types hk hc g w
      omega
    obtain ⟨i, hi⟩ := (head_iff g (fun x => (root_col hk hc g x).mp) w).mp hcol
    exact ⟨.inl i, hi⟩
  have uniq : degree c.val.2 v = 1 := by
    obtain ⟨⟨w⟩, -⟩ := Nat.card_pos_iff.mp pos
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨w, fun y => ?_⟩
    obtain ⟨i, hi⟩ := marked y.val y.property
    obtain ⟨j, hj⟩ := marked w.val w.property
    by_cases h : i = j
    · subst j
      exact Subtype.ext (hi.symm.trans hj)
    · exact ((hc i j h).2.2 (by rw [hi, hj, y.property, w.property])).elim
  have hm : v ∈ Set.range c.val.1 := by
    by_contra h
    have := c.property.2.2.2.2 v h
    omega
  obtain ⟨i, rfl⟩ := hm
  obtain ⟨⟨w⟩, -⟩ := Nat.card_pos_iff.mp pos
  obtain ⟨j, hj⟩ := marked w.val w.property
  have he : c.val.2 (c.val.1 j) = some (c.val.1 i) := hj.symm ▸ w.property
  by_cases h : j = i
  · subst j
    obtain ⟨r, hr⟩ := c.property.2.1
    exact (lt_irrefl _) (hr _ _ he)
  exact (hc j i h).1 (.single he)

/-- For positive `k`, a regular code with all marks apart reconstructs a valid tree-child
matrix on the same labels. -/
theorem good_matrix (hk : 1 ≤ k) (hc : Good c) :
    ∃ M : NetworkMatrix n, (Valid k M ∧ TreeChild M) ∧ Restores M c.val.1 c.val.2 := by
  obtain ⟨M, g⟩ := restore_exists c
  have hr := root_col hk hc g
  refine ⟨M, ⟨⟨acyclic hc g, ?_, vertex_types hk hc g, ?_⟩, tree_child hk hc g⟩, g⟩
  · simp_rw [← hr]
    exact c.property.2.2.1
  · have he := head_iff g (fun v => (hr v).mp)
    rw [Nat.card_congr (Equiv.subtypeEquivRight he)]
    exact (Set.ncard_range_of_injective (head_inj c)).trans (Nat.card_fin k)

end Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics
