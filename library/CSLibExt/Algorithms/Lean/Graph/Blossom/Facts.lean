/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Blossom.Basic
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.Perm.Subperm
public import Mathlib.Data.List.GetD

/-!
# Basic facts about the blossom algorithm's list operations

Specifications of the small list operations of `Blossom.Defs` (`touches`, `hasEdge`, `exposed`,
`idxOf`, the filters written as folds, `pairsOf`, `contract`), and facts about matchings of edge
lists: uniqueness of the matching edge at a vertex and the count of covered vertices.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Blossom

/-! ### The Boolean tests -/

@[simp] theorem touches_eq_true {x : ℕ} {e : ℕ × ℕ} : touches x e = true ↔ e.1 = x ∨ e.2 = x := by
  simp [touches]

@[simp] theorem isPair_eq_true {u v : ℕ} {e : ℕ × ℕ} :
    isPair u v e = true ↔ e = (u, v) ∨ e = (v, u) := by
  rcases e with ⟨a, b⟩
  simp [isPair]

@[simp] theorem hasEdge_eq_true {E : List (ℕ × ℕ)} {u v : ℕ} :
    hasEdge E u v = true ↔ InM E u v := by
  simp only [hasEdge, List.any_eq_true, isPair_eq_true, InM]
  constructor
  · rintro ⟨e, he, rfl | rfl⟩ <;> simp_all
  · rintro (h | h) <;> exact ⟨_, h, by simp⟩

@[simp] theorem exposed_eq_true {M : List (ℕ × ℕ)} {x : ℕ} :
    exposed M x = true ↔ ¬ Covered M x := by
  simp [exposed, Covered]

@[simp] theorem memV_eq_true {l : List ℕ} {x : ℕ} : memV l x = true ↔ x ∈ l := by
  simp [memV]

theorem eq_or_eq_of_touches {x : ℕ} {e : ℕ × ℕ} (h : e.1 = x ∨ e.2 = x) :
    e = (x, other x e) ∨ e = (other x e, x) := by
  rcases e with ⟨a, b⟩
  simp only [other] at *
  by_cases ha : a = x
  · subst ha; simp
  · simp only [ha, false_or] at h; subst h; simp [ha]

theorem other_of_fst {x y : ℕ} : other x (x, y) = y := by simp [other]

theorem other_of_snd {x y : ℕ} (h : y ≠ x) : other x (y, x) = y := by simp [other, h]

/-! ### Positions -/

-- Either `y` is not in `l` and its position is the length, or the position is an index of `y`.
private theorem idxOf_spec (l : List ℕ) (y : ℕ) :
    idxOf l y = l.length ∧ y ∉ l ∨ idxOf l y < l.length ∧ l.getD (idxOf l y) 0 = y := by
  let f := fun r i => if decide (r = l.length) && decide (l.getD i 0 = y) then i else r
  have key (m : ℕ) (hm : m ≤ l.length) :
      ((List.range m).foldl f l.length = l.length ∧ ∀ i < m, l.getD i 0 ≠ y) ∨
        ((List.range m).foldl f l.length < m ∧
          l.getD ((List.range m).foldl f l.length) 0 = y) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize (List.range m).foldl f l.length = r at ih ⊢
      rw [show f r m = if r = l.length ∧ l.getD m 0 = y then m else r by simp [f]]
      split_ifs with h
      · exact .inr ⟨m.lt_succ_self, h.2⟩
      · rcases ih (by omega) with ⟨hr, hn⟩ | ⟨hr, hy⟩
        · refine .inl ⟨hr, fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          exacts [hn i hi, fun hy => h ⟨hr, hy⟩]
        · exact .inr ⟨by omega, hy⟩
  refine (key _ (Nat.le_refl _)).imp_left fun ⟨h, hn⟩ => ⟨h, fun hy => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  exact hn i hi (List.getD_eq_getElem _ _ hi)

theorem idxOf_le (l : List ℕ) (y : ℕ) : idxOf l y ≤ l.length := by
  have := idxOf_spec l y
  omega

theorem idxOf_lt_of_mem {l : List ℕ} {y : ℕ} (h : y ∈ l) :
    idxOf l y < l.length ∧ l.getD (idxOf l y) 0 = y :=
  (idxOf_spec l y).resolve_left fun h' => h'.2 h

theorem idxOf_eq_length_iff {l : List ℕ} {y : ℕ} : idxOf l y = l.length ↔ y ∉ l := by
  rcases idxOf_spec l y with h | ⟨h1, h2⟩
  · simp [h]
  · refine iff_of_false (Nat.ne_of_lt h1) (not_not.mpr ?_)
    rw [← h2, List.getD_eq_getElem _ _ h1]
    exact List.getElem_mem h1

/-! ### Folds that filter -/

private theorem foldl_filter_append {α β : Type*} (c : α → Bool) (f : α → β) :
    ∀ (l : List α) (acc : List β),
      l.foldl (fun acc e => if c e then acc else acc ++ [f e]) acc =
        acc ++ (l.filter (fun e => !c e)).map f
  | [], acc => by simp
  | a :: l, acc => by
    rw [List.foldl_cons, foldl_filter_append c f l]
    by_cases h : c a <;> simp [h]

theorem dropTouch_eq (x : ℕ) (M : List (ℕ × ℕ)) :
    dropTouch x M = M.filter (fun e => !touches x e) := by
  unfold dropTouch
  exact (foldl_filter_append (touches x) id M []).trans (by simp)

theorem flipPath_eq (P : List ℕ) (M : List (ℕ × ℕ)) :
    flipPath P M = M.filter (fun e => !(memV P e.1 || memV P e.2)) ++ pairsOf P := by
  unfold flipPath
  congr 1
  exact (foldl_filter_append (fun e => memV P e.1 || memV P e.2) id M []).trans
    (by rw [List.nil_append, List.map_id])

theorem contract_eq (C : List ℕ) (E : List (ℕ × ℕ)) :
    contract C E = (E.filter (fun e => !decide (contractV C e.1 = contractV C e.2))).map
      (fun e => (contractV C e.1, contractV C e.2)) := by
  unfold contract
  exact (foldl_filter_append (fun e => decide (contractV C e.1 = contractV C e.2))
    (fun e => (contractV C e.1, contractV C e.2)) E []).trans (by rw [List.nil_append])

theorem mem_contract {C : List ℕ} {E : List (ℕ × ℕ)} {e : ℕ × ℕ} :
    e ∈ contract C E ↔ ∃ f ∈ E, contractV C f.1 ≠ contractV C f.2 ∧
      e = (contractV C f.1, contractV C f.2) := by
  simp [contract_eq, and_assoc, eq_comm (a := e)]

theorem contractV_of_mem {C : List ℕ} {v : ℕ} (h : v ∈ C) : contractV C v = C.getD 0 0 := by
  simp [contractV, h]

theorem contractV_of_not_mem {C : List ℕ} {v : ℕ} (h : v ∉ C) : contractV C v = v := by
  simp [contractV, h]

/-! ### Consecutive pairs -/

@[simp] theorem length_pairsOf (l : List ℕ) : (pairsOf l).length = l.length / 2 := by
  simp [pairsOf]

theorem mem_pairsOf {l : List ℕ} {e : ℕ × ℕ} :
    e ∈ pairsOf l ↔ ∃ j, 2 * j + 1 < l.length ∧ e = (l.getD (2 * j) 0, l.getD (2 * j + 1) 0) := by
  simp only [pairsOf, List.mem_map, List.mem_range]
  exact exists_congr fun j => and_congr ⟨by omega, by omega⟩ eq_comm

/-! ### Matchings -/

theorem disj_symm {e f : ℕ × ℕ} (h : Disj e f) : Disj f e := by
  unfold Disj at *; omega

theorem not_disj_self (e : ℕ × ℕ) : ¬ Disj e e := by
  unfold Disj; omega

instance instSymmDisj : Std.Symm Disj := ⟨fun _ _ h => disj_symm h⟩

theorem IsMatching.disj {E M : List (ℕ × ℕ)} (hM : IsMatching E M) {e f : ℕ × ℕ}
    (he : e ∈ M) (hf : f ∈ M) (hne : e ≠ f) : Disj e f :=
  hM.pairwise.forall he hf hne

theorem IsMatching.ne {E M : List (ℕ × ℕ)} (hM : IsMatching E M) {e : ℕ × ℕ} (he : e ∈ M) :
    e.1 ≠ e.2 :=
  (hM.adj e he).1

-- Two entries of a matching with a common vertex are equal.
theorem IsMatching.eq_of_touch {E M : List (ℕ × ℕ)} (hM : IsMatching E M) {e f : ℕ × ℕ}
    (he : e ∈ M) (hf : f ∈ M) {x : ℕ} (hex : e.1 = x ∨ e.2 = x) (hfx : f.1 = x ∨ f.2 = x) :
    e = f := by
  by_contra hne
  have := hM.disj he hf hne
  unfold Disj at this
  omega

-- The matching partner of a vertex is unique.
theorem IsMatching.partner_unique {E M : List (ℕ × ℕ)} (hM : IsMatching E M) {u v w : ℕ}
    (h1 : InM M u v) (h2 : InM M u w) : v = w := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    have he := Prod.ext_iff.mp (hM.eq_of_touch h1 h2 (x := u) (by simp) (by simp)) <;>
    have hne := hM.ne h1 <;> simp_all

theorem InM.symm {M : List (ℕ × ℕ)} {u v : ℕ} (h : InM M u v) : InM M v u := Or.symm h

theorem InM.covered {M : List (ℕ × ℕ)} {u v : ℕ} (h : InM M u v) : Covered M u :=
  h.elim (fun h => ⟨_, h, Or.inl rfl⟩) (fun h => ⟨_, h, Or.inr rfl⟩)

theorem Adj.symm {E : List (ℕ × ℕ)} {u v : ℕ} (h : Adj E u v) : Adj E v u :=
  ⟨h.1.symm, h.2.symm⟩

theorem Adj.ne {E : List (ℕ × ℕ)} {u v : ℕ} (h : Adj E u v) : u ≠ v := h.1

-- `verts F`: the endpoints of the entries of `F`, `u` then `v` for each entry `(u, v)`.
def verts (F : List (ℕ × ℕ)) : List ℕ := F.flatMap (fun e => [e.1, e.2])

@[simp] theorem length_verts (F : List (ℕ × ℕ)) : (verts F).length = 2 * F.length := by
  induction F with
  | nil => simp [verts]
  | cons e F ih => simp [verts, List.flatMap_cons] at *; omega

theorem mem_verts {F : List (ℕ × ℕ)} {x : ℕ} : x ∈ verts F ↔ Covered F x := by
  simp [verts, Covered, eq_comm]

theorem nodup_verts_of_pairwise {F : List (ℕ × ℕ)} (hp : F.Pairwise Disj)
    (hne : ∀ e ∈ F, e.1 ≠ e.2) : (verts F).Nodup := by
  induction F with
  | nil => simp [verts]
  | cons e F ih =>
    rw [List.pairwise_cons] at hp
    have h1 (x) (hx : x ∈ verts F) : x ≠ e.1 ∧ x ≠ e.2 := by
      obtain ⟨f, hf, hfx⟩ := mem_verts.mp hx
      have := hp.1 f hf; unfold Disj at this; omega
    have hv : verts (e :: F) = e.1 :: e.2 :: verts F := by simp [verts]
    have := ih hp.2 fun f hf => hne f (by simp [hf])
    grind

theorem IsMatching.nodup_verts {E M : List (ℕ × ℕ)} (hM : IsMatching E M) : (verts M).Nodup :=
  nodup_verts_of_pairwise hM.pairwise (fun _ he => hM.ne he)

theorem IsMatching.nodup {E M : List (ℕ × ℕ)} (hM : IsMatching E M) : M.Nodup :=
  hM.pairwise.imp fun {a _} h hab => by subst hab; exact not_disj_self a h

theorem IsMatching.sublist {E M M' : List (ℕ × ℕ)} (hM : IsMatching E M) (h : M'.Sublist M) :
    IsMatching E M' :=
  ⟨fun e he => hM.adj e (h.subset he), hM.pairwise.sublist h⟩

end Cslib.Algorithms.Lean.Blossom
