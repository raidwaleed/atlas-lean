/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DegreeConstrainedSubgraphDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic

/-!
# SAT reduces to DEGREE CONSTRAINED SUBGRAPH

We compose the reduction to exact-size Vertex Cover with a degree-constrained construction.
Each original vertex can retain all its edges or none. A counting vertex enforces the cover size,
and a vertex for each possible pair checks that every original edge meets the cover.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSubgraph

open Cslib.Complexity.Karp SimpleGraph BitstringEncoding ComplexityTheory

/-! ### The incidence graph -/

private abbrev PairIndex (n : ℕ) := Fin (pairs n).length

private def first {n : ℕ} (t : PairIndex n) : Fin n :=
  ⟨((pairs n)[t]).1, by
    have h := mem_pairs.mp (List.getElem_mem (l := pairs n) t.isLt)
    exact h.1.trans h.2⟩

private def second {n : ℕ} (t : PairIndex n) : Fin n :=
  ⟨((pairs n)[t]).2, (mem_pairs.mp (List.getElem_mem (l := pairs n) t.isLt)).2⟩

private theorem first_lt_second {n : ℕ} (t : PairIndex n) : first t < second t :=
  (mem_pairs.mp (List.getElem_mem (l := pairs n) t.isLt)).1

private theorem endpoints_injective (n : ℕ) :
    Function.Injective (fun t : PairIndex n => (first t, second t)) := by
  intro a b h
  apply Fin.ext
  apply (List.Nodup.getElem_inj_iff (pairs_nodup n)).mp
  exact Prod.ext (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h)

private def indexOf {n : ℕ} (i j : Fin n) (h : i < j) : PairIndex n :=
  ⟨(pairs n).idxOf (i.val, j.val),
    List.idxOf_lt_length_of_mem (mem_pairs.mpr ⟨h, j.isLt⟩)⟩

@[simp] private theorem first_indexOf {n : ℕ} (i j : Fin n) (h : i < j) :
    first (indexOf i j h) = i := by
  apply Fin.ext
  exact congrArg Prod.fst
    (List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_pairs.mpr ⟨h, j.isLt⟩)))

@[simp] private theorem second_indexOf {n : ℕ} (i j : Fin n) (h : i < j) :
    second (indexOf i j h) = j := by
  apply Fin.ext
  exact congrArg Prod.snd
    (List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_pairs.mpr ⟨h, j.isLt⟩)))

private def constraints (b : Bool) : List ℕ := if b then [1, 2] else [0, 1, 2]

private def allowed (k n : ℕ) (bs : List Bool) : List (List ℕ) :=
  [k] :: List.replicate n [0, n] ++ List.ofFn (fun t : PairIndex n =>
    constraints (bs[t.val]?.getD false))

private def pairEdges {n : ℕ} (t : PairIndex n) : List (ℕ × ℕ) :=
  [((first t).val + 1, n + 1 + t.val), ((second t).val + 1, n + 1 + t.val)]

private def edges (n : ℕ) : List (ℕ × ℕ) :=
  (List.ofFn fun i : Fin n => (i.val + 1, 0)) ++ (List.ofFn (@pairEdges n)).flatten

private abbrev target (k n : ℕ) (bs : List Bool) : DegreeConstrainedSubgraphInstance :=
  (allowed k n bs, edges n)

@[simp] private theorem allowed_length (k n : ℕ) (bs : List Bool) :
    (allowed k n bs).length = n + 1 + (pairs n).length := by
  simp [allowed, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private abbrev Vertex (k n : ℕ) (bs : List Bool) := Fin (allowed k n bs).length

variable {k n : ℕ} {bs : List Bool}

private def hub (k n : ℕ) (bs : List Bool) : Vertex k n bs :=
  ⟨0, by simp⟩

private def original (i : Fin n) : Vertex k n bs :=
  ⟨i.val + 1, by simp; omega⟩

private def check (t : PairIndex n) : Vertex k n bs :=
  ⟨n + 1 + t.val, by simp⟩

private def originalEmb : Fin n ↪ Vertex k n bs :=
  ⟨original, fun _ _ h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))⟩

@[simp] private theorem original_inj {i j : Fin n} :
    original (k := k) (bs := bs) i = original j ↔ i = j := originalEmb.injective.eq_iff

@[simp] private theorem check_inj {t q : PairIndex n} :
    check (k := k) (bs := bs) t = check q ↔ t = q := by
  simp [check, Fin.ext_iff]

@[simp] private theorem original_ne_hub (i : Fin n) :
    original (k := k) (bs := bs) i ≠ hub k n bs := by simp [original, hub, Fin.ext_iff]

@[simp] private theorem check_ne_hub (t : PairIndex n) :
    check (k := k) (bs := bs) t ≠ hub k n bs := by
  simp [check, hub, Fin.ext_iff]

@[simp] private theorem original_ne_check (i : Fin n) (t : PairIndex n) :
    original (k := k) (bs := bs) i ≠ check t := by
  simp [original, check, Fin.ext_iff]
  omega

@[simp] private theorem hub_ne_original (i : Fin n) :
    hub k n bs ≠ original i := (original_ne_hub i).symm

@[simp] private theorem hub_ne_check (t : PairIndex n) :
    hub k n bs ≠ check t := (check_ne_hub t).symm

@[simp] private theorem check_ne_original (t : PairIndex n) (i : Fin n) :
    check (k := k) (bs := bs) t ≠ original i := (original_ne_check i t).symm

private theorem vertex_cases (v : Vertex k n bs) :
    v = hub k n bs ∨ (∃ i, v = original i) ∨ ∃ t, v = check t := by
  by_cases h : v.val = 0
  · exact Or.inl (Fin.ext h)
  · by_cases hi : v.val ≤ n
    · exact Or.inr (Or.inl ⟨⟨v.val - 1, by omega⟩, Fin.ext (by simp [original]; omega)⟩)
    · have hv := v.isLt.trans_le (allowed_length k n bs).le
      exact Or.inr (Or.inr ⟨⟨v.val - (n + 1), by omega⟩, Fin.ext (by simp [check]; omega)⟩)

private theorem mem_edges (u v : ℕ) :
    (u, v) ∈ edges n ↔ (∃ i : Fin n, u = i.val + 1 ∧ v = 0) ∨
      ∃ t : PairIndex n, (u = (first t).val + 1 ∨ u = (second t).val + 1) ∧
        v = n + 1 + t.val := by
  simp only [edges, List.mem_append, List.mem_ofFn, List.mem_flatten, Prod.mk.injEq]
  constructor
  · rintro (⟨i, rfl, rfl⟩ | ⟨_, ⟨t, rfl⟩, h⟩)
    · exact Or.inl ⟨i, rfl, rfl⟩
    · simp only [pairEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨t, Or.inl rfl, rfl⟩
      · exact Or.inr ⟨t, Or.inr rfl, rfl⟩
  · rintro (⟨i, rfl, rfl⟩ | ⟨t, h | h, rfl⟩)
    · exact Or.inl ⟨i, rfl, rfl⟩
    · exact Or.inr ⟨_, ⟨t, rfl⟩, by simp [pairEdges, h]⟩
    · exact Or.inr ⟨_, ⟨t, rfl⟩, by simp [pairEdges, h]⟩

private theorem edge_sides {u v : ℕ} (h : (u, v) ∈ edges n) :
    0 < u ∧ u ≤ n ∧ (v = 0 ∨ n < v) ∧ v < n + 1 + (pairs n).length := by
  rcases (mem_edges u v).mp h with ⟨i, rfl, rfl⟩ | ⟨t, h | h, rfl⟩
  · have := i.isLt
    omega
  · have := (first t).isLt
    have := t.isLt
    omega
  · have := (second t).isLt
    have := t.isLt
    omega

private theorem edges_nodup (n : ℕ) : (edges n).Nodup := by
  rw [edges, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · exact List.nodup_ofFn.mpr (fun _ _ h => Fin.ext (Nat.succ.inj (congrArg Prod.fst h)))
  · rw [← List.flatMap_id', List.nodup_flatMap]
    constructor
    · rintro _ ht
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp ht
      have h : (first t).val < (second t).val := first_lt_second t
      simp [pairEdges, Nat.ne_of_lt h]
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij e he hf
      rw [List.getElem_ofFn] at he hf
      have ha (t : PairIndex n) (he : e ∈ pairEdges t) : e.2 = n + 1 + t.val := by
        simp only [pairEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> rfl
      have h : n + 1 + i = n + 1 + j := (ha _ he).symm.trans (ha _ hf)
      omega
  · rintro e ha _ hb rfl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨_, h, hm⟩ := List.mem_flatten.mp hb
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp h
    simp only [pairEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

private theorem target_wf (k n : ℕ) (bs : List Bool) : WellFormed (target k n bs) := by
  refine ⟨?_, edges_nodup n, ?_⟩
  · change ∀ D ∈ allowed k n bs, D.Nodup
    intro D hD
    have hD' : D = [k] ∨ (n ≠ 0 ∧ D = [0, n]) ∨
        (∃ t : PairIndex n, constraints (bs[t.val]?.getD false) = D) := by
      simpa [allowed, or_assoc] using hD
    rcases hD' with rfl | ⟨hn, rfl⟩ | ⟨t, rfl⟩
    · simp
    · simp [Ne.symm hn]
    · cases bs[t.val]?.getD false <;> simp [constraints]
  · rintro ⟨u, v⟩ he
    have h := edge_sides he
    simp only [allowed_length]
    refine ⟨by omega, h.2.2.2, by omega, fun hr => ?_⟩
    have := edge_sides hr
    omega

private theorem target_adj (u v : Vertex k n bs) :
    (Graph (target k n bs)).Adj u v ↔
      (∃ i : Fin n, u = original i ∧ v = hub k n bs ∨
        v = original i ∧ u = hub k n bs) ∨
      (∃ t : PairIndex n, (u = original (first t) ∨ u = original (second t)) ∧ v = check t ∨
        (v = original (first t) ∨ v = original (second t)) ∧ u = check t) := by
  change (u ≠ v ∧ ((u.val, v.val) ∈ edges n ∨ (v.val, u.val) ∈ edges n)) ↔ _
  constructor
  · rintro ⟨-, h | h⟩
    · rcases (mem_edges _ _).mp h with ⟨i, hi, hh⟩ | ⟨t, ht, hq⟩
      · exact Or.inl ⟨i, Or.inl ⟨Fin.ext hi, Fin.ext hh⟩⟩
      · exact Or.inr ⟨t, Or.inl ⟨ht.imp Fin.ext Fin.ext, Fin.ext hq⟩⟩
    · rcases (mem_edges _ _).mp h with ⟨i, hi, hh⟩ | ⟨t, ht, hq⟩
      · exact Or.inl ⟨i, Or.inr ⟨Fin.ext hi, Fin.ext hh⟩⟩
      · exact Or.inr ⟨t, Or.inr ⟨ht.imp Fin.ext Fin.ext, Fin.ext hq⟩⟩
  · rintro (⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨t, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩)
    · exact ⟨original_ne_hub i, Or.inl ((mem_edges _ _).mpr (Or.inl ⟨i, rfl, rfl⟩))⟩
    · exact ⟨(original_ne_hub i).symm, Or.inr ((mem_edges _ _).mpr (Or.inl ⟨i, rfl, rfl⟩))⟩
    · rcases h with rfl | rfl
      · exact ⟨original_ne_check _ _, Or.inl ((mem_edges _ _).mpr (Or.inr ⟨t, Or.inl rfl, rfl⟩))⟩
      · exact ⟨original_ne_check _ _, Or.inl ((mem_edges _ _).mpr (Or.inr ⟨t, Or.inr rfl, rfl⟩))⟩
    · rcases h with rfl | rfl
      · exact ⟨(original_ne_check _ _).symm,
          Or.inr ((mem_edges _ _).mpr (Or.inr ⟨t, Or.inl rfl, rfl⟩))⟩
      · exact ⟨(original_ne_check _ _).symm,
          Or.inr ((mem_edges _ _).mpr (Or.inr ⟨t, Or.inr rfl, rfl⟩))⟩

private theorem hub_adj (v : Vertex k n bs) :
    (Graph (target k n bs)).Adj (hub k n bs) v ↔ ∃ i, v = original i := by
  simp [target_adj]

private theorem check_adj (t : PairIndex n) (v : Vertex k n bs) :
    (Graph (target k n bs)).Adj (check t) v ↔
      v = original (first t) ∨ v = original (second t) := by
  simp [target_adj]

private theorem original_adj (i : Fin n) (v : Vertex k n bs) :
    (Graph (target k n bs)).Adj (original i) v ↔ v = hub k n bs ∨
      ∃ t, (i = first t ∨ i = second t) ∧ v = check t := by
  simp [target_adj]

open Classical in
private theorem degree_original (i : Fin n) :
    (Graph (target k n bs)).degree (original i) = n := by
  let G : SimpleGraph (Vertex k n bs) := Graph (target k n bs)
  let f (j : Fin n) : G.neighborSet (original i) :=
    ⟨if h : i < j then check (indexOf i j h) else
      if h' : j < i then check (indexOf j i h') else hub k n bs, by
      change G.Adj _ _
      rw [original_adj]
      split
      · exact Or.inr ⟨_, Or.inl (first_indexOf _ _ _).symm, rfl⟩
      · split
        · exact Or.inr ⟨_, Or.inr (second_indexOf _ _ _).symm, rfl⟩
        · exact Or.inl rfl⟩
  have up (j : Fin n) (hj : i < j) :
      (f j).val = check (indexOf i j hj) := by simp [f, hj]
  have down (j : Fin n) (hj : j < i) :
      (f j).val = check (indexOf j i hj) := by simp [f, hj, not_lt_of_ge hj.le]
  have same : (f i).val = hub k n bs := by simp [f]
  have endIndex (t : PairIndex n) : indexOf (first t) (second t) (first_lt_second t) = t :=
    endpoints_injective n (Prod.ext (first_indexOf _ _ _) (second_indexOf _ _ _))
  have hsurj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    rcases (original_adj i v).mp hv with rfl | ⟨t, ht | ht, rfl⟩
    · exact ⟨i, Subtype.ext same⟩
    · subst i
      exact ⟨second t, Subtype.ext ((up _ (first_lt_second t)).trans (congrArg check (endIndex t)))⟩
    · subst i
      refine ⟨first t, Subtype.ext ?_⟩
      exact (down _ (first_lt_second t)).trans (congrArg check (endIndex t))
  have hinj : Function.Injective f := by
    intro a b hab
    have h := congrArg Subtype.val hab
    rcases lt_trichotomy i a with ha | rfl | ha
    · rw [up a ha] at h
      rcases lt_trichotomy i b with hb | rfl | hb
      · rw [up b hb, check_inj] at h
        simpa using congrArg second h
      · exact (check_ne_hub _ (h.trans same)).elim
      · rw [down b hb, check_inj] at h
        have he : i = b := by simpa using congrArg first h
        exact (ne_of_gt hb he).elim
    · rcases lt_trichotomy i b with hb | rfl | hb
      · rw [same, up b hb] at h
        exact (check_ne_hub _ h.symm).elim
      · rfl
      · rw [same, down b hb] at h
        exact (check_ne_hub _ h.symm).elim
    · rw [down a ha] at h
      rcases lt_trichotomy i b with hb | rfl | hb
      · rw [up b hb, check_inj] at h
        have he : a = i := by simpa using congrArg first h
        exact (ne_of_lt ha he).elim
      · exact (check_ne_hub _ (h.trans same)).elim
      · rw [down b hb, check_inj] at h
        simpa using congrArg first h
  rw [← G.card_neighborSet_eq_degree (original i),
    ← Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Fintype.card_fin]

@[simp] private theorem allowed_hub :
    (allowed k n bs)[hub k n bs] = [k] := rfl

@[simp] private theorem allowed_original (i : Fin n) :
    (allowed k n bs)[original (k := k) (bs := bs) i] = [0, n] := by
  let ds := List.ofFn (fun t : PairIndex n => constraints (bs[t.val]?.getD false))
  have hi : i.val + 1 < ([k] :: (List.replicate n [0, n] ++ ds)).length := by
    simp only [List.length_cons, List.length_append, List.length_replicate]
    have := i.isLt
    omega
  change ([k] :: (List.replicate n [0, n] ++ ds))[i.val + 1]'hi = _
  rw [List.getElem_cons_succ, List.getElem_append_left (by simp)]
  simp

@[simp] private theorem allowed_check (t : PairIndex n) :
    (allowed k n bs)[check (k := k) (bs := bs) t] = constraints (bs[t.val]?.getD false) := by
  change ([k] :: (List.replicate n [0, n] ++ _ : List (List ℕ)))[n + 1 + t.val] = _
  simp only [Nat.add_right_comm n 1 t.val, List.getElem_cons_succ]
  rw [List.getElem_append_right (by simp)]
  simp

open Classical in
private theorem degree_hub (H : SimpleGraph (Vertex k n bs))
    (hH : H ≤ Graph (target k n bs)) (s : Finset (Fin n))
    (hs : ∀ i, H.Adj (hub k n bs) (original i) ↔ i ∈ s) :
    H.degree (hub k n bs) = s.card := by
  have he : H.neighborFinset (hub k n bs) = s.map originalEmb := by
    ext v
    rw [mem_neighborFinset, Finset.mem_map]
    change H.Adj _ v ↔ ∃ i ∈ s, original i = v
    constructor
    · intro hv
      obtain ⟨i, rfl⟩ := (hub_adj v).mp (hH hv)
      exact ⟨i, (hs i).mp hv, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact (hs i).mpr hi
  rw [← H.card_neighborFinset_eq_degree, he, Finset.card_map]

private theorem marked_iff {n : ℕ} {bs : List Bool} (hlen : bs.length = (pairs n).length)
    (t : PairIndex n) :
    (toGraph n bs).Adj (first t) (second t) ↔ bs[t.val]?.getD false = true := by
  have ht := first_lt_second t
  have hidx : indexOf (first t) (second t) ht = t := endpoints_injective n (by simp)
  have hi : (pairs n).idxOf ((first t).val, (second t).val) = t.val :=
    congrArg Fin.val hidx
  have hlt : t.val < bs.length := by simpa only [hlen] using t.isLt
  have hi' : (pairs n).idxOf ((first t).val, (second t).val) < bs.length := by rwa [hi]
  have he := congrArg (fun j => bs[j]?.getD false) hi
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hlt] at he
  change (first t ≠ second t ∧ adjBits n bs (first t).val (second t).val = true) ↔ _
  rw [adjBits_eq_getElem hlen ht (second t).isLt, List.getElem?_eq_getElem hlt]
  simp only [Option.getD_some] at he ⊢
  rw [he]
  exact and_iff_right (ne_of_lt ht)

open Classical in
private theorem feasible_iff (hlen : bs.length = (pairs n).length) :
    DegreeConstrainedSubgraphFeasible (target k n bs) ↔
      ∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bs).IsVertexCover (s : Set (Fin n)) := by
  constructor
  · rintro ⟨H, hH, hd⟩
    let s := Finset.univ.filter fun i : Fin n => H.Adj (hub k n bs) (original i)
    have hs (i : Fin n) : H.Adj (hub k n bs) (original i) ↔ i ∈ s := by simp [s]
    have hk := hd (hub k n bs)
    change H.degree (hub k n bs) ∈ (allowed k n bs)[hub k n bs] at hk
    rw [allowed_hub, List.mem_singleton, degree_hub H hH s hs] at hk
    refine ⟨s, hk, ?_⟩
    have selected (i : Fin n) {v : Vertex k n bs} (hi : H.Adj (original i) v) : i ∈ s := by
      have he := hd (original i)
      change H.degree (original i) ∈ (allowed k n bs)[original (k := k) (bs := bs) i] at he
      rw [allowed_original] at he
      have hp := (H.degree_pos_iff_exists_adj (original i)).mpr ⟨v, hi⟩
      have hn : H.degree (original i) = n := by simpa [ne_of_gt hp] using he
      let G : SimpleGraph (Vertex k n bs) := Graph (target k n bs)
      have hsub : H.neighborFinset (original i) ⊆ G.neighborFinset (original i) := by
        intro x hx
        exact (G.mem_neighborFinset _ _).mpr (hH ((H.mem_neighborFinset _ _).mp hx))
      have hcard : (G.neighborFinset (original i)).card ≤
          (H.neighborFinset (original i)).card := by
        rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, degree_original, hn]
      have hg : G.Adj (original i) (hub k n bs) := (original_adj _ _).mpr (Or.inl rfl)
      have hh : (hub k n bs) ∈ H.neighborFinset (original i) := by
        rw [Finset.eq_of_subset_of_card_le hsub hcard]
        exact (G.mem_neighborFinset _ _).mpr hg
      exact (hs i).mp ((H.mem_neighborFinset _ _).mp hh).symm
    have coverPair (t : PairIndex n) (ht : bs[t.val]?.getD false = true) :
        first t ∈ s ∨ second t ∈ s := by
      have he := hd (check t)
      change H.degree (check t) ∈ (allowed k n bs)[check (k := k) (bs := bs) t] at he
      rw [allowed_check, constraints, ht, ite_eq_left rfl] at he
      have hp : 0 < H.degree (check t) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        omega
      obtain ⟨v, hv⟩ := (H.degree_pos_iff_exists_adj (check t)).mp hp
      rcases (check_adj t v).mp (hH hv) with rfl | rfl
      · exact Or.inl (selected _ hv.symm)
      · exact Or.inr (selected _ hv.symm)
    intro i j hij
    rcases lt_or_gt_of_ne ((toGraph n bs).ne_of_adj hij) with h | h
    · simpa using coverPair (indexOf i j h)
        ((marked_iff hlen _).mp (by simpa using hij))
    · simpa [or_comm] using coverPair (indexOf j i h)
        ((marked_iff hlen _).mp (by simpa using hij.symm))
  · rintro ⟨s, hs, hc⟩
    let G : SimpleGraph (Vertex k n bs) := Graph (target k n bs)
    let H := G ⊓ SimpleGraph.fromRel (fun u _ => ∃ i ∈ s, u = original i)
    have hH : H ≤ G := inf_le_left
    have hadj (i : Fin n) (v : Vertex k n bs) :
        H.Adj (original i) v ↔ G.Adj (original i) v ∧ i ∈ s := by
      change (G.Adj _ _ ∧ (SimpleGraph.fromRel _).Adj _ _) ↔ _
      rw [SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨hg, -, ⟨j, hj, he⟩ | ⟨j, _, rfl⟩⟩
        · exact ⟨hg, (original_inj.mp he).symm ▸ hj⟩
        · rcases (original_adj i _).mp hg with hh | ⟨t, _, hh⟩
          · exact (original_ne_hub _ hh).elim
          · exact (original_ne_check _ _ hh).elim
      · rintro ⟨hg, hi⟩
        exact ⟨hg, G.ne_of_adj hg, Or.inl ⟨i, hi, rfl⟩⟩
    refine ⟨H, hH, ?_⟩
    intro v
    change H.degree v ∈ (allowed k n bs)[v]
    rcases vertex_cases v with rfl | ⟨i, rfl⟩ | ⟨t, rfl⟩
    · rw [allowed_hub, List.mem_singleton, ← hs]
      apply degree_hub H hH
      intro i
      rw [adj_comm, hadj, and_iff_right]
      exact (original_adj _ _).mpr (Or.inl rfl)
    · rw [allowed_original]
      by_cases hi : i ∈ s
      · have he : H.neighborFinset (original i) = G.neighborFinset (original i) := by
          ext w
          simp [mem_neighborFinset, hadj, hi]
        rw [← card_neighborFinset_eq_degree, he, card_neighborFinset_eq_degree, degree_original]
        simp
      · have he : H.neighborFinset (original i) = ∅ := by
          ext w
          simp [mem_neighborFinset, hadj, hi]
        rw [← card_neighborFinset_eq_degree, he]
        simp
    · rw [allowed_check]
      have hsub : H.neighborFinset (check t) ⊆ {original (first t), original (second t)} := by
        intro w hw
        simpa using (check_adj t w).mp (hH ((H.mem_neighborFinset _ _).mp hw))
      have hle : H.degree (check t) ≤ 2 := by
        rw [← card_neighborFinset_eq_degree]
        exact (Finset.card_le_card hsub).trans
          ((Finset.card_insert_le _ _).trans (by simp))
      cases ht : bs[t.val]?.getD false with
      | false => simp [constraints]; omega
      | true =>
        have hmem : first t ∈ s ∨ second t ∈ s := hc ((marked_iff hlen t).mpr ht)
        have hpos : 0 < H.degree (check t) := by
          apply (H.degree_pos_iff_exists_adj (check t)).mpr
          rcases hmem with hm | hm
          · exact ⟨_, ((hadj _ _).mpr ⟨(check_adj t _).mpr (Or.inl rfl) |>.symm, hm⟩).symm⟩
          · exact ⟨_, ((hadj _ _).mpr ⟨(check_adj t _).mpr (Or.inr rfl) |>.symm, hm⟩).symm⟩
        simp [constraints]
        omega

/-! ### Polynomial-time encoding -/

open Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DensestKSubgraph.Internal
open CliqueCorrect (cliqueToDensest edgesOfBits)
open CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyDecode polyEncode polyLengthLe polySize)
open MetaMathlibExt.BinaryNatEncoding (bitEncode_nat)

private theorem poly_id : IsPolyTime (id : Bits → Bits) := polyDecode polyEncode

-- Each counter step releases padding for the emitted record. The guard also
-- bounds the length of a transition on arbitrary bit strings.
private def loopState (p : Polynomial ℕ) (todo ctx out : Bits) : Bits :=
  let m := (delimit todo ++ ctx).length
  delimit todo ++ (delimit ctx ++ (delimit (List.replicate (m * p.eval m) false) ++ out))

private def loopOutput (s : Bits) : Bits := afterFrame (afterFrame (afterFrame s))

private def loopNext (p : Polynomial ℕ) (emit : Bits → Bits) (s : Bits) : Bits :=
  let rest := (firstFrame s).tail
  let ctx := firstFrame (afterFrame s)
  loopState p rest ctx (emit (delimit rest ++ ctx) ++ loopOutput s)

private def loopStep (p : Polynomial ℕ) (emit : Bits → Bits) (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s else
    if (loopNext p emit s).length ≤ s.length then loopNext p emit s else s

private theorem poly_loopState (p : Polynomial ℕ) {todo ctx out : Bits → Bits}
    (ht : IsPolyTime todo) (hc : IsPolyTime ctx) (ho : IsPolyTime out) :
    IsPolyTime (fun s => loopState p (todo s) (ctx s) (out s)) := by
  have h := (polyPack ht hc).comp (polySize (Polynomial.X * p))
  simp only [Function.comp_def, Polynomial.eval_mul, Polynomial.eval_X] at h
  exact polyPack ht (polyPack hc (polyPack h ho))

private theorem poly_loopOutput : IsPolyTime loopOutput :=
  polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)

private theorem loopStep_cons {p : Polynomial ℕ} {emit : Bits → Bits}
    (hb : ∀ s, (emit s).length ≤ p.eval s.length) (b : Bool) (todo ctx out : Bits) :
    loopStep p emit (loopState p (b :: todo) ctx out) =
      loopState p todo ctx (emit (delimit todo ++ ctx) ++ out) := by
  have hn : loopNext p emit (loopState p (b :: todo) ctx out) =
      loopState p todo ctx (emit (delimit todo ++ ctx) ++ out) := by
    simp [loopNext, loopState, loopOutput]
  let a := (delimit todo ++ ctx).length
  let z := (delimit (b :: todo) ++ ctx).length
  have haz : a + 1 ≤ z := by
    simp only [a, z, List.length_append, length_delimit, List.length_cons]
    omega
  have hpad : a * p.eval a + (emit (delimit todo ++ ctx)).length ≤ z * p.eval z := by
    calc
      _ ≤ (a + 1) * p.eval a := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add_left (hb _) _
      _ ≤ _ := Nat.mul_le_mul haz (TM2Composition.eval_mono p (by omega))
  have hlen : (loopState p todo ctx (emit (delimit todo ++ ctx) ++ out)).length ≤
      (loopState p (b :: todo) ctx out).length := by
    simp only [loopState, List.length_append, length_delimit, List.length_replicate]
    dsimp only [a, z] at hpad
    simp only [List.length_append, length_delimit, List.length_cons] at hpad ⊢
    omega
  have hfirst : firstFrame (loopState p (b :: todo) ctx out) = b :: todo := by
    simp [loopState]
  simp [loopStep, hfirst, hn, hlen]

private def counted (emit : Bits → Bits) (ctx : Bits) (i : ℕ) : Bits :=
  emit (delimit (List.replicate i false) ++ ctx)

private theorem loop_iterate {p : Polynomial ℕ} {emit : Bits → Bits}
    (hb : ∀ s, (emit s).length ≤ p.eval s.length) (i : ℕ) (ctx out : Bits) (m : ℕ)
    (hm : i ≤ m) :
    loopOutput ((loopStep p emit)^[m] (loopState p (List.replicate i false) ctx out)) =
      (List.range i).flatMap (counted emit ctx) ++ out := by
  induction i generalizing m out with
  | zero =>
    rw [List.replicate_zero, Function.iterate_fixed (f := loopStep p emit)
      (by simp [loopStep, loopState])]
    simp [loopOutput, loopState]
  | succ i ih =>
    have hm₀ : m ≠ 0 := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm₀
    have h : i ≤ m := by omega
    rw [List.replicate_succ, Function.iterate_succ_apply, loopStep_cons hb, ih _ _ h]
    simp [List.range_succ, counted]

private theorem poly_counted {emit ctx n : Bits → Bits} (he : IsPolyTime emit)
    (hc : IsPolyTime ctx) (hn : IsPolyTime n) :
    IsPolyTime (fun x => (List.range (n x).length).flatMap (counted emit (ctx x))) := by
  obtain ⟨p, hp⟩ := he.length_bound
  have hrest := polyFirstFrame.comp polyTail
  have hctx := polyAfterFrame.comp polyFirstFrame
  have hnext : IsPolyTime (loopNext p emit) :=
    poly_loopState p hrest hctx (polyAppend ((polyPack hrest hctx).comp he) poly_loopOutput)
  have hstep : IsPolyTime (loopStep p emit) := by
    unfold loopStep
    simpa only [Function.comp_def, id_eq, decide_eq_true_eq] using
      (polyIte (polyFirstFrame.comp polyIsEmpty) poly_id
        (polyIte ((polyPair poly_id hnext).comp polyLengthLe) hnext poly_id))
  have hit := hstep.iterate 0 (fun s => by
    simp only [length_bitEncode_bits, loopStep, Nat.add_zero]
    split_ifs <;> omega)
  have hinit := poly_loopState p (hn.comp (polySize Polynomial.X)) hc (polyConst [])
  have h := (hinit.comp hit).comp poly_loopOutput
  convert h using 2 with x
  simp only [Function.comp_apply, Polynomial.eval_X]
  rw [loop_iterate hp _ _ _ _ (by
    simp only [length_bitEncode_bits, loopState, List.length_append, length_delimit,
      List.length_replicate]
    omega), List.append_nil]

private def headerStep (keepHeader : Bool) (reading b : Bool) : Bool × Bits :=
  (reading && b, if keepHeader then (if reading && b then [true] else [])
    else (if reading then [] else [b]))

private def header (keepHeader : Bool) : Bits → Bits :=
  scan (headerStep keepHeader) (fun _ => []) true

private theorem header_spec (keepHeader : Bool) (m : ℕ) (r : Bits) :
    header keepHeader (List.replicate m true ++ false :: r) =
      if keepHeader then List.replicate m true else r := by
  have rest : scan (headerStep keepHeader) (fun _ => []) false r =
      if keepHeader then [] else r := by
    induction r with
    | nil => cases keepHeader <;> rfl
    | cons b r ih => cases keepHeader <;> simp [scan, headerStep, ih]
  induction m with
  | zero => simpa [header, headerStep, scan] using rest
  | succ m ih =>
    cases keepHeader <;> simpa [List.replicate_succ, header, headerStep, scan] using ih

private def allOnes : Bits → Bits := List.map (fun _ => true)

private theorem poly_allOnes : IsPolyTime allOnes := by
  let step (_ : Unit) (_ : Bool) : Unit × Bits := ((), [true])
  have h : allOnes = scan step (fun _ => []) () := by
    funext s
    induction s with
    | nil => rfl
    | cons b s ih => exact congrArg (true :: ·) ih
  rw [h]
  exact polyScan _ _ _

private theorem allOnes_eq (x : Bits) : allOnes x = List.replicate x.length true := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change true :: allOnes x = _
    rw [List.length_cons, List.replicate_succ, ih]

-- The converter writes the unary budget in binary, including on a graph with no vertices.
private theorem poly_lengthNat : IsPolyTime (fun s : Bits => encodeNat s.length) := by
  have h := ((polyAppend poly_allOnes (polyConst [false, false])).comp
    isPolyTime_cliqueToDensest).comp (polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame))
  convert h using 2 with s
  simp only [Function.comp_apply, allOnes_eq]
  change _ = firstFrame (afterFrame (afterFrame (cliqueToDensest (encodeKG s.length 0 []))))
  have h0 : ([] : Bits).length = (pairs 0).length := rfl
  simp only [cliqueToDensest, decodeKG_encodeKG, h0, ↓reduceIte]
  change _ = firstFrame (afterFrame (afterFrame (delimit (encodeNat 0) ++
    (delimit (bitEncode (edgesOfBits 0 [])) ++ (delimit (encodeNat s.length) ++ _)))))
  simp

private theorem poly_add {f g : Bits → ℕ}
    (hf : IsPolyTime (fun s => encodeNat (f s))) (hg : IsPolyTime (fun s => encodeNat (g s))) :
    IsPolyTime (fun s => encodeNat (f s + g s)) := by
  simpa only [decode_encodeNat] using polyEncodeAdd hf hg

private def reencode (a b : Bits) : Bits := delimit (delimit a ++ b)

private theorem poly_reencode {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => reencode (a s) (b s)) := (polyPack ha hb).comp polyDelimit

private def indexCode (s : Bits) : Bits := encodeNat (firstFrame s).length

private theorem poly_indexCode : IsPolyTime indexCode := polyFirstFrame.comp poly_lengthNat

private def hubEdge (s : Bits) : Bits :=
  reencode (encodeNat ((firstFrame s).length + 1)) []

private theorem poly_hubEdge : IsPolyTime hubEdge :=
  poly_reencode (poly_add poly_indexCode (polyConst (encodeNat 1))) (polyConst [])

private def pairPayload (s : Bits) : Bits := frameAt (indexCode s) (afterFrame (afterFrame s))

private theorem poly_pairPayload : IsPolyTime pairPayload :=
  polyFrameAt poly_indexCode (polyAfterFrame.comp polyAfterFrame)

private def pairCode (s : Bits) : Bits :=
  encodeNat (decodeNat (firstFrame (afterFrame s)) + decodeNat (indexCode s))

private theorem poly_pairCode : IsPolyTime pairCode :=
  polyEncodeAdd (polyAfterFrame.comp polyFirstFrame) poly_indexCode

private def incidence (s : Bits) : Bits :=
  reencode (encodeNat (decodeNat (firstFrame (pairPayload s)) + 1)) (pairCode s) ++
    reencode (encodeNat (decodeNat (afterFrame (pairPayload s)) + 1)) (pairCode s)

private theorem poly_incidence : IsPolyTime incidence := by
  have h₁ := polyEncodeAdd (poly_pairPayload.comp polyFirstFrame) (polyConst (encodeNat 1))
  have h₂ := polyEncodeAdd (poly_pairPayload.comp polyAfterFrame) (polyConst (encodeNat 1))
  simp only [Function.comp_def, decode_encodeNat] at h₁ h₂
  exact polyAppend (poly_reencode h₁ poly_pairCode) (poly_reencode h₂ poly_pairCode)

private def coverSize := header true

private def vertexCount : Bits → Bits := header true ∘ header false

private def adjacencyWord : Bits → Bits := header false ∘ header false

private def completeWord (s : Bits) : Bits :=
  coverSize s ++ [false] ++ vertexCount s ++ [false] ++ allOnes (adjacencyWord s)

-- Marking every pair lets the edge-list converter enumerate them in encoding order.
private def pairWord (s : Bits) : Bits :=
  firstFrame (afterFrame (cliqueToDensest (completeWord s)))

private theorem poly_pairWord : IsPolyTime pairWord := by
  have h : ∀ b, IsPolyTime (header b) := fun b => polyScan (headerStep b) _ _
  exact ((polyAppend
    (polyAppend (polyAppend (polyAppend (h true) (polyConst [false])) ((h false).comp (h true)))
      (polyConst [false])) (((h false).comp (h false)).comp poly_allOnes)).comp
        isPolyTime_cliqueToDensest).comp (polyAfterFrame.comp polyFirstFrame)

private theorem complete_edges (es : List (ℕ × ℕ)) :
    markedEdges es (List.replicate es.length true) = es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change e :: markedEdges es (List.replicate es.length true) = e :: es
    rw [ih]

private theorem header_kg (k n : ℕ) (bs : Bits) :
    coverSize (encodeKG k n bs) = List.replicate k true ∧
      vertexCount (encodeKG k n bs) = List.replicate n true ∧
      adjacencyWord (encodeKG k n bs) = bs := by
  simp [coverSize, vertexCount, adjacencyWord, encodeKG, header_spec]

private theorem pairWord_kg {k n : ℕ} {bs : Bits} (hlen : bs.length = (pairs n).length) :
    pairWord (encodeKG k n bs) = bitEncode (pairs n) := by
  obtain ⟨hk, hn, hb⟩ := header_kg k n bs
  unfold pairWord completeWord
  rw [hk, hn, hb, allOnes_eq, hlen]
  simp only [List.append_assoc, List.singleton_append]
  change firstFrame (afterFrame (cliqueToDensest (encodeKG k n _))) = _
  simp only [cliqueToDensest, decodeKG_encodeKG, List.length_replicate, ↓reduceIte]
  change firstFrame (afterFrame (delimit (encodeNat n) ++
    (delimit (bitEncode (edgesOfBits n _)) ++ _))) = _
  simp [edgesOfBits, complete_edges]

private def degreeWord (b : Bool) : Bits := delimit (bitEncode (constraints b))

private def checkDegrees (x : Bits) : Bits :=
  scan (fun (_ : Unit) b => ((), degreeWord b)) (fun _ => []) () x

private theorem checkDegrees_spec (bs : Bits) :
    checkDegrees bs = bitEncode (bs.map constraints) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [checkDegrees, scan, degreeWord, bitEncode_cons, ← ih]

private def rowWord (n : ℕ) : Bits := delimit (false :: delimit (encodeNat n))

private theorem rowWord_spec (n : ℕ) : rowWord n = delimit (bitEncode [0, n]) := by
  rw [bitEncode_cons, bitEncode_cons]
  change _ = delimit (false :: (delimit (encodeNat n) ++ []))
  simp [rowWord]

private def convertCover (s : Bits) : Bits :=
  let k := (coverSize s).length
  let n := (vertexCount s).length
  let ctx := delimit (encodeNat (n + 1)) ++ pairWord s
  let ds := (List.range n).flatMap (counted afterFrame (rowWord n))
  let de := checkDegrees (adjacencyWord s)
  let ss := (List.range n).flatMap (counted hubEdge [])
  let ps := (List.range (adjacencyWord s).length).flatMap (counted incidence ctx)
  delimit (delimit (delimit (encodeNat k)) ++ (ds ++ de)) ++ (ss ++ ps)

private theorem poly_convert : IsPolyTime convertCover := by
  have h : ∀ b, IsPolyTime (header b) := fun b => polyScan (headerStep b) _ _
  have hk : IsPolyTime coverSize := h true
  have hn : IsPolyTime vertexCount := (h false).comp (h true)
  have hb : IsPolyTime adjacencyWord := (h false).comp (h false)
  have hnum := hn.comp poly_lengthNat
  have hctx := polyPack (poly_add hnum (polyConst (encodeNat 1))) poly_pairWord
  have hs := poly_counted poly_hubEdge (polyConst []) hn
  have hp := poly_counted poly_incidence hctx hb
  have hde := hb.comp (polyScan (fun (_ : Unit) b => ((), degreeWord b)) (fun _ => []) ())
  have hrow := (polyPack (polyConst []) (hnum.comp polyDelimit)).comp polyDelimit
  have hds := poly_counted polyAfterFrame hrow hn
  have hdk := ((hk.comp poly_lengthNat).comp polyDelimit).comp polyDelimit
  exact polyPack (polyAppend hdk (polyAppend hds hde)) (polyAppend hs hp)

private theorem frameAt_code (l : List (ℕ × ℕ)) (i : ℕ) (hi : i < l.length) :
    frameAt (encodeNat i) (bitEncode l) = bitEncode l[i] := by
  have h : bitEncode l = ((l.map bitEncode).map delimit).flatten := rfl
  rw [frameAt, h, undelimitBlocks_flatten_delimit]
  simp [decode_encodeNat, List.getD_eq_getElem?_getD, hi]

private theorem counted_incidence (t : PairIndex n) :
    counted incidence (delimit (encodeNat (n + 1)) ++ bitEncode (pairs n)) t.val =
      bitEncode (pairEdges t) := by
  simp only [counted, incidence, pairCode, pairPayload, indexCode, firstFrame_delimit,
    afterFrame_delimit, List.length_replicate, decode_encodeNat, frameAt_code _ _ t.isLt]
  rcases h : (pairs n)[t.val] with ⟨i, j⟩
  change _ = bitEncode [((first t).val + 1, n + 1 + t.val),
    ((second t).val + 1, n + 1 + t.val)]
  have h' : (pairs n)[t] = (i, j) := h
  have he : bitEncode (i, j) = delimit (encodeNat i) ++ encodeNat j := rfl
  have hn : bitEncode ([] : List (ℕ × ℕ)) = [] := rfl
  simp only [he, reencode, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
    first, second, h', bitEncode_cons, hn, List.append_nil]
  rfl

private theorem flatMap_ofFn (f : Fin n → Bits) (g : ℕ → Bits) (h : ∀ i, f i = g i.val) :
    (List.range n).flatMap g = (List.ofFn f).flatten := by
  rw [List.flatMap_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [List.getElem_ofFn, h]

private theorem encode_append {α : Type} [BitstringEncoding α] (a b : List α) :
    bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  simp only [bitEncode_eq_flatMap, List.flatMap_append]

private theorem encode_flatten {α : Type} [BitstringEncoding α] (as : List (List α)) :
    bitEncode as.flatten = (as.map bitEncode).flatten := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [encode_append, ih]

private theorem convert_kg {k n : ℕ} {bs : Bits} (hlen : bs.length = (pairs n).length) :
    convertCover (encodeKG k n bs) = bitEncode (target k n bs) := by
  obtain ⟨hk, hn, hb⟩ := header_kg k n bs
  have hw := pairWord_kg (k := k) hlen
  have hs : (List.range n).flatMap (counted hubEdge []) =
      bitEncode (List.ofFn fun i : Fin n => (i.val + 1, 0)) := by
    have h (i : Fin n) :
        delimit (bitEncode (i.val + 1, (0 : ℕ))) = counted hubEdge [] i.val := by
      simp only [counted, hubEdge, List.length_replicate, firstFrame_delimit]
      rfl
    simpa only [bitEncode_eq_flatMap, List.flatMap_def, List.map_ofFn, Function.comp_def]
      using flatMap_ofFn _ _ h
  have hp : (List.range (pairs n).length).flatMap
      (counted incidence (delimit (encodeNat (n + 1)) ++ bitEncode (pairs n))) =
      bitEncode (List.ofFn (@pairEdges n)).flatten := by
    rw [encode_flatten, List.map_ofFn]
    exact flatMap_ofFn _ _ (fun t => (counted_incidence t).symm)
  have hd : (List.range n).flatMap (counted afterFrame (rowWord n)) =
      bitEncode (List.replicate n [0, n]) := by
    simp only [bitEncode_eq_flatMap, List.flatMap_def, rowWord_spec]
    congr 1
    apply List.ext_getElem (by simp)
    intro j hj hj'
    simp [counted]
  have ha : List.ofFn (fun t : PairIndex n => constraints (bs[t.val]?.getD false)) =
      bs.map constraints := by
    apply List.ext_getElem (by simp [hlen])
    intro j hj hj'
    simp [List.getElem?_eq_getElem (by simpa using hj')]
  unfold convertCover
  simp only [hk, hn, hb, hw, List.length_replicate, hlen, hs, hp, hd, checkDegrees_spec]
  change _ = delimit (bitEncode (allowed k n bs)) ++ bitEncode (edges n)
  simp only [allowed, edges, bitEncode_cons, encode_append, ha]
  have hnil : bitEncode ([] : List ℕ) = [] := rfl
  simp [bitEncode_nat, hnil]

private def coverInput (x : Bits) : Bits := isToVc (flipKG (reduceClique x))

private theorem coverInput_spec (x : Bits) :
    ∃ k n bs, coverInput x = encodeKG k n bs ∧ bs.length = (pairs n).length := by
  have hr : ∃ k n bs, reduceClique x = encodeKG k n bs ∧ bs.length = (pairs n).length := by
    unfold reduceClique
    split
    · exact ⟨_, _, _, rfl, by simp [cliqueBits]⟩
    · exact ⟨1, 0, [], rfl, by simp [pairs]⟩
  obtain ⟨k, n, bs, he, hlen⟩ := hr
  simp only [coverInput, he, flipKG, isToVc, decodeKG_encodeKG]
  split
  · exact ⟨_, _, _, rfl, by simpa using hlen⟩
  · exact ⟨1, 0, [], rfl, by simp [pairs]⟩

private theorem cover_correct (x : Bits) :
    vertexCoverDec (coverInput x) = degreeConstrainedSubgraphDec (convertCover (coverInput x)) := by
  obtain ⟨k, n, bs, he, hlen⟩ := coverInput_spec x
  rw [he, convert_kg hlen]
  apply Bool.eq_iff_iff.mpr
  change kgDec _ _ = true ↔ _
  rw [kgDec_encodeKG_eq_true]
  simp [hlen, degreeConstrainedSubgraphDec, target_wf, feasible_iff hlen]

/-- **SAT reduces to DEGREE CONSTRAINED SUBGRAPH.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Johnson, NP-completeness column (1985), problem [4];
Plesník and Wawruch (1982); Gutin et al. (2012). -/
public theorem satDec_polyManyOneRed_degreeConstrainedSubgraph :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec degreeConstrainedSubgraphDec := by
  refine ⟨convertCover ∘ coverInput,
    (((isPolyTime_reduceClique.comp isPolyTime_flipKG).comp isPolyTime_isToVc).comp poly_convert),
    fun x => ?_⟩
  rw [Function.comp_apply, ← cover_correct, coverInput, ← indSetDec_eq_vertexCoverDec_isToVc,
    ← cliqueDec_eq_indSetDec_flipKG, ← satDec_eq_cliqueDec_reduceClique]

end MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSubgraph
