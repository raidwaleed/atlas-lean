/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# NP membership for FIREFIGHTER on trees of maximum degree three

A certificate lists ranks for the vertices and the vertices to defend, in order. The verifier checks
that the edge list is simple with exactly `n - 1` edges, that no vertex has more than three
neighbours, and that each vertex other than the root has a neighbour of smaller rank. The ranks make
the graph connected, and the edge count then makes it a tree.

The verifier also runs the fire on the listed defences, skipping every entry that is already burning
or is not a vertex. If the edge count is right and the root is a vertex, every list of numbers
therefore runs like some legal strategy. No loop runs up to an unchecked binary number: the vertices
are counted by the edge list.

A legal strategy after which the fire can no longer spread has a prefix with these properties and at
most `n` defences, since otherwise a further vertex would burn in each of the first `n` rounds.
Hence a well-formed and feasible instance has an accepted certificate whose encoded length is at
most quadratic in the length of the encoded instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The certificate check -/

/-- The ranks of the vertices `0, 1, …`, and the vertices to defend in order. -/
private abbrev Cert := List ℕ × List ℕ

private abbrev Linked (i : FirefighterInstance) (u v : ℕ) : Prop :=
  u ≠ v ∧ ((u, v) ∈ i.2.1 ∨ (v, u) ∈ i.2.1)

-- One number more than there are edges, so that no loop runs up to an unchecked binary number.
private def verts (i : FirefighterInstance) : List ℕ := List.range ((0, 0) :: i.2.1).length

/-- One round from the burning vertices `s.1` and the undefended vertices `s.2`: defend `a`, then
let the fire spread. If `a` is burning or is not in `verts i`, nothing changes. -/
private def step (i : FirefighterInstance) (s : List ℕ × List ℕ) (a : ℕ) : List ℕ × List ℕ :=
  if a ∈ s.1 then s else if a ∈ verts i then
    ((verts i).filter fun v => v ∈ s.1 ∨ (v ∈ s.2 ∧ v ≠ a) ∧ ∃ u ∈ verts i, u ∈ s.1 ∧ Linked i u v,
      s.2.filter fun v => v ≠ a)
  else s

/-- The burning and the undefended vertices after the defences `d`, starting from the root. -/
private def run (i : FirefighterInstance) (d : List ℕ) : List ℕ × List ℕ :=
  d.foldl (step i) ((verts i).filter fun v => v = i.2.2.1, verts i)

/-- The edge list is simple with `n - 1` edges, the root is a vertex, and `0 < k`. Each vertex has
at most three neighbours and is the root or has a neighbour of smaller rank, where a missing rank
counts as `0`. -/
private abbrev TreeCheck (i : FirefighterInstance) (rank : List ℕ) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    i.2.1.length + 1 = i.1 ∧ i.2.2.1 < i.1 ∧ 0 < i.2.2.2 ∧ ∀ v ∈ verts i,
      ((verts i).filter fun u => Linked i v u).length ≤ 3 ∧
        (v = i.2.2.1 ∨ ∃ u ∈ verts i, rank.getD u 0 < rank.getD v 0 ∧ Linked i u v)

/-- In `verts i`, with `s.1` burning and `s.2` undefended, at most `k` vertices burn and every
neighbour of a burning vertex is burning or defended. -/
private abbrev FireCheck (i : FirefighterInstance) (s : List ℕ × List ℕ) : Prop :=
  ((verts i).filter fun v => v ∈ s.1).length ≤ i.2.2.2 ∧
    ∀ u ∈ verts i, ∀ v ∈ verts i, u ∈ s.1 → Linked i u v → v ∈ s.1 ∨ v ∉ s.2

private def check (i : FirefighterInstance) (c : Cert) : Bool :=
  decide (TreeCheck i c.1) && decide (FireCheck i (run i c.2))

/-! ### Polynomial time -/

private noncomputable def bound : Polynomial ℕ :=
  3 * ((Polynomial.X + 1) * (2 * (Polynomial.X + 1) + 1)) + 1

private theorem edges_le (i : FirefighterInstance) : i.2.1.length ≤ (bitEncode i).length :=
  (PolyRaw.length_le_encode_list _).trans
    ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))

/-- If `n ≤ m + 1`, a pair of lists, each of at most `n` numbers below `n`, has an encoding of
length at most `bound.eval m`. -/
private theorem encode_le {s : List ℕ × List ℕ} {n m : ℕ} (hn : n ≤ m + 1)
    (h₁ : s.1.length ≤ n ∧ ∀ a ∈ s.1, a < n) (h₂ : s.2.length ≤ n ∧ ∀ a ∈ s.2, a < n) :
    (bitEncode s).length ≤ bound.eval m := by
  have b₁ := bounded_nat_list_encode_length_le s.1 n h₁.1 h₁.2
  have b₂ := bounded_nat_list_encode_length_le s.2 n h₂.1 h₂.2
  have hm : n * (2 * n + 1) ≤ (m + 1) * (2 * (m + 1) + 1) := by gcongr
  rw [PolyRaw.length_encode_prod]
  simp only [bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  omega

private theorem run_sublist (i : FirefighterInstance) (d : List ℕ) :
    (run i d).1.Sublist (verts i) ∧ (run i d).2.Sublist (verts i) := by
  refine List.foldlRecOn (motive := fun s : List ℕ × List ℕ => s.1.Sublist (verts i) ∧
    s.2.Sublist (verts i)) d (step i) ⟨List.filter_sublist, .refl _⟩ fun s hs a _ => ?_
  unfold step
  split_ifs
  exacts [hs, ⟨List.filter_sublist, List.filter_sublist.trans hs.2⟩, hs]

attribute [local fun_prop] PolyRaw.le

@[local fun_prop]
private theorem polyRaw_verts {α : Type} [BitstringEncoding α] {f : α → FirefighterInstance}
    (hf : PolyRaw f) : PolyRaw fun a => verts (f a) :=
  PolyRaw.range_length_comp (l := fun a => (0, 0) :: (f a).2.1) (by fun_prop)

@[local fun_prop]
private theorem polyRaw_run {α : Type} [BitstringEncoding α] {f : α → FirefighterInstance}
    {g : α → List ℕ} (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => run (f a) (g a) := by
  suffices h : PolyRaw fun z : FirefighterInstance × List ℕ => run z.1 z.2 from
    PolyRaw.comp (f := fun a => (f a, g a)) (PolyRaw.pair hf hg) h
  refine PolyRaw.foldl_ctx (f := fun q : (FirefighterInstance × List ℕ) × (List ℕ × List ℕ) × ℕ =>
    step q.1.1 q.2.1 q.2.2) (c := fun z => ((verts z.1).filter fun v => v = z.1.2.2.1, verts z.1))
    (l := Prod.snd) (by fun_prop) PolyRaw.snd ?_ bound fun z j => ?_
  · simp only [step, ne_eq, Bool.decide_and, Bool.decide_or, decide_not, List.decide_exists_mem]
    fun_prop
  · have h := run_sublist z.1 (z.2.take j)
    have small {l : List ℕ} (hl : l.Sublist (verts z.1)) :
        l.length ≤ z.1.2.1.length + 1 ∧ ∀ a ∈ l, a < z.1.2.1.length + 1 :=
      ⟨by simpa [verts] using hl.length_le, fun a ha => by simpa [verts] using hl.subset ha⟩
    exact encode_le (Nat.succ_le_succ ((edges_le z.1).trans (PolyRaw.length_encode_fst_le z)))
      (small h.1) (small h.2)

private theorem polyRaw_check :
    PolyRaw fun z : FirefighterInstance × Cert => check z.1 z.2 := by
  simp only [check, TreeCheck, FireCheck, ne_eq, ← List.dedup_eq_self,
    List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, Bool.decide_or, decide_not]
  simp only [Decidable.imp_iff_not_or, Bool.decide_or, Bool.decide_and, decide_not]
  fun_prop

/-! ### Checking the tree -/

variable {i : FirefighterInstance}

private theorem verts_eq (hn : i.2.1.length + 1 = i.1) :
    verts i = (List.finRange i.1).map Fin.val := by
  simp [verts, hn]

private theorem length_filter (hn : i.2.1.length + 1 = i.1) (p : ℕ → Prop) [DecidablePred p] :
    ((verts i).filter fun v => p v).length = (Finset.univ.filter fun v : Fin i.1 => p v).card := by
  rw [verts_eq hn, List.filter_map, List.length_map]
  rfl

private theorem linked_iff (u v : Fin i.1) : Linked i u v ↔ (Graph i).Adj u v := by
  simp only [Linked, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    ne_eq, Fin.val_inj]

private theorem forall_verts (hn : i.2.1.length + 1 = i.1) {p : ℕ → Prop} :
    (∀ v ∈ verts i, p v) ↔ ∀ v : Fin i.1, p v := by
  simp [verts_eq hn, Fin.forall_iff]

private theorem exists_verts (hn : i.2.1.length + 1 = i.1) {p : ℕ → Prop} :
    (∃ v ∈ verts i, p v) ↔ ∃ v : Fin i.1, p v := by
  simp [verts_eq hn, Fin.exists_iff]

/-- If the edge list has no repeated row, no loop, no row together with its reverse, and all ends
below `n`, then the graph has as many edges as the list has rows. -/
private theorem edge_count (hd : i.2.1.Nodup)
    (he : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) :
    Nat.card (Graph i).edgeSet = i.2.1.length := by
  classical
  have row (e : ℕ × ℕ) (h : e ∈ i.2.1.toFinset) := he e (List.mem_toFinset.mp h)
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, ← List.toFinset_card_of_nodup hd]
  refine (Finset.card_bij (fun e he => s((⟨e.1, (row e he).1⟩ : Fin i.1),
    (⟨e.2, (row e he).2.1⟩ : Fin i.1))) ?_ ?_ ?_).symm
  · intro e he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, ← linked_iff]
    exact ⟨(row e he).2.2.1, .inl (List.mem_toFinset.mp he)⟩
  · intro e he f hf hef
    simp only [Sym2.eq_iff, Fin.mk.injEq] at hef
    rcases hef with h | ⟨ha, hb⟩
    · exact Prod.ext h.1 h.2
    · exact ((row e he).2.2.2 ((show f = (e.2, e.1) from Prod.ext hb.symm ha.symm) ▸
        List.mem_toFinset.mp hf)).elim
  · intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, ← linked_iff] at he
      rcases he.2 with h | h
      · exact ⟨_, List.mem_toFinset.mpr h, rfl⟩
      · exact ⟨_, List.mem_toFinset.mpr h, Sym2.eq_swap⟩

private theorem length_neighbors (hn : i.2.1.length + 1 = i.1) (v : Fin i.1)
    [Fintype ((Graph i).neighborSet v)] :
    ((verts i).filter fun u => Linked i v u).length = (Graph i).degree v := by
  classical
  rw [length_filter hn, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact congrArg _ (Finset.ext fun u => by simp [linked_iff])

private theorem tree_sound {rank : List ℕ} (h : TreeCheck i rank) : WellFormed i := by
  classical
  obtain ⟨he, hn, hr, hk, hv⟩ := h
  simp only [forall_verts hn, exists_verts hn, linked_iff] at hv
  let r : Fin i.1 := ⟨i.2.2.1, hr⟩
  have reach (v : Fin i.1) : (Graph i).Reachable r v := by
    induction v using WellFounded.induction (measure fun v : Fin i.1 => rank.getD v 0).wf with
    | h v ih =>
      rcases (hv v).2 with h | ⟨u, hu, ha⟩
      · rw [show v = r from Fin.ext h]
      · exact (ih u hu).trans ha.reachable
  have : Nonempty (Fin i.1) := ⟨r⟩
  refine ⟨he, SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨⟨fun u v => (reach u).symm.trans (reach v)⟩, ?_⟩, fun v => ?_, hr, hk⟩
  · rw [Nat.card_fin, edge_count he.1 he.2, hn]
  · rw [← length_neighbors hn]
    exact (hv v).1

private theorem tree_complete (h : WellFormed i) : ∃ rank : List ℕ,
    (rank.length ≤ i.1 ∧ ∀ a ∈ rank, a < i.1) ∧ TreeCheck i rank := by
  classical
  obtain ⟨he, ht, hdeg, hr, hk⟩ := h
  have hn := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
  rw [Nat.card_fin, edge_count he.1 he.2] at hn
  refine ⟨List.ofFn fun v => (Graph i).dist ⟨i.2.2.1, hr⟩ v, ⟨by simp, ?_⟩, he, hn, hr, hk, ?_⟩
  · simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
    intro v
    obtain ⟨p, hp⟩ := ht.connected.exists_walk_length_eq_dist ⟨i.2.2.1, hr⟩ v
    simpa [hp] using (p.isPath_of_length_eq_dist hp).length_lt
  · simp only [forall_verts hn, exists_verts hn, linked_iff]
    refine fun v => ⟨by rw [length_neighbors hn]; exact hdeg v, or_iff_not_imp_left.mpr fun h => ?_⟩
    obtain ⟨p, hp, hd⟩ := SimpleGraph.exists_parent ht.connected
      (show v ≠ ⟨i.2.2.1, hr⟩ from fun e => h (congrArg Fin.val e))
    exact ⟨p, by simpa using Nat.lt_of_succ_le hd.le, hp.symm⟩

/-! ### Strategies -/

section Fire
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n} {d e : List (Fin n)}

private def Legal (G : SimpleGraph (Fin n)) (r : Fin n) (d : List (Fin n)) : Prop :=
  ∀ t (h : t < d.length), ¬ Burning G r d t d[t]

private def Stable (G : SimpleGraph (Fin n)) (r : Fin n) (d : List (Fin n)) : Prop :=
  ∀ u v, Burning G r d d.length u → G.Adj u v → Burning G r d d.length v ∨ v ∈ d

private theorem burn_congr {t : ℕ} (h : d.take t = e.take t) (v : Fin n) :
    Burning G r d t v ↔ Burning G r e t v := by
  induction t generalizing v with
  | zero => simp [Burning]
  | succ t ih =>
    have ht : d.take t = e.take t := by
      simpa [List.take_take] using congrArg (List.take t) h
    simp only [Burning, h, ih ht]

private theorem legal_snoc {a : Fin n} :
    Legal G r (d ++ [a]) ↔ Legal G r d ∧ ¬ Burning G r d d.length a := by
  have pre {t : ℕ} (h : t ≤ d.length) (v : Fin n) :
      Burning G r (d ++ [a]) t v ↔ Burning G r d t v :=
    burn_congr (List.take_append_of_le_length h) v
  simp only [Legal, List.length_append, List.length_singleton, Nat.lt_succ_iff_lt_or_eq]
  refine ⟨fun h => ⟨fun t ht => ?_, ?_⟩, fun h t ht => ?_⟩
  · simpa [pre ht.le, ht] using h t (.inl ht)
  · simpa [pre le_rfl] using h _ (.inr rfl)
  · rcases ht with ht | rfl
    · simpa [pre ht.le, ht] using h.1 t ht
    · simpa [pre le_rfl] using h.2

/-- For a legal and stable strategy there is a legal and stable one of at most `n` defences that
burns no other vertices. -/
private theorem exists_short (hl : Legal G r d) (hs : Stable G r d) : ∃ e : List (Fin n),
    e.length ≤ n ∧ Legal G r e ∧ Stable G r e ∧
      ∀ v, Burning G r e e.length v → Burning G r d d.length v := by
  classical
  by_cases hd : d.length ≤ n
  · exact ⟨d, hd, hl, hs, fun _ h => h⟩
  have mono {s t : ℕ} (h : s ≤ t) (v : Fin n) (hv : Burning G r d s v) : Burning G r d t v := by
    induction t, h using Nat.le_induction with
    | base => exact hv
    | succ t _ ih => exact .inl ih
  -- Otherwise no prefix of at most `n` defences is stable, so each of the first `n` rounds burns a
  -- new vertex.
  by_contra! hno
  have grow (t : ℕ) (ht : t < n) : ∃ v, Burning G r d (t + 1) v ∧ ¬ Burning G r d t v := by
    have len : (d.take (t + 1)).length = t + 1 := by simp; omega
    have take {s : ℕ} (h : s ≤ t + 1) (v : Fin n) :
        Burning G r (d.take (t + 1)) s v ↔ Burning G r d s v :=
      burn_congr (by rw [List.take_take, min_eq_left h]) v
    by_contra! same
    obtain ⟨v, hv, hv'⟩ := hno (d.take (t + 1)) (by omega)
      (fun s hs => by
        rw [take (by omega), List.getElem_take]
        exact hl s (by omega))
      (fun u v hu ha => by
        rw [len, take le_rfl] at hu ⊢
        by_cases hd : v ∈ d.take (t + 1)
        · exact .inr hd
        · exact .inl (.inr ⟨hd, u, same u hu, ha⟩))
    rw [len, take le_rfl] at hv
    exact hv' (mono (by omega) v hv)
  have large (t : ℕ) (ht : t ≤ n) : t < (Finset.univ.filter (Burning G r d t)).card := by
    induction t with
    | zero => exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩
    | succ t ih =>
      obtain ⟨v, hv, hv'⟩ := grow t ht
      refine lt_of_le_of_lt (ih (by omega)) (Finset.card_lt_card ⟨fun u hu => ?_, fun h => hv' ?_⟩)
      · simpa using mono t.le_succ u (by simpa using hu)
      · simpa using h (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
  exact (large n le_rfl).not_ge ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))

end Fire

/-! ### Running a strategy -/

/-- A vertex is in `s.1` if and only if it burns after the whole of `d`, and in `s.2` if and only if
`d` does not defend it. -/
private def Tracks (i : FirefighterInstance) (r : Fin i.1) (d : List (Fin i.1))
    (s : List ℕ × List ℕ) : Prop :=
  ∀ v : Fin i.1, (v.val ∈ s.1 ↔ Burning (Graph i) r d d.length v) ∧ (v.val ∈ s.2 ↔ v ∉ d)

variable {r : Fin i.1} {d : List (Fin i.1)} {s : List ℕ × List ℕ}

private theorem tracks_nil (hn : i.2.1.length + 1 = i.1) (hr : i.2.2.1 = r) :
    Tracks i r [] (run i []) := by
  intro v
  simp [run, verts_eq hn, hr, Burning, Fin.val_inj]

private theorem tracks_step (hn : i.2.1.length + 1 = i.1) (h : Tracks i r d s) {a : Fin i.1}
    (ha : ¬ Burning (Graph i) r d d.length a) : Tracks i r (d ++ [a]) (step i s a) := by
  intro v
  have hm : a.val ∈ verts i := by simp [verts, hn]
  have prev (u : Fin i.1) : Burning (Graph i) r (d ++ [a]) d.length u ↔
      Burning (Graph i) r d d.length u := burn_congr (List.take_append_of_le_length le_rfl) u
  have all : (d ++ [a]).take (d.length + 1) = d ++ [a] := List.take_of_length_le (by simp)
  rw [step, ite_eq_right (mt (h a).1.mp ha), ite_eq_left hm]
  simp only [List.length_append, List.length_singleton, Burning, prev, all, List.mem_filter,
    decide_eq_true_eq, exists_verts hn, linked_iff, (h _).1, (h _).2, List.mem_append,
    List.mem_singleton, not_or, ne_eq, Fin.val_inj]
  exact ⟨and_iff_right (by simp [verts, hn]), trivial⟩

/-- If the edge list has `n - 1` rows and the root is the vertex `r`, then every list of numbers
runs like some legal strategy from `r`. -/
private theorem run_sound (hn : i.2.1.length + 1 = i.1) (hr : i.2.2.1 = r) (l : List ℕ) :
    ∃ d, Legal (Graph i) r d ∧ Tracks i r d (run i l) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨[], by simp [Legal], tracks_nil hn hr⟩
  | append_singleton l a ih =>
    obtain ⟨d, hd, ht⟩ := ih
    rw [show run i (l ++ [a]) = step i (run i l) a by simp [run]]
    by_cases ha : a ∈ (run i l).1
    · exact ⟨d, hd, by rwa [step, ite_eq_left ha]⟩
    by_cases hv : a ∈ verts i
    · let b : Fin i.1 := ⟨a, by simpa [verts, hn] using hv⟩
      have hb := mt (ht b).1.mpr ha
      exact ⟨d ++ [b], legal_snoc.mpr ⟨hd, hb⟩, tracks_step hn ht hb⟩
    · exact ⟨d, hd, by rwa [step, ite_eq_right ha, ite_eq_right hv]⟩

private theorem run_complete (hn : i.2.1.length + 1 = i.1) (hr : i.2.2.1 = r)
    (hd : Legal (Graph i) r d) : Tracks i r d (run i (d.map Fin.val)) := by
  induction d using List.reverseRecOn with
  | nil => exact tracks_nil hn hr
  | append_singleton d a ih =>
    obtain ⟨hd, ha⟩ := legal_snoc.mp hd
    simpa [run] using tracks_step hn (ih hd) ha

open Classical in
private theorem fireCheck_iff (hn : i.2.1.length + 1 = i.1) (h : Tracks i r d s) :
    FireCheck i s ↔ (Finset.univ.filter (Burning (Graph i) r d d.length)).card ≤ i.2.2.2 ∧
      Stable (Graph i) r d := by
  simp only [FireCheck, Stable, forall_verts hn, length_filter hn, linked_iff, (h _).1, (h _).2,
    not_not]

/-! ### Membership -/

private theorem sound {c : Cert} (h : check i c = true) : WellFormed i ∧ FirefighterFeasible i := by
  classical
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, hd, ht⟩ := run_sound h.1.2.1 (r := ⟨i.2.2.1, h.1.2.2.1⟩) rfl c.2
  obtain ⟨hb, hs⟩ := (fireCheck_iff h.1.2.1 ht).mp h.2
  exact ⟨tree_sound h.1, h.1.2.2.1, d, hd, hs, by convert hb⟩

private theorem complete (hw : WellFormed i) (hf : FirefighterFeasible i) : ∃ c : Cert,
    check i c = true ∧ (bitEncode c).length ≤ bound.eval (bitEncode i).length := by
  classical
  obtain ⟨rank, hr', ht⟩ := tree_complete hw
  obtain ⟨hr, d, hd, hs, hb⟩ := hf
  obtain ⟨e, hen, he, hes, sub⟩ := exists_short hd hs
  refine ⟨(rank, e.map Fin.val), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨ht, (fireCheck_iff ht.2.1 (run_complete ht.2.1 rfl he)).mpr ⟨?_, hes⟩⟩
    exact (Finset.card_le_card (Finset.monotone_filter_right _ fun v _ => sub v)).trans
      (by convert hb)
  · exact encode_le (ht.2.1 ▸ Nat.succ_le_succ (edges_le i)) hr' ⟨by simpa using hen, by simp⟩

/-- **FIREFIGHTER on trees of maximum degree three belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem firefighterMaxDegreeThreeTree_mem_NP :
    firefighterMaxDegreeThreeTreeDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (α := FirefighterInstance) (β := Cert) ?_ ?_ ?_ ?_
    (P := fun i => WellFormed i ∧ FirefighterFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ h => sound h) bound fun i h => complete h.1 h.2
  iterate 2
    · repeat first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
    · repeat first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · cases h : bitDecode (α := FirefighterInstance) x <;>
      simp [firefighterMaxDegreeThreeTreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree
