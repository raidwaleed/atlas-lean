/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IsomorphicSpanningTreeDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# ISOMORPHIC SPANNING TREE belongs to NP

Check both edge lists and require equal vertex counts. The pattern must have one fewer edge
than vertices. To certify connectivity, give each vertex a rank and require every vertex other
than zero to have a neighbor of smaller rank. A connected pattern admits the distances to zero
as ranks. A permutation of the vertices must carry every pattern edge to a host edge.

The verifier enumerates vertices using the length of the proposed permutation, not a binary
vertex count. For a yes-instance the permutation and distance lists we construct have length
one more than the number of pattern edges, and their entries are below the vertex count.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTree

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Edges := List (ℕ × ℕ)

private abbrev Valid (n : ℕ) (es : Edges) : Prop :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es

private abbrev Listed (es : Edges) (u v : ℕ) : Prop := (u, v) ∈ es ∨ (v, u) ∈ es

/-! ### Checking the pattern -/

/-- For in-range endpoints without loops, duplicates or reversed pairs, entries count
undirected edges exactly. -/
private theorem edge_count {n : ℕ} {ts : Edges} (h : Valid n ts) :
    Nat.card (edgeGraph n ts).edgeSet = ts.length := by
  let s : Set (ℕ × ℕ) := ↑ts.toFinset
  have mem (e : ℕ × ℕ) : e ∈ s ↔ e ∈ ts := List.mem_toFinset
  have hs : s.ncard = ts.length := by
    rw [show s = ↑ts.toFinset from rfl, Set.ncard_coe_finset, List.toFinset_card_of_nodup h.1]
  rw [Nat.card_coe_set_eq, ← hs]
  symm
  refine Set.ncard_congr (fun e he =>
    s((⟨e.1, (h.2 e ((mem e).mp he)).1⟩ : Fin n), ⟨e.2, (h.2 e ((mem e).mp he)).2.1⟩)) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeSet]
    exact ⟨fun eq => (h.2 e ((mem e).mp he)).2.2.1 (congrArg Fin.val eq), Or.inl ((mem e).mp he)⟩
  · intro a b ha hb eq
    simp only [Sym2.eq_iff, Fin.mk.injEq] at eq
    rcases eq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Prod.ext h₁ h₂
    · have he : b = (a.2, a.1) := Prod.ext h₂.symm h₁.symm
      exact ((h.2 a ((mem a).mp ha)).2.2.2 (he ▸ ((mem b).mp hb))).elim
  · rintro ⟨u, v⟩ huv
    change _ ≠ _ ∧ ((u.val, v.val) ∈ ts ∨ (v.val, u.val) ∈ ts) at huv
    rcases huv.2 with he | he
    · exact ⟨_, (mem _).mpr he, rfl⟩
    · exact ⟨_, (mem _).mpr he, Sym2.eq_swap⟩

private theorem pattern_iff {n : ℕ} {ts : Edges} (h : Valid n ts) :
    (edgeGraph n ts).IsTree ↔ (edgeGraph n ts).Connected ∧ ts.length + 1 = n := by
  rw [SimpleGraph.isTree_iff_connected_and_card, edge_count h, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private abbrev Descends (n : ℕ) (ts : Edges) (d : List ℕ) : Prop :=
  ∀ u ∈ List.range n, u = 0 ∨ ∃ v ∈ List.range n,
    Listed ts u v ∧ d.getD v 0 < d.getD u 0

private theorem connected_of_descends {n : ℕ} {ts : Edges} {d : List ℕ} (hn : 0 < n)
    (hd : Descends n ts d) : (edgeGraph n ts).Connected := by
  let root : Fin n := ⟨0, hn⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨root, fun u => ?_⟩
  induction u using (measure fun v : Fin n => d.getD v.val 0).wf.induction with
  | h u ih =>
    rcases hd u.val (List.mem_range.mpr u.isLt) with hu | ⟨v, hv, he, hlt⟩
    · rw [show u = root from Fin.ext hu]
    · let w : Fin n := ⟨v, List.mem_range.mp hv⟩
      have hadj : (edgeGraph n ts).Adj u w := by
        refine ⟨fun eq => ?_, he⟩
        exact hlt.ne (congrArg (fun i : Fin n => d.getD i.val 0) eq.symm)
      exact (ih w hlt).trans hadj.symm.reachable

private def table {n : ℕ} (f : Fin n → Fin n) := List.ofFn fun i => (f i).val

private theorem lookup_table {n : ℕ} (f : Fin n → Fin n) (v : Fin n) :
    (table f).getD v.val 0 = (f v).val := by
  rw [table, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem table_lt {n : ℕ} (f : Fin n → Fin n) : ∀ a ∈ table f, a < n := by
  intro a ha
  obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
  exact (f v).isLt

private theorem table_length {n : ℕ} (f : Fin n → Fin n) :
    (bitEncode (table f)).length ≤ n * (2 * n + 1) :=
  bounded_nat_list_encode_length_le _ _ (by simp [table]) (table_lt f)

private theorem ranks_of_connected {n : ℕ} {ts : Edges} (hc : (edgeGraph n ts).Connected) :
    ∃ d : Fin n → Fin n, Descends n ts (table d) := by
  let root : Fin n := ⟨0, Fin.pos_iff_nonempty.mpr hc.nonempty⟩
  have bound (u : Fin n) : (edgeGraph n ts).dist u root < n := by
    obtain ⟨p, hp, hlen⟩ := hc.exists_path_of_dist u root
    simpa only [hlen, Fintype.card_fin] using hp.length_lt
  let d : Fin n → Fin n := fun u => ⟨(edgeGraph n ts).dist u root, bound u⟩
  refine ⟨d, fun i hi => ?_⟩
  let u : Fin n := ⟨i, List.mem_range.mp hi⟩
  by_cases h : u = root
  · exact Or.inl (congrArg Fin.val h)
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u root
  have hne := p.not_nil_of_ne h
  refine Or.inr ⟨p.snd.val, List.mem_range.mpr p.snd.isLt, (p.adj_snd hne).2, ?_⟩
  change (table d).getD p.snd.val 0 < (table d).getD u.val 0
  rw [lookup_table, lookup_table]
  exact (SimpleGraph.dist_le p.tail).trans_lt
    (Nat.lt_of_succ_le (p.length_tail_add_one hne |>.trans hp).le)

/-! ### Embedding the pattern -/

private abbrev Fits (es ts : Edges) (f : List ℕ) : Prop :=
  ∀ e ∈ ts, Listed es (f.getD e.1 0) (f.getD e.2 0)

private theorem fits_of_feasible {n : ℕ} {es ts : Edges} (hw : Valid n ts)
    (hf : IsomorphicSpanningTreeFeasible (n, es, n, ts)) :
    ∃ f : Fin n ≃ Fin n, Fits es ts (table f) := by
  obtain ⟨H, hle, -, ⟨iso⟩⟩ := hf
  let f : Fin n ≃ Fin n := iso.symm.toEquiv
  refine ⟨f, fun e he => ?_⟩
  obtain ⟨ha, hb, hne, -⟩ := hw.2 _ he
  let u : Fin n := ⟨e.1, ha⟩
  let v : Fin n := ⟨e.2, hb⟩
  have hadj : (edgeGraph n ts).Adj u v := ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
  have hg : (edgeGraph n es).Adj (f u) (f v) := hle (iso.symm.map_adj_iff.mpr hadj)
  change Listed es ((table f).getD u.val 0) ((table f).getD v.val 0)
  rw [lookup_table, lookup_table]
  exact hg.2

private theorem feasible_of_fits {n : ℕ} {es ts : Edges} {f : List ℕ}
    (ht : (edgeGraph n ts).IsTree) (hl : f.length = n) (hd : f.Nodup)
    (hb : ∀ a ∈ f, a < n) (hf : Fits es ts f) : IsomorphicSpanningTreeFeasible (n, es, n, ts) := by
  subst n
  let F : Fin f.length → Fin f.length := fun i => ⟨f.get i, hb _ (List.get_mem _ _)⟩
  have inj : Function.Injective F := fun _ _ h =>
    (List.nodup_iff_injective_get.mp hd) (congrArg Fin.val h)
  let e := Equiv.ofBijective F (Finite.injective_iff_bijective.mp inj)
  have step {u v : Fin f.length} (h : (edgeGraph f.length ts).Adj u v) :
      (edgeGraph f.length es).Adj (e u) (e v) := by
    have he : Listed es (f.getD u.val 0) (f.getD v.val 0) := by
      rcases h.2 with huv | hvu
      · exact hf _ huv
      · exact (hf _ hvu).symm
    rw [List.getD_eq_getElem _ _ u.isLt, List.getD_eq_getElem _ _ v.isLt] at he
    exact ⟨fun eq => h.ne (e.injective eq), he⟩
  let iso := SimpleGraph.Iso.comap e.symm (edgeGraph f.length ts)
  refine ⟨_, ?_, iso.isTree_iff.mpr ht, ⟨iso⟩⟩
  intro u v huv
  have he : (edgeGraph f.length es).Adj (e (e.symm u)) (e (e.symm v)) := step huv
  simpa [Graph] using he

/-! ### The typed verifier -/

private def check (z : IsomorphicSpanningTreeInstance × List ℕ × List ℕ) : Bool :=
  let n := z.1.1
  let es := z.1.2.1
  let m := z.1.2.2.1
  let ts := z.1.2.2.2
  let f := z.2.1
  let d := z.2.2
  decide (n = m ∧ Valid n es ∧ Valid n ts ∧ ts.length + 1 = n) &&
    decide (f.length = n ∧ f.Nodup ∧ ∀ a ∈ f, a < n) &&
    decide (Descends f.length ts d) && decide (Fits es ts f)

private theorem polyCheck : PolyRaw check := by
  unfold check
  simp only [Valid, Descends, Fits, Listed, ← List.dedup_eq_self, ne_eq, List.decide_forall_mem,
    List.decide_exists_mem, Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

/-- **ISOMORPHIC SPANNING TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem isomorphicSpanningTree_mem_NP :
    isomorphicSpanningTreeDec ∈ Cslib.Complexity.NP := by
  have ce := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have de := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have ci : PolyCanonical IsomorphicSpanningTreeInstance := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod ce (polyCanonical_prod polyCanonical_nat ce))
  have di : PolyDecodable IsomorphicSpanningTreeInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod de (polyDecodable_prod polyDecodable_nat de))
  have ct := polyCanonical_list polyCanonical_nat
  have dt := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ IsomorphicSpanningTreeFeasible i)
    ci di (polyCanonical_prod ct ct) (polyDecodable_prod dt dt) ?_ polyCheck ?_
    (3 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1) ?_
  · intro x
    cases hx : bitDecode (α := IsomorphicSpanningTreeInstance) x <;>
      simp [isomorphicSpanningTreeDec, hx]
  · rintro ⟨n, es, m, ts⟩ ⟨f, d⟩ hv
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨rfl, hg, ht, he⟩, hl, hd, hb⟩, hr⟩, hf⟩ := hv
    rw [hl] at hr
    have tree := (pattern_iff ht).mpr ⟨connected_of_descends (by omega) hr, he⟩
    exact ⟨⟨hg, ht, tree⟩, feasible_of_fits tree hl hd hb hf⟩
  · rintro ⟨n, es, m, ts⟩ ⟨⟨hg, ht, tree⟩, hf⟩
    have heq : n = m := by
      obtain ⟨_, _, _, ⟨iso⟩⟩ := hf
      exact Fin.equiv_iff_eq.mp ⟨iso.toEquiv⟩
    subst m
    obtain ⟨hc, he⟩ := (pattern_iff (n := n) (ts := ts) ht).mp tree
    obtain ⟨d, hr⟩ := ranks_of_connected hc
    obtain ⟨f, hfit⟩ := fits_of_feasible ht hf
    refine ⟨(table f, table d), ?_, ?_⟩
    · have hl : (table f).length = n := List.length_ofFn
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, hl, true_and]
      have hd : (table f).Nodup := List.nodup_ofFn.mpr (Fin.val_injective.comp f.injective)
      exact ⟨⟨⟨⟨hg, ht, he⟩, hd, table_lt f⟩, hr⟩, hfit⟩
    · have hn : n ≤ (bitEncode (n, es, n, ts)).length := by
        have := PolyRaw.length_le_encode_list ts
        simp only [PolyRaw.encode_pair, List.length_append, length_delimit]
        omega
      have hmul := Nat.mul_le_mul hn (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hn) 1)
      have ha := (table_length f).trans hmul
      have hb := (table_length d).trans hmul
      simp only [PolyRaw.encode_pair (table f), List.length_append, length_delimit,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_ofNat]
      omega

end MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTree
