/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SteinerProblemInPhylogenyDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic.Linarith

/-!
# STEINER PROBLEM IN PHYLOGENY belongs to NP

The verifier checks a decoded instance against a root sequence and a list of (depth, sequence)
records. If the check passes, the species list is nonempty, all sequences have the prescribed
length, every species occurs, and the record count is within budget. Each record has a neighbour
at the root or at a smaller depth. Following these neighbours connects every label to the root,
so the graph induced by the distinct labels has a spanning tree with no more edges than records.

For a well-formed, feasible instance, `complete` constructs a witness with both record count and
depths at most the total length of the input sequences. If the budget covers the total length of
all sequences after the first, connect each of them to the first by single-bit flips. Otherwise,
use the vertices of a feasible tree. The encoded length of the resulting witness is at most
`10 * (n + 1) ^ 2`, where `n` is the length of the canonical instance encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerProblemInPhylogeny

open SimpleGraph MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Bits := List Bool
private abbrev Entry := ℕ × Bits
private abbrev Certificate := Bits × List Entry

/-! ### Connected vertex sets in the cube -/

private theorem tree_size {V : Type} [Finite V] {G : SimpleGraph V} {T : G.Subgraph}
    (ht : T.coe.IsTree) : T.edgeSet.ncard + 1 = T.verts.ncard := by
  rw [← T.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.val_injective), ht.ncard_edgeSet_add_one, Nat.card_coe_set_eq]

private theorem span {V : Type} {G : SimpleGraph V} {s : Set V} (hs : (G.induce s).Connected) :
    ∃ T : G.Subgraph, T.verts = s ∧ T.coe.IsTree := by
  obtain ⟨t, hle, ht⟩ := hs.exists_isTree_le
  let T : G.Subgraph := {
    verts := s
    Adj := t.spanningCoe.Adj
    adj_sub := fun h => (show t.spanningCoe ≤ G from map_le_iff_le_comap.mpr hle) h
    edge_vert := Subgraph.mem_of_adj_spanningCoe t
    symm := t.spanningCoe.symm }
  refine ⟨T, rfl, ?_⟩
  change (t.spanningCoe.induce s).IsTree
  rwa [induce_spanningCoe]

private theorem cube_walk {m : ℕ} (u v : Fin m → Bool) (D : Finset (Fin m))
    (h : ∀ j ∉ D, u j = v j) : ∃ p : (hypercubeGraph m).Walk u v, p.length ≤ D.card := by
  induction D using Finset.induction_on generalizing u with
  | empty =>
    have : u = v := funext fun j => h j (by simp)
    subst v
    exact ⟨.nil, le_rfl⟩
  | @insert i D hi ih =>
    let w := Function.update u i (v i)
    obtain ⟨p, hp⟩ := ih w fun j hj => by
      by_cases e : j = i
      · simp [w, e]
      · simpa [w, e] using h j (by simp [e, hj])
    rw [Finset.card_insert_of_notMem hi]
    by_cases e : u i = v i
    · have he : w = u := by simp [w, ← e]
      rw [← he]
      exact ⟨p, Nat.le_succ_of_le hp⟩
    · have ha : (hypercubeGraph m).Adj u w := by
        rw [hypercubeGraph_adj]
        refine ⟨i, by simpa [w] using e, fun j hj => ?_⟩
        by_contra hne
        simp [w, hne] at hj
      exact ⟨.cons ha p, Nat.succ_le_succ hp⟩

private theorem list_card {V : Type} (l : List V) : {v | v ∈ l}.ncard ≤ l.length := by
  classical
  rw [show {v | v ∈ l} = (l.toFinset : Set V) by ext; simp, Set.ncard_coe_finset]
  exact l.toFinset_card_le

private theorem cover {m : ℕ} (r : Fin m → Bool) (ss : List Bits) :
    ∃ S : Set (Fin m → Bool), ((hypercubeGraph m).induce S).Connected ∧ r ∈ S ∧
      (∀ s ∈ ss, toVertex m s ∈ S) ∧ S.ncard ≤ ss.length * m + 1 := by
  induction ss with
  | nil =>
    refine ⟨{r}, ?_, by simp, by simp, by simp⟩
    simp
  | cons s ss ih =>
    obtain ⟨S, hc, hr, hs, hn⟩ := ih
    obtain ⟨p, hp⟩ := cube_walk r (toVertex m s) Finset.univ (by simp)
    let P := {v | v ∈ p.support}
    have hi : (S ∩ P).Nonempty := ⟨r, hr, p.start_mem_support⟩
    refine ⟨S ∪ P, induce_union_connected hc.preconnected p.connected_induce_support.preconnected
      hi, Or.inl hr, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inr p.end_mem_support
      · exact Or.inl (hs _ ha)
    · have hu := Set.ncard_union_add_ncard_inter S P
      have hpos := (Set.ncard_pos (s := S ∩ P)).mpr hi
      have hP : P.ncard ≤ p.length + 1 := p.length_support ▸ list_card p.support
      simp only [Finset.card_univ, Fintype.card_fin] at hp
      rw [List.length_cons, Nat.succ_mul]
      omega

private theorem small_set {m K : ℕ} {ss : List Bits} (hw : WellFormed (m, ss, K))
    (hf : SteinerProblemInPhylogenyFeasible (m, ss, K)) :
    ∃ S : Set (Fin m → Bool), ((hypercubeGraph m).induce S).Connected ∧
      (∀ s ∈ ss, toVertex m s ∈ S) ∧ S.ncard ≤ K + 1 ∧ S.ncard ≤ ss.length * m + 1 := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (show ss ≠ [] from hw.1)
  by_cases h : l.length * m ≤ K
  · obtain ⟨S, hc, ha, hs, hn⟩ := cover (toVertex m a) l
    refine ⟨S, hc, List.forall_mem_cons.mpr ⟨ha, hs⟩, by omega, ?_⟩
    rw [List.length_cons, Nat.succ_mul]
    omega
  · obtain ⟨T, ht, hs, hk⟩ := hf
    refine ⟨T.verts, (Subgraph.connected_iff'.mpr ht.connected).induce_verts, hs, ?_, ?_⟩
    all_goals
      change T.edgeSet.ncard ≤ K at hk
      rw [← tree_size ht]
      simp only [List.length_cons, Nat.succ_mul]
      omega

/-! ### Counting differing coordinates -/

private def mismatches (a b : Bits) := (List.zipWith xor a b).filter id

private theorem diff_card {m : ℕ} {a b : Bits} (ha : a.length = m) (hb : b.length = m) :
    (mismatches a b).length =
      (Finset.univ.filter fun i => toVertex m a i ≠ toVertex m b i).card := by
  let f := fun i => xor (toVertex m a i) (toVertex m b i)
  have he : List.zipWith xor a b = List.ofFn f := by
    apply List.ext_getElem (by simp [ha, hb])
    intro i hi hj
    have him : i < m := by simpa using hj
    simp only [List.getElem_zipWith, List.getElem_ofFn, f, toVertex,
      List.getD_eq_getElem _ _ (show i < a.length by omega),
      List.getD_eq_getElem _ _ (show i < b.length by omega)]
  have hx (x y : Bool) : xor x y = true ↔ x ≠ y := by cases x <;> cases y <;> decide
  rw [mismatches, he, List.ofFn_eq_map, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _), List.toFinset_filter,
    List.toFinset_finRange]
  simp [f, hx]

private theorem same_iff {m : ℕ} {a b : Bits} (ha : a.length = m) (hb : b.length = m) :
    (mismatches a b).length = 0 ↔ toVertex m a = toVertex m b := by
  rw [diff_card ha hb, Finset.card_eq_zero, Finset.filter_eq_empty_iff, funext_iff]
  simp

private theorem near_iff {m : ℕ} {a b : Bits} (ha : a.length = m) (hb : b.length = m) :
    (mismatches a b).length = 1 ↔ (hypercubeGraph m).Adj (toVertex m a) (toVertex m b) := by
  rw [diff_card ha hb, Finset.card_eq_one, hypercubeGraph_adj]
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun ⟨i, h⟩ => ⟨i, (h i).mpr rfl, fun j => (h j).mp⟩,
    fun ⟨i, hi, h⟩ => ⟨i, fun j => ⟨h j, by rintro rfl; exact hi⟩⟩⟩

/-! ### The check on decoded data -/

private def present (c : Certificate) (s : Bits) : Bool :=
  decide ((mismatches s c.1).length = 0) ||
    c.2.any fun e => decide ((mismatches s e.2).length = 0)

private def parent (c : Certificate) (e : Entry) : Bool :=
  decide ((mismatches e.2 c.1).length = 1) ||
    c.2.any fun p => decide (p.1 < e.1) && decide ((mismatches e.2 p.2).length = 1)

private def check (i : SteinerProblemInPhylogenyInstance) (c : Certificate) : Bool :=
  !i.2.1.isEmpty && i.2.1.all (fun s => decide (s.length = i.1)) &&
    decide (c.1.length = i.1) && c.2.all (fun e => decide (e.2.length = i.1)) &&
    !decide (i.2.2 < c.2.length) && i.2.1.all (present c) && c.2.all (parent c)

private theorem check_iff {m K : ℕ} {ss : List Bits} {r : Bits} {l : List Entry} :
    check (m, ss, K) (r, l) = true ↔
      WellFormed (m, ss, K) ∧ r.length = m ∧ (∀ e ∈ l, e.2.length = m) ∧ l.length ≤ K ∧
      (∀ s ∈ ss, (mismatches s r).length = 0 ∨ ∃ e ∈ l, (mismatches s e.2).length = 0) ∧
      ∀ e ∈ l, (mismatches e.2 r).length = 1 ∨
        ∃ p ∈ l, p.1 < e.1 ∧ (mismatches e.2 p.2).length = 1 := by
  simp [check, WellFormed, present, parent, and_assoc]

private theorem sound {m K : ℕ} {ss : List Bits} {r : Bits} {l : List Entry}
    (h : check (m, ss, K) (r, l) = true) :
    WellFormed (m, ss, K) ∧ SteinerProblemInPhylogenyFeasible (m, ss, K) := by
  obtain ⟨hw, hr, hl, hk, hs, hp⟩ := check_iff.mp h
  let label := fun e : Entry => toVertex m e.2
  let S := insert (toVertex m r) {v | v ∈ l.map label}
  let root : S := ⟨toVertex m r, Set.mem_insert _ _⟩
  have hmem (e : Entry) (he : e ∈ l) : label e ∈ S :=
    Or.inr (List.mem_map.mpr ⟨e, he, rfl⟩)
  let G := (hypercubeGraph m).induce S
  have reach (d : ℕ) : ∀ e, ∀ he : e ∈ l, e.1 = d → G.Reachable root ⟨label e, hmem e he⟩ := by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro e he hd
      rcases hp e he with ha | ⟨p, hp', hlt, ha⟩
      · have hadj : G.Adj ⟨label e, hmem e he⟩ root := (near_iff (hl e he) hr).mp ha
        exact hadj.symm.reachable
      · have hadj : G.Adj ⟨label e, hmem e he⟩ ⟨label p, hmem p hp'⟩ :=
          (near_iff (hl e he) (hl p hp')).mp ha
        exact (ih _ (hd ▸ hlt) p hp' rfl).trans hadj.symm.reachable
  have hc : G.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨root, ?_⟩
    rintro ⟨v, hv⟩
    rcases hv with hv | hv
    · subst v
      exact Reachable.refl _
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
      exact reach _ e he rfl
  obtain ⟨T, hT, ht⟩ := span hc
  refine ⟨hw, T, ht, ?_, ?_⟩
  · intro s hs'
    change toVertex m s ∈ T.verts
    rw [hT]
    rcases hs s hs' with ha | ⟨e, he, ha⟩
    · exact Or.inl ((same_iff (hw.2 s hs') hr).mp ha)
    · rw [(same_iff (hw.2 s hs') (hl e he)).mp ha]
      exact hmem _ he
  · have hn := tree_size ht
    rw [hT] at hn
    have hsize : S.ncard ≤ l.length + 1 := (Set.ncard_insert_le _ _).trans
      (Nat.add_le_add_right (by simpa using list_card (l.map label)) 1)
    change T.edgeSet.ncard ≤ K
    omega

private theorem toVertex_ofFn {m : ℕ} (v : Fin m → Bool) : toVertex m (List.ofFn v) = v := by
  funext i
  simp [toVertex]

private theorem complete {m K : ℕ} {ss : List Bits} (hw : WellFormed (m, ss, K))
    (hf : SteinerProblemInPhylogenyFeasible (m, ss, K)) :
    ∃ c : Certificate, check (m, ss, K) c = true ∧ c.2.length ≤ ss.length * m ∧
      ∀ e ∈ c.2, e.1 ≤ ss.length * m := by
  classical
  obtain ⟨S, hc, hs, hk, hn⟩ := small_set hw hf
  let G := (hypercubeGraph m).induce S
  obtain ⟨r⟩ := hc.nonempty
  let row := fun v : S => (G.dist r v, List.ofFn v.val)
  let l := (Finset.univ.erase r).toList.map row
  have hsize : l.length = S.ncard - 1 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    simp [l]
  have hmem (v : S) (hv : v ≠ r) : row v ∈ l := List.mem_map.mpr ⟨v, by simp [hv], rfl⟩
  have hrow (e : Entry) (he : e ∈ l) : ∃ v : S, v ≠ r ∧ row v = e := by
    simpa [l] using he
  have hlen (e : Entry) (he : e ∈ l) : e.2.length = m := by
    obtain ⟨v, _, rfl⟩ := hrow e he
    simp [row]
  refine ⟨(List.ofFn r.val, l), check_iff.mpr ⟨hw, by simp, hlen, by omega, ?_, ?_⟩,
    show l.length ≤ _ by omega, ?_⟩
  · intro s ha
    let v : S := ⟨toVertex m s, hs s ha⟩
    by_cases h : v = r
    · left
      rw [same_iff (hw.2 s ha) (by simp), toVertex_ofFn]
      exact congrArg Subtype.val h
    · right
      refine ⟨row v, hmem v h, ?_⟩
      rw [same_iff (hw.2 s ha) (hlen _ (hmem v h))]
      exact (toVertex_ofFn v.val).symm
  · intro e he
    obtain ⟨v, hv, rfl⟩ := hrow e he
    obtain ⟨p, ha, hd⟩ := exists_parent hc hv
    have hadj : (mismatches (row v).2 (List.ofFn p.val)).length = 1 := by
      rw [near_iff (hlen _ he) (by simp)]
      simpa only [row, toVertex_ofFn] using (show (hypercubeGraph m).Adj v.val p.val from ha)
    by_cases h : p = r
    · exact Or.inl (h ▸ hadj)
    · exact Or.inr ⟨row p, hmem p h, Nat.lt_of_succ_le hd.le, hadj⟩
  · intro e he
    obtain ⟨v, _, rfl⟩ := hrow e he
    obtain ⟨p, hp, hd⟩ := hc.exists_path_of_dist r v
    have hlt := hp.length_lt
    rw [hd, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hlt
    change (induce S (hypercubeGraph m)).dist r v ≤ ss.length * m
    omega

/-! ### Certificate size -/

private theorem short_certificate {m K : ℕ} {ss : List Bits} (hw : WellFormed (m, ss, K))
    (hf : SteinerProblemInPhylogenyFeasible (m, ss, K)) :
    ∃ c : Certificate, check (m, ss, K) c = true ∧
      (bitEncode c).length ≤ 10 * ((bitEncode (m, ss, K)).length + 1) ^ 2 := by
  obtain ⟨⟨r, l⟩, hc, hl, hd⟩ := complete hw hf
  obtain ⟨_, hr, he, _⟩ := check_iff.mp hc
  let n := (bitEncode (m, ss, K)).length
  have hn : ss.length * m ≤ n := by
    have hsum := sum_le_of_decode List.length (fun _ _ => decoded_list_length_le)
      (bitDecode_bitEncode ss)
    have hmap : ss.map List.length = ss.map (fun _ => m) := List.map_congr_left hw.2
    rw [hmap, List.map_const', List.sum_replicate_nat] at hsum
    simp only [n, length_bitEncode_prod]
    omega
  have hm := (Nat.le_mul_of_pos_left m (List.length_pos_of_ne_nil hw.1)).trans hn
  have hrows := length_bitEncode_list_le (l := l) (m := 5 * n + 1) fun e h => by
    rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode, length_bitEncode_bits, he e h]
    have := (size_le_self e.1).trans ((hd e h).trans hn)
    omega
  have hb := hrows.trans (Nat.mul_le_mul_right _ (hl.trans hn))
  refine ⟨(r, l), hc, ?_⟩
  change (bitEncode (r, l)).length ≤ 10 * (n + 1) ^ 2
  rw [length_bitEncode_prod, length_bitEncode_bits, hr]
  nlinarith only [hb, hm]

/-! ### Polynomial running time -/

@[local fun_prop]
private theorem polyMismatches {α : Type} [enc : BitstringEncoding α] {a b : α → Bits}
    (ha : PolyRaw a) (hb : PolyRaw b) : PolyRaw (fun x => mismatches (a x) (b x)) :=
  PolyRaw.filter_comp (p := fun _ => id)
    (PolyRaw.comp (PolyRaw.pair ha hb) (PolyRaw.of_bitsPair ZipXor.isPolyTime_zipWith_xor))
    PolyRaw.snd

private theorem polyCheck :
    PolyRaw (fun z : SteinerProblemInPhylogenyInstance × Certificate => check z.1 z.2) := by
  unfold check present parent
  fun_prop

/-- **STEINER PROBLEM IN PHYLOGENY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem steinerProblemInPhylogeny_mem_NP :
    steinerProblemInPhylogenyDec ∈ Cslib.Complexity.NP := by
  have hb := polyCanonical_list polyCanonical_bool
  have hb' := polyDecodable_list polyDecodable_bool
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ SteinerProblemInPhylogenyFeasible i)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list hb) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hb') polyDecodable_nat))
    (polyCanonical_prod hb (polyCanonical_list (polyCanonical_prod polyCanonical_nat hb)))
    (polyDecodable_prod hb' (polyDecodable_list (polyDecodable_prod polyDecodable_nat hb')))
    ?_ polyCheck ?_ (Polynomial.C 10 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := SteinerProblemInPhylogenyInstance) x <;>
      simp [steinerProblemInPhylogenyDec, hx]
  · rintro ⟨m, ss, K⟩ ⟨r, l⟩ h
    exact sound h
  · rintro ⟨m, ss, K⟩ ⟨hw, hf⟩
    simpa using short_certificate hw hf

end MetaMathlibExt.Complexity.NPComplete.SteinerProblemInPhylogeny
