/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PerfectHPackingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# PERFECT H-PACKING belongs to NP

Label every vertex by a block and a position in the pattern. Require each used block to
contain every position exactly once, and check the pattern edges within it. Counting the
resulting bijection proves divisibility without a multiplication in the verifier.

Although the vertex count is binary, each copy uses an edge. The endpoints in the input
therefore bound the number of blocks, even when the fixed pattern has isolated vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PerfectHPacking

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open PartitionIntoIsomorphicSubgraphs
open Cslib.Complexity.Karp (edgeGraph)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × ℕ

variable {n m q : ℕ} {es hs : Edges}

/-- Adjacency as an undirected edge-list search. -/
private def linked (es : Edges) (a b : ℕ) : Bool :=
  decide ((a, b) ∈ es) || decide ((b, a) ∈ es)

private theorem linked_iff (es : Edges) (a b : ℕ) :
    linked es a b = true ↔ (a, b) ∈ es ∨ (b, a) ∈ es := by
  simp [linked]

/-- Rows in the same block must have distinct positions for distinct vertices, and the
prescribed edges must be present. Extra edges are allowed. -/
private def compatible (hs es : Edges) (r s : Row) : Bool :=
  !decide (r.2.1 = s.2.1) ||
    ((!decide (r.2.2 = s.2.2) || decide (r.1 = s.1)) &&
      (!linked hs r.2.2 s.2.2 || linked es r.1 s.1))

private theorem compatible_iff (r s : Row) : compatible hs es r s = true ↔
    (r.2.1 = s.2.1 → (r.2.2 = s.2.2 → r.1 = s.1) ∧
      (linked hs r.2.2 s.2.2 = true → linked es r.1 s.1 = true)) := by
  simp only [compatible, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    decide_eq_true_eq, ← Bool.not_eq_true]
  tauto

private def covers (m : ℕ) (rs : List Row) (r : Row) : Bool :=
  (List.range m).all fun j => rs.any fun s =>
    decide (r.2.1 = s.2.1) && decide (j = s.2.2)

private abbrev SimpleEdges (n : ℕ) (es : Edges) : Prop :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es

-- Enumerate keys up to the table length, not the binary input vertex count.
private def check (m : ℕ) (hs : Edges) (n : ℕ) (es : Edges) (rs : List Row) : Bool :=
  decide (SimpleEdges n es) &&
    decide (0 < n ∧ rs.length = n ∧ rs.map Prod.fst = List.range rs.length) &&
    rs.all fun r => decide (r.2.2 < m) && covers m rs r && rs.all fun s => compatible hs es r s

private theorem polyCheck (m : ℕ) (hs : Edges) :
    PolyRaw (fun z : PerfectHPackingInstance × List Row => check m hs z.1.1 z.1.2 z.2) := by
  simp only [check, SimpleEdges, ← List.dedup_eq_self, Bool.decide_and, List.decide_forall_mem,
    ne_eq, decide_not, covers, compatible, linked]
  fun_prop

/-- A bijection with block-position pairs that carries pattern edges back to graph edges. -/
private def Preserves (hs es : Edges) (e : Fin n ≃ Fin q × Fin m) : Prop :=
  ∀ u v, (e u).1 = (e v).1 → (edgeGraph m hs).Adj (e u).2 (e v).2 →
    (edgeGraph n es).Adj u v

private theorem packing_of_labels (hH : ValidPattern m hs) (hq : 0 < q)
    (hw : SimpleEdges n es) (e : Fin n ≃ Fin q × Fin m)
    (he : Preserves hs es e) :
    WellFormed (withPattern m hs (n, es)) ∧
      PartitionIntoIsomorphicSubgraphsFeasible (withPattern m hs (n, es)) := by
  have hn : n = q * m := by simpa using Fintype.card_congr e
  refine ⟨⟨hw, hH.1, q, hq, hn⟩, q, hq, fun v => (e v).1, fun k => ?_⟩
  let f : Fin m → {v : Fin n // (e v).1 = k} := fun j => ⟨e.symm (k, j), by simp⟩
  refine ⟨⟨f, ?_⟩, ?_, ?_⟩
  · intro i j hij
    refine he (e.symm (k, i)) (e.symm (k, j)) (by simp) ?_
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact hij
  · intro i j hij
    exact (Prod.mk.inj (e.symm.injective (congrArg Subtype.val hij))).2
  · rintro ⟨v, hv⟩
    change (e v).1 = k at hv
    refine ⟨(e v).2, Subtype.ext ?_⟩
    change e.symm (k, (e v).2) = v
    rw [← hv]
    exact e.symm_apply_apply v

private theorem sound (hH : ValidPattern m hs) {rs : List Row}
    (h : check m hs n es rs = true) :
    WellFormed (withPattern m hs (n, es)) ∧
      PartitionIntoIsomorphicSubgraphsFeasible (withPattern m hs (n, es)) := by
  classical
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, covers,
    List.mem_range, List.any_eq_true, compatible_iff] at h
  obtain ⟨⟨hw, hn, hl, hk⟩, hr⟩ := h
  rw [hl] at hk
  have hrow : ∀ v : Fin n, ∃ r ∈ rs, r.1 = v.val := fun v =>
    List.mem_map.mp (hk.symm ▸ List.mem_range.mpr v.isLt : v.val ∈ rs.map Prod.fst)
  choose R hR hkey using hrow
  let b : Fin n → ℕ := fun v => (R v).2.1
  let idx := Fintype.equivFin (Set.range b)
  let f : Fin n → Fin (Fintype.card (Set.range b)) × Fin m := fun v =>
    (idx (Set.rangeFactorization b v), ⟨(R v).2.2, (hr _ (hR v)).1.1⟩)
  have hb (u v : Fin n) : (f u).1 = (f v).1 ↔ (R u).2.1 = (R v).2.1 := by
    simp [f, idx.injective.eq_iff, Subtype.ext_iff, Set.rangeFactorization, b]
  have hi : Function.Injective f := by
    intro u v huv
    have hpair := (hr _ (hR u)).2 _ (hR v) ((hb u v).mp (congrArg Prod.fst huv))
    exact Fin.ext ((hkey u).symm.trans ((hpair.1 (congrArg Fin.val (congrArg Prod.snd huv))).trans
      (hkey v)))
  have hs' : Function.Surjective f := by
    rintro ⟨k, j⟩
    obtain ⟨u, hu⟩ := (idx.symm k).property
    have hku : (f u).1 = k := by
      change idx (Set.rangeFactorization b u) = k
      exact idx.eq_symm_apply.mp (Subtype.ext hu)
    obtain ⟨s, hs, hbs, hjs⟩ := (hr _ (hR u)).1.2 j.val j.isLt
    have hsn : s.1 < n := by
      rw [← List.mem_range, ← hk]
      exact List.mem_map.mpr ⟨s, hs, rfl⟩
    let v : Fin n := ⟨s.1, hsn⟩
    have hv : R v = s := List.inj_on_of_nodup_map (hk.symm ▸ List.nodup_range)
      (hR v) hs (hkey v)
    refine ⟨v, Prod.ext (((hb v u).mpr ?_).trans hku) (Fin.ext ?_)⟩
    · rw [hv, hbs]
    · change (R v).2.2 = j.val
      rw [hv, hjs]
  have hq : 0 < Fintype.card (Set.range b) :=
    Fintype.card_pos_iff.mpr ⟨Set.rangeFactorization b ⟨0, hn⟩⟩
  refine packing_of_labels hH hq hw (Equiv.ofBijective f ⟨hi, hs'⟩) ?_
  intro u v huv hij
  have hp := (hr _ (hR u)).2 _ (hR v) ((hb u v).mp huv)
  refine ⟨fun h => hij.ne (by rw [h]), ?_⟩
  apply (linked_iff es u.val v.val).mp
  rw [← hkey u, ← hkey v]
  exact hp.2 ((linked_iff _ _ _).mpr hij.2)

/-! ## Constructing a small table from a packing -/

private theorem pattern_edge (hH : ValidPattern m hs) : ∃ i j, (edgeGraph m hs).Adj i j := by
  obtain ⟨c, hc⟩ := hH.2
  obtain ⟨i, j, hi, hj, hne⟩ := (Set.one_lt_ncard_iff (s := c.supp)).mp (by omega)
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp
    (((c.mem_supp_iff i).mp hi).trans ((c.mem_supp_iff j).mp hj).symm)
  cases p with
  | nil => exact (hne rfl).elim
  | cons h _ => exact ⟨_, _, h⟩

/-- Picking one endpoint of a fixed pattern edge in each block injects the blocks into
vertices mentioned in the input. -/
private theorem block_bound (hH : ValidPattern m hs) (e : Fin n ≃ Fin q × Fin m)
    (he : Preserves hs es e) : q ≤ 2 * es.length := by
  obtain ⟨i, j, hij⟩ := pattern_edge hH
  let vs := es.flatMap fun a => [a.1, a.2]
  have hv (k : Fin q) : (e.symm (k, i)).val ∈ vs.toFinset := by
    have h := he (e.symm (k, i)) (e.symm (k, j)) (by simp) (by simpa using hij)
    rw [List.mem_toFinset, List.mem_flatMap]
    rcases h.2 with h' | h'
    · exact ⟨_, h', by simp⟩
    · exact ⟨_, h', by simp⟩
  have hinj : Function.Injective (fun k : Fin q => (⟨_, hv k⟩ : ↥vs.toFinset)) := by
    intro k l h
    exact (Prod.mk.inj (e.symm.injective (Fin.ext (congrArg Subtype.val h)))).1
  have h := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin, Fintype.card_coe] at h
  exact h.trans ((List.toFinset_card_le vs).trans (by simp [vs, List.length_flatMap, mul_comm]))

private theorem labels_of_packing
    (h : PartitionIntoIsomorphicSubgraphsFeasible (withPattern m hs (n, es))) :
    ∃ q, 0 < q ∧ ∃ e : Fin n ≃ Fin q × Fin m, Preserves hs es e := by
  classical
  obtain ⟨q, hq, P, hP⟩ := h
  change Fin n → Fin q at P
  change ∀ k, ∃ φ : edgeGraph m hs →g (edgeGraph n es).induce {v | P v = k},
    Function.Bijective φ at hP
  choose φ hφ using hP
  let L (k : Fin q) : Fin m ≃ {v // P v = k} := Equiv.ofBijective (φ k) (hφ k)
  let e := (Equiv.sigmaFiberEquiv P).symm.trans
    ((Equiv.sigmaCongrRight fun k => (L k).symm).trans (Equiv.sigmaEquivProd _ _))
  refine ⟨q, hq, e, ?_⟩
  intro u v huv hij
  have h : (edgeGraph n es).Adj (e.symm ((e u).1, (e u).2)) (e.symm ((e u).1, (e v).2)) :=
    (φ (e u).1).map_rel hij
  rwa [show ((e u).1, (e u).2) = e u from rfl, huv, Prod.mk.eta, e.symm_apply_apply,
    e.symm_apply_apply] at h

private def table (e : Fin n ≃ Fin q × Fin m) : List Row :=
  List.ofFn fun v => (v.val, (e v).1.val, (e v).2.val)

private theorem table_passes (hH : ValidPattern m hs) (hn : 0 < n)
    (hg : SimpleEdges n es) (e : Fin n ≃ Fin q × Fin m)
    (he : Preserves hs es e) : check m hs n es (table e) = true := by
  have hl : (table e).length = n := by simp [table]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    covers, List.mem_range, List.any_eq_true, compatible_iff]
  refine ⟨⟨hg, hn, hl, ?_⟩, ?_⟩
  · apply List.ext_getElem (by simp)
    intro i hi hi'
    simp [table]
  intro r hr
  obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hr
  refine ⟨⟨(e u).2.isLt, ?_⟩, ?_⟩
  · intro j hj
    refine ⟨_, List.mem_ofFn.mpr ⟨e.symm ((e u).1, ⟨j, hj⟩), rfl⟩, ?_⟩
    simp
  intro s hst hk
  obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hst
  have hkey : (e u).1 = (e v).1 := Fin.ext hk
  refine ⟨fun h => congrArg Fin.val (e.injective (Prod.ext hkey (Fin.ext h))), ?_⟩
  intro h
  have ha := (linked_iff _ _ _).mp h
  have hne : (e u).2 ≠ (e v).2 := by
    rcases ha with ha | ha
    · exact fun h => (hH.1.2 _ ha).2.2.1 (congrArg Fin.val h)
    · exact fun h => (hH.1.2 _ ha).2.2.1 (congrArg Fin.val h.symm)
  exact (linked_iff _ _ _).mpr (he u v hkey ⟨hne, ha⟩).2

private theorem table_size (e : Fin n ≃ Fin q × Fin m) :
    (bitEncode (table e)).length ≤ n * (10 * n + 5) := by
  have hn : n = q * m := by simpa using Fintype.card_congr e
  refine (PolyRaw.length_encode_list_le (table e) (5 * n + 2) ?_).trans ?_
  · intro r hr
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    have hq : q ≤ n := hn.symm ▸ Nat.le_mul_of_pos_right q (Nat.zero_lt_of_lt (e v).2.isLt)
    have hm : m ≤ n := hn.symm ▸ Nat.le_mul_of_pos_left m (Nat.zero_lt_of_lt (e v).1.isLt)
    have size (a : ℕ) (ha : a < n) : a.size ≤ n := Nat.size_le.mpr (ha.trans Nat.lt_two_pow_self)
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    have := size v v.isLt
    have := size (e v).1 ((e v).1.isLt.trans_le hq)
    have := size (e v).2 ((e v).2.isLt.trans_le hm)
    omega
  · rw [show (table e).length = n by simp [table]]
    exact Nat.mul_le_mul_left _ (by omega)

/-- **PERFECT H-PACKING belongs to NP for every fixed `H` with a connected component of at least 3
vertices.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem perfectHPacking_mem_NP (m : ℕ) (hs : List (ℕ × ℕ)) (hH : ValidPattern m hs) :
    perfectHPackingDec m hs ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  let B := Polynomial.C 2 * Polynomial.X * Polynomial.C m
  refine mem_NP_of_polyRaw (polyCanonical_prod polyCanonical_nat (polyCanonical_list hc))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list hd))
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat hc))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat hd))
    (P := fun i => WellFormed (withPattern m hs i) ∧
      PartitionIntoIsomorphicSubgraphsFeasible (withPattern m hs i))
    ?_ (polyCheck m hs) (fun ⟨_, _⟩ _ => sound hH) (B * (10 * B + 5)) ?_
  · intro x
    cases hx : bitDecode (α := PerfectHPackingInstance) x <;> simp [perfectHPackingDec, hx]
  rintro ⟨n, es⟩ ⟨hw, hf⟩
  obtain ⟨q, hq, e, he⟩ := labels_of_packing hf
  have hn : n = q * m := by simpa using Fintype.card_congr e
  obtain ⟨i, _, _⟩ := pattern_edge hH
  have hpos : 0 < n := hn.symm ▸ Nat.mul_pos hq (Nat.zero_lt_of_lt i.isLt)
  refine ⟨table e, table_passes hH hpos hw.1 e he, (table_size e).trans ?_⟩
  have hE := (PolyRaw.length_le_encode_list es).trans (PolyRaw.length_encode_snd_le (n, es))
  have hB : n ≤ B.eval (bitEncode (n, es)).length := by
    simp only [B, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact hn.le.trans (Nat.mul_le_mul_right _
      ((block_bound hH e he).trans (Nat.mul_le_mul_left _ hE)))
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat]
  exact Nat.mul_le_mul hB (by omega)

end MetaMathlibExt.Complexity.NPComplete.PerfectHPacking
