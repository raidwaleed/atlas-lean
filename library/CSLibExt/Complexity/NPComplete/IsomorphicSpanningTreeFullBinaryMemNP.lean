/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IsomorphicSpanningTreeFullBinaryDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# NP membership for ISOMORPHIC SPANNING TREE with a full binary pattern

A certificate for a host `(n, E)` and a pattern `(m, T)` is a list of pairs. The pair at position
`v` gives a host vertex, the image of the pattern vertex `v`, and a number, the depth of `v`.

The check `Good` asks that both edge lists be simple, that `n = m`, that `T` have `m - 1` edges and
that the list have `m` entries. The images must be distinct and below `n`, and pattern edges must
go to host edges. Every pattern vertex other than `0` must have a neighbour of smaller depth, so
the pattern is connected and, by its number of edges, a tree. Unless `m = 1`, there must be a root
with exactly two neighbours such that every other vertex has exactly one or exactly three.

`sound` shows that an instance with an accepted certificate is well-formed and feasible. For a
well-formed feasible instance, `complete` builds an accepted certificate from an isomorphism and
the distances to `0` in the pattern; its encoding has at most `N ^ 2` bits, where `N` is the length
of the canonical encoding of the instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeFullBinary

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (edgeGraph)
open IsomorphicSpanningTree

private abbrev Table := List (ℕ × ℕ)

/-! ### The conditions checked on the table -/

private def Simple (n : ℕ) (E : Table) : Prop :=
  E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E

private def Linked (E : Table) (u v : ℕ) : Prop :=
  u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)

private def Shape (T : Table) (V : List ℕ) : Prop :=
  ∃ r ∈ V, (∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ ∀ w ∈ V, (Linked T r w ↔ w = x ∨ w = y)) ∧
    ∀ v ∈ V, v ≠ r → (∃ x ∈ V, ∀ w ∈ V, (Linked T v w ↔ w = x)) ∨
      ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        ∀ w ∈ V, (Linked T v w ↔ w = x ∨ w = y ∨ w = z)

private def Good (i : IsomorphicSpanningTreeInstance) (R : Table) : Prop :=
  let T := i.2.2.2
  let V := List.range R.length
  Simple i.1 i.2.1 ∧ Simple i.2.2.1 T ∧ i.1 = i.2.2.1 ∧ T.length + 1 = i.2.2.1 ∧
    R.length = i.2.2.1 ∧ (R.map Prod.fst).Nodup ∧ (∀ p ∈ R, p.1 < i.1) ∧
    (∀ e ∈ T, Linked i.2.1 (R.getD e.1 (0, 0)).1 (R.getD e.2 (0, 0)).1) ∧
    (∀ v ∈ V, v = 0 ∨ ∃ w ∈ V, Linked T v w ∧ (R.getD w (0, 0)).2 < (R.getD v (0, 0)).2) ∧
    (i.2.2.1 = 1 ∨ Shape T V)

private instance (E : Table) (u v : ℕ) : Decidable (Linked E u v) := by
  unfold Linked
  infer_instance

private instance (T : Table) (V : List ℕ) : Decidable (Shape T V) := by
  unfold Shape
  infer_instance

private instance (i : IsomorphicSpanningTreeInstance) (R : Table) : Decidable (Good i R) := by
  unfold Good Simple
  infer_instance

section

variable {α : Type} [BitstringEncoding α]

@[local fun_prop]
private theorem polyLinked {E : α → Table} {u v : α → ℕ} (hE : PolyRaw E) (hu : PolyRaw u)
    (hv : PolyRaw v) : PolyRaw fun a => decide (Linked (E a) (u a) (v a)) := by
  simp only [Linked, ne_eq, Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

@[local fun_prop]
private theorem polyShape {T : α → Table} {V : α → List ℕ} (hT : PolyRaw T) (hV : PolyRaw V) :
    PolyRaw fun a => decide (Shape (T a) (V a)) := by
  simp only [Shape, ne_eq, Bool.decide_and, Bool.decide_or, Bool.decide_iff_dist,
    Bool.beq_eq_decide_eq, decide_not, decide_implies, dite_eq_ite, ite_not, List.decide_forall_mem,
    List.decide_exists_mem]
  fun_prop

private theorem polyGood :
    PolyRaw fun z : IsomorphicSpanningTreeInstance × Table => decide (Good z.1 z.2) := by
  simp only [Good, Simple, ← List.dedup_eq_self, ne_eq, Bool.decide_and, Bool.decide_or,
    decide_not, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

end

/-! ### Agreement with the graph definitions -/

private theorem linked_iff {n : ℕ} {E : Table} {u v : Fin n} :
    Linked E u v ↔ (edgeGraph n E).Adj u v := by
  simp only [Linked, edgeGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.val_inj]

private theorem full_iff {m : ℕ} {T : Table} {V : List ℕ} (hv : ∀ v, v ∈ V ↔ v < m)
    (ht : (edgeGraph m T).IsTree) :
    IsFullBinary (edgeGraph m T) ↔ m = 1 ∨ Shape T V := by
  simp only [IsFullBinary, ht, true_and, Set.ncard_eq_one, Set.ncard_eq_two,
    Set.ncard_eq_three, Set.ext_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    SimpleGraph.mem_neighborSet, ← linked_iff, Fin.exists_iff, Fin.forall_iff, Fin.mk.injEq,
    Shape, hv, ne_eq, exists_prop]

/-- A list of edges on the vertices below `m` with no repeated edge, loop or reversed pair has as
many entries as its graph has edges. -/
private theorem edges_card {m : ℕ} {T : Table} (hw : Simple m T) :
    Nat.card (edgeGraph m T).edgeSet = T.length := by
  classical
  have hb (e : ℕ × ℕ) (he : e ∈ T.toFinset) := hw.2 e (List.mem_toFinset.mp he)
  rw [Nat.card_coe_set_eq, ← List.toFinset_card_of_nodup hw.1, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun e h =>
    s((⟨e.1, (hb e h).1⟩ : Fin m), (⟨e.2, (hb e h).2.1⟩ : Fin m))) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeSet, ← linked_iff]
    exact ⟨(hb e he).2.2.1, Or.inl (List.mem_toFinset.mp he)⟩
  · intro e f he hf h
    simp only [Sym2.eq_iff, Fin.mk.injEq] at h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Prod.ext h₁ h₂
    · exact False.elim ((hb e he).2.2.2 (by rw [h₁, h₂]; exact List.mem_toFinset.mp hf))
  · rintro ⟨u, v⟩ h
    rw [SimpleGraph.mem_edgeSet, ← linked_iff] at h
    rcases h.2 with h | h
    · exact ⟨_, List.mem_toFinset.mpr h, rfl⟩
    · exact ⟨_, List.mem_toFinset.mpr h, Sym2.eq_swap⟩

private theorem sound {i : IsomorphicSpanningTreeInstance} {R : Table} (h : Good i R) :
    WellFormed i ∧ IsomorphicSpanningTreeFeasible i := by
  obtain ⟨n, E, m, T⟩ := i
  simp only [Good] at h
  obtain ⟨hE, hT, rfl, hl, hR, hnd, hb, he, hd, hs⟩ := h
  simp only [hR, List.mem_range] at hd
  have hn : 0 < n := by omega
  -- Every vertex reaches `0`, by strong induction on its depth.
  have reach (v : Fin n) : (edgeGraph n T).Reachable v ⟨0, hn⟩ := by
    induction hx : (R.getD v (0, 0)).2 using Nat.strong_induction_on generalizing v with
    | _ d ih =>
      subst hx
      obtain h0 | ⟨w, hw, ha, hlt⟩ := hd v v.isLt
      · rw [show v = ⟨0, hn⟩ from Fin.ext h0]
      · exact (linked_iff (v := ⟨w, hw⟩).mp ha).reachable.trans (ih _ hlt ⟨w, hw⟩ rfl)
  have ht : (edgeGraph n T).IsTree := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_fin, edges_card hT]
    exact ⟨⟨fun u v => (reach u).trans (reach v).symm⟩, hl⟩
  refine ⟨⟨⟨hE, hT, ht⟩, (full_iff (by simp [hR]) ht).mpr hs⟩, ?_⟩
  have get (v : Fin n) : R.getD v (0, 0) = R[v.val]'(hR ▸ v.isLt) := List.getD_eq_getElem _ _ _
  let f : Fin n → Fin n := fun v =>
    ⟨(R.getD v (0, 0)).1, by rw [get]; exact hb _ (List.getElem_mem _)⟩
  have hinj : Function.Injective f := by
    intro u v huv
    have h := congrArg Fin.val huv
    simp only [f, get] at h
    exact Fin.ext ((hnd.getElem_inj_iff (hi := by simp [hR]) (hj := by simp [hR])).mp
      (by simpa using h))
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  let iso := SimpleGraph.Iso.comap e.symm (edgeGraph n T)
  refine ⟨_, ?_, iso.isTree_iff.mpr ht, ⟨iso⟩⟩
  intro u v ha
  change (edgeGraph n T).Adj (e.symm u) (e.symm v) at ha
  have hom (x y : Fin n) (h : (edgeGraph n T).Adj x y) : (edgeGraph n E).Adj (e x) (e y) := by
    obtain h | h := (linked_iff.mpr h).2
    · exact linked_iff (u := e x) (v := e y).mp (he _ h)
    · exact (linked_iff (u := e y) (v := e x).mp (he _ h)).symm
  change (edgeGraph n E).Adj u v
  simpa only [Equiv.apply_symm_apply] using hom _ _ ha

/-- A well-formed feasible instance has an accepted certificate whose encoding has at most `N ^ 2`
bits, for `N` the length of the canonical encoding of the instance. The table lists the inverse of
an isomorphism from a spanning tree to the pattern and the distances to `0` in the pattern. -/
private theorem complete {i : IsomorphicSpanningTreeInstance} (hw : WellFormed i)
    (hf : IsomorphicSpanningTreeFeasible i) :
    ∃ R : Table, Good i R ∧ (bitEncode R).length ≤ (bitEncode i).length ^ 2 := by
  obtain ⟨n, E, m, T⟩ := i
  obtain ⟨H, hsub, _, ⟨iso⟩⟩ := hf
  have he : n = m := by simpa using Fintype.card_congr iso.toEquiv
  subst m
  obtain ⟨⟨hE, hT, ht⟩, hfull⟩ := hw
  change Simple n T at hT
  change (edgeGraph n T).IsTree at ht
  obtain ⟨hc, hl⟩ := SimpleGraph.isTree_iff_connected_and_card.mp ht
  rw [Nat.card_fin, edges_card hT] at hl
  have hn : 0 < n := by omega
  let R : Table := List.ofFn fun v : Fin n =>
    ((iso.symm v).val, (edgeGraph n T).dist ⟨0, hn⟩ v)
  have get (v : Fin n) : R.getD v (0, 0) =
      ((iso.symm v).val, (edgeGraph n T).dist ⟨0, hn⟩ v) := by simp [R]
  have hR : R.length = n := by simp [R]
  refine ⟨R, ⟨hE, hT, rfl, hl, hR, ?_, ?_, fun e h => ?_, fun v hv => ?_,
    (full_iff (by simp [hR]) ht).mp hfull⟩, ?_⟩
  · rw [List.map_ofFn, List.nodup_ofFn]
    exact Fin.val_injective.comp iso.symm.injective
  · intro p hp
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hp
    exact (iso.symm v).isLt
  · obtain ⟨h₁, h₂, hne, _⟩ := hT.2 e h
    rw [get ⟨e.1, h₁⟩, get ⟨e.2, h₂⟩]
    exact linked_iff.mpr (hsub (iso.symm.map_rel_iff.mpr (linked_iff.mp ⟨hne, .inl h⟩)))
  · rw [List.mem_range, hR] at hv
    refine or_iff_not_imp_left.mpr fun h0 => ?_
    obtain ⟨w, ha, hd⟩ := SimpleGraph.exists_parent hc (s := ⟨0, hn⟩) (v := ⟨v, hv⟩)
      fun h => h0 (congrArg Fin.val h)
    refine ⟨w, by simp [hR], linked_iff.mpr ha, ?_⟩
    rw [get w, get ⟨v, hv⟩]
    exact Nat.lt_of_succ_le hd.le
  · have row : ∀ p ∈ R, (bitEncode p).length ≤ 3 * n.size + 1 := by
      intro p hp
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hp
      obtain ⟨q, hq, hlen⟩ := hc.exists_path_of_dist ⟨0, hn⟩ v
      have h := hq.length_lt
      rw [hlen, Fintype.card_fin] at h
      have h₁ := Nat.size_le_size h.le
      have h₂ : (iso.symm v).val.size ≤ n.size := Nat.size_le_size (iso.symm v).isLt.le
      simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    have h₁ := PolyRaw.length_encode_list_le R _ row
    have h₂ := PolyRaw.length_le_encode_list T
    have h₃ := h₁.trans (Nat.mul_le_mul_right _
      (show R.length ≤ (bitEncode T).length + 1 by omega))
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    generalize (bitEncode E).length = e, (bitEncode T).length = t, n.size = a at *
    nlinarith [Nat.zero_le (a * t), Nat.zero_le (e * t), Nat.zero_le (a * e)]

/-! ### Membership in NP -/

/-- **ISOMORPHIC SPANNING TREE belongs to NP for full binary trees.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem isomorphicSpanningTreeFullBinary_mem_NP :
    isomorphicSpanningTreeFullBinaryDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod cn cn)
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod ce (polyCanonical_prod cn ce)))
    (polyDecodable_prod dn (polyDecodable_prod de (polyDecodable_prod dn de))) ce de
    (P := fun i => WellFormed i ∧ IsomorphicSpanningTreeFeasible i) (fun x => ?_) polyGood
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.X ^ 2) fun i h => by
      simpa using complete h.1 h.2
  cases hx : bitDecode (α := IsomorphicSpanningTreeInstance) x <;>
    simp [isomorphicSpanningTreeFullBinaryDec, hx]

end MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeFullBinary
