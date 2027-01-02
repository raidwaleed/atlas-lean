/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LinearArboricityTwoRecognitionDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ForestAdjMatrixRank

/-!
# Linear arboricity at most two is in NP

The certificate consists of two lists of vertices. A list covers an edge when both endpoints
occur in it and their first positions differ by one. The verifier checks that the instance is
well formed and that one of the two lists covers each input edge.

The positions in one list, extended injectively to the vertices it omits, send every edge it covers
to two consecutive natural numbers. Thus a graph whose edges are all covered by one list is acyclic
and has maximum degree at most two. An edge may be covered by both lists: assign it to the first
forest.

For completeness number the vertices of a linear forest so that adjacent vertices get consecutive
numbers: by induction, remove a leaf and insert it next to its neighbour. Listing only endpoints of
input edges in this order keeps the constructed certificate polynomial even when the binary vertex
count is large.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LinearArboricityTwoRecognition

open MetaMathlibExt BitstringEncoding SimpleGraph
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- Both endpoints occur in the list, at first positions that differ by one.
private def covers (p : List ℕ) (e : ℕ × ℕ) : Bool :=
  decide (e.1 ∈ p) && decide (e.2 ∈ p) &&
    (decide (p.idxOf e.1 + 1 = p.idxOf e.2) || decide (p.idxOf e.2 + 1 = p.idxOf e.1))

private def check (z : LinearArboricityTwoRecognitionInstance × List ℕ × List ℕ) : Bool :=
  decide z.1.2.Nodup && (z.1.2.all fun e => decide (e.1 < z.1.1 ∧ e.2 < z.1.1) &&
    !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ z.1.2)) &&
  z.1.2.all fun e => covers z.2.1 e || covers z.2.2 e

private theorem polyRaw_check : PolyRaw check := by
  unfold check covers
  simp only [← List.dedup_eq_self]
  fun_prop

private theorem covers_iff {p : List ℕ} {a b : ℕ} : covers p (a, b) = true ↔
    a ∈ p ∧ b ∈ p ∧ (p.idxOf a + 1 = p.idxOf b ∨ p.idxOf b + 1 = p.idxOf a) := by
  simp only [covers, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]

private theorem covers_swap {p : List ℕ} {a b : ℕ} : covers p (a, b) = covers p (b, a) := by
  simp only [covers, Bool.and_comm, Bool.or_comm]

private theorem check_iff {i : LinearArboricityTwoRecognitionInstance} {p q : List ℕ} :
    check (i, p, q) = true ↔
      WellFormed i ∧ ∀ e ∈ i.2, covers p e = true ∨ covers q e = true := by
  simp only [check, WellFormed, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, and_assoc]

/-- If one list covers every edge of a graph on `Fin n`, then the graph is a linear forest. -/
private theorem forest_of_order {n : ℕ} {H : SimpleGraph (Fin n)} {p : List ℕ}
    (hc : ∀ u v, H.Adj u v → covers p (u.val, v.val) = true) : IsLinearForest H := by
  classical
  let f (v : Fin n) := (p ++ List.range n).idxOf v.val
  have hf : Function.Injective f := fun u v h => Fin.ext ((List.idxOf_inj (by simp)).mp h)
  have hs (u v) (h : H.Adj u v) : f u + 1 = f v ∨ f v + 1 = f u := by
    obtain ⟨hu, hv, h⟩ := covers_iff.mp (hc u v h)
    simpa only [f, List.idxOf_append_of_mem hu, List.idxOf_append_of_mem hv] using h
  refine ⟨(isAcyclic_hasse_of_linearOrder ℕ).comap ⟨f, fun {u v} h => ?_⟩ hf, fun v => ?_⟩
  · simpa only [hasse_adj, Order.covBy_iff_add_one_eq] using hs u v h
  · rw [← card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ hf]
    refine (Finset.card_le_card (t := {f v + 1, f v - 1}) fun k hk => ?_).trans Finset.card_le_two
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
    have := hs v w ((H.mem_neighborFinset v w).mp hw)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

/-- The vertices of a linear forest on a finite vertex type have distinct numbers such that the
numbers of adjacent vertices are consecutive. -/
private theorem exists_rank {V : Type} [Fintype V] (H : SimpleGraph V) : IsLinearForest H →
    ∃ f : V → ℕ, Function.Injective f ∧ ∀ u v, H.Adj u v → f u + 1 = f v ∨ f v + 1 = f u := by
  classical
  induction H using WellFoundedLT.induction with
  | ind H ih =>
  intro h
  by_cases hne : H = ⊥
  · exact ⟨fun v => (Fintype.equivFin V v).val,
      Fin.val_injective.comp (Fintype.equivFin V).injective, by simp [hne]⟩
  obtain ⟨v, u, hu⟩ := h.1.exists_leaf hne
  have huv : H.Adj u v := (hu v).mpr rfl
  have hlt : H.deleteIncidenceSet u < H :=
    lt_of_le_not_ge (H.deleteIncidenceSet_le u) fun hle =>
      (deleteIncidenceSet_adj.mp (hle huv)).2.1 rfl
  obtain ⟨f, hf, hK⟩ := ih _ hlt ⟨h.1.anti hlt.le,
    fun w => by convert (degree_le_of_le hlt.le).trans (h.2 w)⟩
  have hs (a b) (hab : H.Adj a b) (ha : a ≠ u) (hb : b ≠ u) : f a + 1 = f b ∨ f b + 1 = f a :=
    hK a b (deleteIncidenceSet_adj.mpr ⟨hab, ha, hb⟩)
  -- At most one neighbour of `v` other than `u` remains, so one side of `f v` is free for `u`.
  obtain ⟨d, hd, hside⟩ : ∃ d ≤ 1, ∀ w, H.Adj v w → w ≠ u → (f v + d ≤ f w ↔ d = 0) := by
    by_cases hw : ∃ w, H.Adj v w ∧ w ≠ u ∧ f v + 1 = f w
    · obtain ⟨w, hvw, hwu, he⟩ := hw
      refine ⟨0, Nat.zero_le _, fun x hvx hxu => iff_of_true ?_ rfl⟩
      obtain rfl : x = w := by
        by_contra hxw
        have hdeg := h.2 v
        rw [← card_neighborFinset_eq_degree] at hdeg
        exact hdeg.not_gt (Finset.two_lt_card_iff.mpr ⟨u, w, x, by simpa using huv.symm,
          by simpa using hvw, by simpa using hvx, hwu.symm, hxu.symm, Ne.symm hxw⟩)
      omega
    · refine ⟨1, le_rfl, fun x hvx hxu =>
        iff_of_false (fun hle => hw ⟨x, hvx, hxu, ?_⟩) one_ne_zero⟩
      have := hs v x hvx huv.ne' hxu
      omega
  let g (x : V) := if x = u then f v + d else if f v + d ≤ f x then f x + 1 else f x
  have up (a b) (hab : H.Adj a b) (ha : a ≠ u) (hb : b ≠ u) (he : f a + 1 = f b) :
      g a + 1 = g b := by
    have h₁ : f a = f v → (f v + d ≤ f b ↔ d = 0) := fun e => hside b (hf e ▸ hab) hb
    have h₂ : f b = f v → (f v + d ≤ f a ↔ d = 0) := fun e => hside a (hf e ▸ hab.symm) ha
    simp only [g, ha, hb, ite_false]
    split_ifs <;> omega
  refine ⟨g, fun a b hab => ?_, fun a b hab => ?_⟩
  · by_contra hne
    have := hf.ne hne
    dsimp only [g] at hab
    split_ifs at hab <;> first | omega | exact hne (by simp_all)
  · by_cases ha : a = u
    · obtain rfl := (hu b).mp (ha ▸ hab)
      simp only [g, ha, huv.ne', ite_true, ite_false]
      split_ifs <;> omega
    · by_cases hb : b = u
      · obtain rfl := (hu a).mp (hb ▸ hab.symm)
        simp only [g, hb, huv.ne', ite_true, ite_false]
        split_ifs <;> omega
      · exact (hs a b hab ha hb).imp (up a b hab ha hb) (up b a hab.symm hb ha)

/-- For a linear forest contained in the graph of an instance whose encoding has length `m`, some
list covers all its edges and has encoded length at most `2 m (2 m + 1)`. -/
private theorem exists_order {i : LinearArboricityTwoRecognitionInstance}
    {H : SimpleGraph (Fin i.1)} (hle : H ≤ Graph i) (h : IsLinearForest H) :
    ∃ p : List ℕ, (∀ u v, H.Adj u v → covers p (u.val, v.val) = true) ∧ (bitEncode p).length ≤
      2 * (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  classical
  let L := i.2.map Prod.fst ++ i.2.map Prod.snd
  have hL (u v) (huv : H.Adj u v) : u.val ∈ L := by
    obtain ⟨-, he | he⟩ := hle huv
    · exact List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) he)
    · exact List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) he)
  obtain ⟨f, hf, hs⟩ := exists_rank H h
  obtain ⟨M, hM⟩ := (Set.finite_range f).bddAbove
  let p := (((List.range (M + 1)).filterMap (Function.partialInv f)).map Fin.val).filter (· ∈ L)
  have hnd : p.Nodup := ((List.nodup_range.filterMap
    (Function.injective_of_isPartialInv_right hf.isPartialInv)).map Fin.val_injective).filter _
  have up (u v) (huv : H.Adj u v) (he : f u + 1 = f v) : covers p (u.val, v.val) = true := by
    have hin : [f u, f v] <:+: List.range (M + 1) := by
      have : f v ≤ M := hM ⟨v, rfl⟩
      refine ⟨List.range (f u), List.range' (f u + 2) (M - f v), ?_⟩
      rw [← he, show M + 1 = f u + 2 + (M - (f u + 1)) by omega]
      simp [List.range_eq_range', ← List.range'_append_1 (s := 0), List.range'_succ]
    obtain ⟨s, t, hst⟩ := ((hin.filterMap (Function.partialInv f)).map Fin.val).filter (· ∈ L)
    simp only [List.filterMap_cons, Function.partialInv_left hf, List.filterMap_nil, List.map_cons,
      List.map_nil, List.filter_cons, hL u v huv, hL v u huv.symm, decide_true, ite_true,
      List.filter_nil] at hst
    change _ = p at hst
    rw [← hst] at hnd ⊢
    have hne : u.val ≠ v.val := fun h => huv.ne (Fin.ext h)
    have ⟨hu, hv⟩ : u.val ∉ s ∧ v.val ∉ s := by simp at hnd; grind
    exact covers_iff.mpr ⟨by simp, by simp, .inl <| by
      simp [List.idxOf_append, hu, hv, hne, Nat.add_comm]⟩
  refine ⟨p, fun u v huv => (hs u v huv).elim (up u v huv) fun he =>
    covers_swap.trans (up v u huv.symm he), ?_⟩
  have hi := PolyRaw.length_encode_prod i
  have hlen : p.length ≤ 2 * (bitEncode i).length := by
    have h₁ := (hnd.subperm fun x hx => by simpa using (List.mem_filter.mp hx).2).length_le
    have h₂ := PolyRaw.length_le_encode_list i.2
    simp only [L, List.length_append, List.length_map] at h₁
    omega
  refine (PolyRaw.length_encode_list_le p _ fun x hx => ?_).trans (Nat.mul_le_mul_right _ hlen)
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter hx)
  exact (PolyRaw.length_encode_nat_mono v.isLt.le).trans (PolyRaw.length_encode_fst_le i)

private theorem sound {i : LinearArboricityTwoRecognitionInstance} {c : List ℕ × List ℕ}
    (h : check (i, c) = true) : WellFormed i ∧ LinearArboricityTwoRecognitionFeasible i := by
  obtain ⟨hw, hc⟩ := check_iff.mp h
  let H : SimpleGraph (Fin i.1) := {
    Adj := fun a b => (Graph i).Adj a b ∧ covers c.1 (a.val, b.val) = true
    symm := ⟨fun a b h => ⟨h.1.symm, covers_swap.trans h.2⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  refine ⟨hw, H, Graph i \ H, disjoint_sdiff_self_right, sup_sdiff_cancel_right fun _ _ h => h.1,
    forest_of_order fun _ _ h => h.2, forest_of_order (p := c.2) fun a b hab => ?_⟩
  obtain ⟨hg, hnot⟩ := (sdiff_adj _ _ _ _).mp hab
  have h : covers c.1 (a.val, b.val) = true ∨ covers c.2 (a.val, b.val) = true := by
    obtain ⟨-, h | h⟩ := hg
    · exact hc _ h
    · exact (hc _ h).imp covers_swap.trans covers_swap.trans
  exact h.resolve_left fun h' => hnot ⟨hg, h'⟩

private theorem complete {i : LinearArboricityTwoRecognitionInstance} (hw : WellFormed i)
    (hf : LinearArboricityTwoRecognitionFeasible i) : ∃ c, check (i, c) = true ∧
      (bitEncode c).length ≤ (12 * (Polynomial.X + 1) ^ 2).eval (bitEncode i).length := by
  obtain ⟨H, K, -, hG, hH, hK⟩ := hf
  obtain ⟨p, hp, lp⟩ := exists_order (le_sup_left.trans_eq hG) hH
  obtain ⟨q, hq, lq⟩ := exists_order (le_sup_right.trans_eq hG) hK
  refine ⟨(p, q), check_iff.mpr ⟨hw, fun e he => ?_⟩, ?_⟩
  · obtain ⟨ha, hb, hne, -⟩ := hw.2 e he
    have hg : (Graph i).Adj ⟨e.1, ha⟩ ⟨e.2, hb⟩ :=
      ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    rw [← hG, sup_adj] at hg
    exact hg.imp (hp _ _) (hq _ _)
  · simp only [PolyRaw.length_encode_prod, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
      at lp lq ⊢
    nlinarith

/-- **LINEAR ARBORICITY TWO RECOGNITION, the recognition of graphs of linear arboricity at most
`2`, belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem linearArboricityTwoRecognition_mem_NP :
    linearArboricityTwoRecognitionDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := LinearArboricityTwoRecognitionInstance) (β := List ℕ × List ℕ)
    (polyCanonical_prod cn (polyCanonical_list (polyCanonical_prod cn cn)))
    (polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dn dn)))
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list cn))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list dn))
    (fun x => ?_) polyRaw_check (fun _ _ => sound) _ (fun _ h => complete h.1 h.2)
  cases hx : bitDecode (α := LinearArboricityTwoRecognitionInstance) x <;>
    simp [linearArboricityTwoRecognitionDec, hx]

end MetaMathlibExt.Complexity.NPComplete.LinearArboricityTwoRecognition
