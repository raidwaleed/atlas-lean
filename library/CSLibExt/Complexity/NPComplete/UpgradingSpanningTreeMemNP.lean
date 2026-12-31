/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpgradingSpanningTreeDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# UPGRADING SPANNING TREE belongs to NP

The verifier checks the input and both budgets using a proposed tree sublist, a list of
upgraded vertices and vertex ranks (defaulting to zero). It checks that the sublist has
`n - 1` edges on `n > 0` vertices and that each nonzero vertex has a lower-ranked neighbor
in the sublist. This certifies connectivity and hence, by the edge count, a spanning tree.
For a well-formed feasible instance, distances to vertex zero in a feasible tree supply ranks
below the vertex count, which is the length of the input cost list.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UpgradingSpanningTree

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp Cslib.Complexity.PolyTimeKit

private abbrev Edge := ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev Pairs := List (ℕ × ℕ)
private abbrev Bits := List Bool
private abbrev Bill := ℕ × List ℕ
private abbrev Cert := List Edge × List ℕ × List ℕ

private def ends (e : Edge) : ℕ × ℕ := (e.1, e.2.1)

private def charge (T : Pairs) (W : List ℕ) (e : Edge) : ℕ :=
  if ends e ∈ T then upgradedWeight W.toFinset e else 0

-- The encoded examples in the test module exercise summation and individual edge charges.
private def total (r : Bits) : Bool :=
  match bitDecode (α := Bill) r with
  | some (t, xs) => decide (xs.sum = t)
  | none => false

private theorem total_encode (t : ℕ) (xs : List ℕ) :
    total (bitEncode (t, xs)) = true ↔ xs.sum = t := by
  simp [total]

private def weightRow (tw e y : Bits) : Bool :=
  match bitDecode (α := Pairs × List ℕ) tw, bitDecode (α := Edge) e, bitDecode (α := ℕ) y with
  | some (T, W), some a, some b => decide (charge T W a = b)
  | _, _, _ => false

/-! ### Certifying connectivity -/

private def rankCheck (n : ℕ) (T : Pairs) (R : List ℕ) : Bool :=
  (List.range n).all fun v => decide (v = 0) || (List.range n).any fun u =>
    decide (R.getD u 0 < R.getD v 0) && (decide ((v, u) ∈ T) || decide ((u, v) ∈ T))

private theorem connected_of_ranks {n : ℕ} {T : Pairs} {R : List ℕ} (hn : 0 < n)
    (h : rankCheck n T R = true) : (edgeGraph n T).Connected := by
  simp only [rankCheck, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at h
  refine (edgeGraph n T).connected_iff_exists_forall_reachable.mpr ⟨⟨0, hn⟩, fun v => ?_⟩
  induction v using (measure (fun v : Fin n => R.getD v.val 0)).wf.induction with
  | h v ih =>
    rcases h v.val v.isLt with hv | ⟨u, hu, hlt, he⟩
    · rw [show v = ⟨0, hn⟩ from Fin.ext hv]
    · have ha : (edgeGraph n T).Adj v ⟨u, hu⟩ := by
        rw [edgeGraph, SimpleGraph.fromRel_adj]
        exact ⟨fun heq => hlt.ne (congrArg (fun i : Fin n => R.getD i.val 0) heq.symm), he⟩
      exact (ih ⟨u, hu⟩ hlt).trans ha.symm.reachable

private theorem exists_ranks {n : ℕ} {T : Pairs} (hc : (edgeGraph n T).Connected) :
    ∃ R, rankCheck n T R = true ∧ (bitEncode R).length ≤ n * (2 * n + 1) := by
  obtain ⟨a⟩ := hc.nonempty
  let root : Fin n := ⟨0, Nat.zero_lt_of_lt a.isLt⟩
  let d := fun v => (edgeGraph n T).dist v root
  refine ⟨List.ofFn d, ?_, bounded_nat_list_encode_length_le _ n (by simp) ?_⟩
  · simp only [rankCheck, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    intro v hv
    by_cases hz : v = 0
    · exact Or.inl hz
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist ⟨v, hv⟩ root
    have hne : ¬p.Nil := p.not_nil_of_ne fun e => hz (congrArg Fin.val e)
    refine Or.inr ⟨p.snd.val, p.snd.isLt, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hv),
        List.getElem_ofFn, List.getElem_ofFn]
      exact (SimpleGraph.dist_le p.tail).trans_lt
        (Nat.lt_of_succ_le ((p.length_tail_add_one hne).trans hp).le)
    · exact (p.adj_snd hne).2
  · intro k hk
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hk
    obtain ⟨p, hp, he⟩ := hc.exists_path_of_dist v root
    simpa only [he, Nat.card_fin] using hp.length_lt_natCard

/-! ### Recovering the weighted tree -/

-- An unordered edge determines its unique representative in a well-formed list.
private theorem edgeCount {n : ℕ} {E : Pairs} (hd : E.Nodup)
    (h : ∀ p ∈ E, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2 ∧ (p.2, p.1) ∉ E) :
    Nat.card (edgeGraph n E).edgeSet = E.length := by
  let f : ↥E.toFinset → ↥(edgeGraph n E).edgeSet := fun p => by
    obtain ⟨ha, hb, hne, -⟩ := h p.val (List.mem_toFinset.mp p.property)
    refine ⟨s(⟨p.val.1, ha⟩, ⟨p.val.2, hb⟩), ?_⟩
    rw [SimpleGraph.mem_edgeSet, edgeGraph, SimpleGraph.fromRel_adj]
    exact ⟨fun he => hne (congrArg Fin.val he), Or.inl (List.mem_toFinset.mp p.property)⟩
  have hi : Function.Injective f := by
    rintro ⟨⟨a,b⟩, hab⟩ ⟨⟨c,d⟩, hcd⟩ he
    have he' := congrArg Subtype.val he
    simp only [f, Sym2.eq_iff, Fin.mk.injEq] at he'
    rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (h _ (List.mem_toFinset.mp hab)).2.2.2 (List.mem_toFinset.mp hcd) |>.elim
  have hs : Function.Surjective f := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, edgeGraph, SimpleGraph.fromRel_adj] at he
      rcases he.2 with hab | hba
      · exact ⟨⟨_, List.mem_toFinset.mpr hab⟩, Subtype.ext rfl⟩
      · exact ⟨⟨_, List.mem_toFinset.mpr hba⟩, Subtype.ext Sym2.eq_swap⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩), Nat.card_eq_fintype_card,
    Fintype.card_coe, List.toFinset_card_of_nodup hd]

private theorem tree_iff {n : ℕ} {L U : List Edge} (hd : (L.map ends).Nodup)
    (he : ∀ e ∈ L, e.1 < n ∧ e.2.1 < n ∧ e.1 ≠ e.2.1 ∧ (e.2.1, e.1) ∉ L.map ends)
    (hs : U.Sublist L) :
    (edgesGraph n U).IsTree ↔ (edgesGraph n U).Connected ∧ U.length + 1 = n := by
  have h := hs.map ends
  change (edgeGraph n (U.map ends)).IsTree ↔ _
  rw [SimpleGraph.isTree_iff_connected_and_card, edgeCount (h.nodup hd) ?_, Nat.card_fin,
    List.length_map]
  · rfl
  · intro p hp
    obtain ⟨e, hu, rfl⟩ := List.mem_map.mp hp
    obtain ⟨ha, hb, hn, hr⟩ := he e (hs.subset hu)
    exact ⟨ha, hb, hn, fun h' => hr (h.subset h')⟩

private def selected (L : List Edge) (T : Pairs) := L.filter fun e => decide (ends e ∈ T)

private theorem selected_eq {L U : List Edge} (hd : (L.map ends).Nodup) (hs : U.Sublist L) :
    selected L (U.map ends) = U := by
  have hp : ((selected L (U.map ends)).map ends).Perm (U.map ends) := by
    refine (List.perm_ext_iff_of_nodup ((List.filter_sublist.map ends).nodup hd)
      ((hs.map ends).nodup hd)).mpr ?_
    intro p
    change p ∈ (L.filter ((fun a => decide (a ∈ U.map ends)) ∘ ends)).map ends ↔ _
    rw [← List.filter_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨(hs.map ends).subset h, h⟩⟩
  have hu : selected U (U.map ends) = U :=
    List.filter_eq_self.mpr fun e he => decide_eq_true (List.mem_map_of_mem he)
  have hsub : U.Sublist (selected L (U.map ends)) := by
    simpa only [hu] using (show (selected U (U.map ends)).Sublist (selected L (U.map ends))
      from hs.filter _)
  exact (hsub.eq_of_length (by simpa using hp.length_eq.symm)).symm

private theorem charge_sum (L : List Edge) (T : Pairs) (W : List ℕ) :
    (L.map (charge T W)).sum = ((selected L T).map (upgradedWeight W.toFinset)).sum := by
  unfold charge selected
  rw [List.sum_map_ite]
  simp

/-! ### The typed verifier -/

private def check (z : UpgradingSpanningTreeInstance × Cert) : Bool :=
  let n := z.1.1
  let L := z.1.2.1
  let C := z.1.2.2.1
  let D := z.1.2.2.2.1
  let K := z.1.2.2.2.2
  let U := z.2.1
  let W := z.2.2.1
  let E := L.map ends
  let T := U.map ends
  decide (E.dedup = E) &&
    L.all (fun e => decide (e.1 < n ∧ e.2.1 < n) && !decide (e.1 = e.2.1) &&
      !decide ((e.2.1, e.1) ∈ E)) &&
    L.all (fun e => decide (e.2.2.2.2 ≤ e.2.2.2.1 ∧ e.2.2.2.1 ≤ e.2.2.1)) &&
    decide (C.length = n) && decide (0 < K) &&
    decide (selected L T = U) && decide (U.length + 1 = n) &&
    -- Bound the loops by the cost list length even when the binary vertex count is wrong.
    rankCheck C.length T z.2.2.2 &&
    W.all (fun v => decide (v < n)) && decide (W.dedup = W) &&
    decide ((W.map fun v => C.getD v 0).sum ≤ K) &&
    decide ((L.map (charge T W)).sum ≤ D)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem checkPoly : PolyRaw check := by
  unfold check rankCheck selected charge ends
  simp only [upgradedWeight, List.mem_toFinset, ite_or]
  fun_prop

private theorem sound {n D K : ℕ} {L U : List Edge} {C W R : List ℕ}
    (h : check ((n, L, C, D, K), U, W, R) = true) : WellFormed (n, L, C, D, K) ∧
      UpgradingSpanningTreeFeasible (n, L, C, D, K) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, List.dedup_eq_self, and_assoc] at h
  obtain ⟨hd, he, ho, hc, hk, hu, hl, hr, hw, hnd, ha, hb⟩ := h
  have hs : U.Sublist L := hu ▸ (show (selected L (U.map ends)).Sublist L from List.filter_sublist)
  rw [hc] at hr
  have ht : (edgesGraph n U).Connected := connected_of_ranks (by omega) hr
  refine ⟨⟨⟨hd, he⟩, ht.mono ?_, ho, hc, hk⟩, W.toFinset, ?_, ?_, U, hs,
    (tree_iff hd he hs).mpr ⟨ht, hl⟩, ?_⟩
  · intro u v h
    simp only [edgesGraph, edgeGraph, SimpleGraph.fromRel_adj] at h ⊢
    exact ⟨h.1, h.2.imp (fun h => (hs.map ends).subset h) (fun h => (hs.map ends).subset h)⟩
  · exact fun v hv => Finset.mem_range.mpr (hw v (List.mem_toFinset.mp hv))
  · rw [List.sum_toFinset _ hnd]
    exact ha
  · rwa [charge_sum, hu] at hb

private theorem complete {n D K : ℕ} {L : List Edge} {C : List ℕ}
    (h : WellFormed (n, L, C, D, K)) (hf : UpgradingSpanningTreeFeasible (n, L, C, D, K)) :
    ∃ z : Cert, check ((n, L, C, D, K), z) = true ∧
      (bitEncode z).length ≤ 10 * ((bitEncode (n, L, C, D, K)).length + 1) ^ 2 := by
  obtain ⟨⟨hd, he⟩, -, ho, hc, hk⟩ := h
  obtain ⟨W, hw, ha, U, hs, ht, hb⟩ := hf
  obtain ⟨ht', hl⟩ := (tree_iff hd he hs).mp ht
  obtain ⟨R, hr, hR⟩ := exists_ranks (T := U.map ends) ht'
  refine ⟨(U, W.toList, R), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, List.dedup_eq_self, and_assoc]
    refine ⟨hd, he, ho, hc, hk, selected_eq hd hs, hl, hc.symm ▸ hr,
      fun v hv => Finset.mem_range.mp (hw (Finset.mem_toList.mp hv)), W.nodup_toList, ?_, ?_⟩
    · rw [← List.sum_toFinset _ W.nodup_toList, Finset.toList_toFinset]
      exact ha
    · rw [charge_sum, selected_eq hd hs, Finset.toList_toFinset]
      exact hb
  · have hW := bounded_nat_list_encode_length_le W.toList n
      (by simpa using Finset.card_le_card hw)
      (fun _ hv => Finset.mem_range.mp (hw (Finset.mem_toList.mp hv)))
    let m := (bitEncode (n, L, C, D, K)).length
    have hn : n ≤ m := by
      change C.length = n at hc
      simp only [m, length_bitEncode_prod]
      have := length_le_length_bitEncode C
      omega
    have hU : (bitEncode U).length ≤ m := (length_bitEncode_sublist hs).trans (by
      change (bitEncode L).length ≤ m
      simp only [m, length_bitEncode_prod]
      omega)
    have hbound : n * (2 * n + 1) ≤ m * (2 * m + 1) := Nat.mul_le_mul hn (by omega)
    rw [length_bitEncode_prod, length_bitEncode_prod]
    nlinarith only [hU, hW.trans hbound, hR.trans hbound]

/-- **UPGRADING SPANNING TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem upgradingSpanningTree_mem_NP :
    upgradingSpanningTreeDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn
    (polyCanonical_prod cn (polyCanonical_prod cn cn))))
  have de := polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn
    (polyDecodable_prod dn (polyDecodable_prod dn dn))))
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ UpgradingSpanningTreeFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod ce (polyCanonical_prod (polyCanonical_list cn)
      (polyCanonical_prod cn cn))))
    (polyDecodable_prod dn (polyDecodable_prod de (polyDecodable_prod (polyDecodable_list dn)
      (polyDecodable_prod dn dn))))
    (polyCanonical_prod ce (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list cn)))
    (polyDecodable_prod de (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list dn)))
    (fun x => ?_) checkPoly (fun _ _ => sound) (Polynomial.C 10 * (Polynomial.X + 1) ^ 2)
    (fun i h => ?_)
  · cases hx : bitDecode (α := UpgradingSpanningTreeInstance) x <;>
      simp [upgradingSpanningTreeDec, hx]
  · simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one] using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.UpgradingSpanningTree
