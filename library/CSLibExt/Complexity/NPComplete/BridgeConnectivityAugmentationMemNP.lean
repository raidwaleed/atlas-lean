/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BridgeConnectivityAugmentationDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# BRIDGE-CONNECTIVITY AUGMENTATION belongs to NP

A certificate lists the added edges and some rank lists. For all vertices `a` and `b`, one of the
rank lists must witness connectivity after the edge between `a` and `b`, if any, is deleted: every
vertex other than zero has a remaining neighbour of smaller rank. Distances from vertex zero
suffice. Every loop runs over a supplied list or over the row indices of the weight matrix, never
up to an unchecked binary number.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BridgeConnectivityAugmentation

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open BiconnectivityAugmentation (weight BiconnectivityAugmentationInstance)
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolyTimeKit
  (length_bitEncode_list_le length_bitEncode_prod length_le_length_bitEncode size_le_self)

private abbrev Inst := BiconnectivityAugmentationInstance

-- The added edges and the rank lists.
private abbrev Cert := List (ℕ × ℕ) × List (List ℕ)

/-! ### The verifier -/

-- `u` and `v` are distinct and joined by an entry of `L` other than the edge between `a` and `b`.
private def joined (L : List (ℕ × ℕ)) (a b u v : ℕ) : Bool :=
  !decide (u = v) && !decide ((u, v) = (a, b)) && !decide ((u, v) = (b, a)) &&
    (decide ((u, v) ∈ L) || decide ((v, u) ∈ L))

-- Accepts if the instance is well formed, the added edges `A` join distinct vertices and weigh at
-- most `B` in total, and for all vertices `a` and `b` some rank list `r` in `D` works: every vertex
-- `u` other than zero keeps a neighbour `v` of smaller rank without the edge between `a` and `b`.
private def check (z : Inst × Cert) : Bool :=
  let ((n, E, W, B), A, D) := z
  let R := List.range W.length
  decide (0 < n) && decide (E.dedup = E) && E.all (fun e => decide (e.1 < n) &&
    decide (e.2 < n) && !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ E)) &&
  decide (W.length = n) && W.all (fun r => decide (r.length = n)) &&
  R.all (fun u => R.all fun v => decide (weight W u v = weight W v u) &&
    (decide (u = v) || decide (0 < weight W u v))) && decide (0 < B) &&
  A.all (fun e => decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2)) &&
  !decide (B < (A.map fun e => weight W e.1 e.2).sum) &&
  R.all fun a => R.all fun b => D.any fun r => R.all fun u => decide (u = 0) || R.any fun v =>
    joined (E ++ A) a b u v && decide (r.getD v 0 < r.getD u 0)

attribute [local fun_prop] PolyRaw.listSum in
private theorem polyCheck : PolyRaw check := by
  unfold check joined weight
  fun_prop

private theorem check_iff {i : Inst} {c : Cert} : check (i, c) = true ↔ WellFormed i ∧
    (∀ e ∈ c.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2) ∧
    (c.1.map fun e => weight i.2.2.1 e.1 e.2).sum ≤ i.2.2.2 ∧
    ∀ a < i.1, ∀ b < i.1, ∃ r ∈ c.2, ∀ u < i.1, u ≠ 0 →
      ∃ v < i.1, joined (i.2.1 ++ c.1) a b u v = true ∧ r.getD v 0 < r.getD u 0 := by
  obtain ⟨n, E, W, B⟩ := i
  by_cases hn : W.length = n
  · simp only [check, WellFormed, hn, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
      List.mem_range, List.dedup_eq_self, not_lt, or_iff_not_imp_left, imp_and, forall_and,
      and_assoc, ne_eq, true_and]
  · simp [check, WellFormed, hn]

private theorem joined_iff {n : ℕ} {L : List (ℕ × ℕ)} {a b u v : Fin n} :
    joined L a b u v = true ↔ ((edgeGraph n L).deleteEdges {s(a, b)}).Adj u v := by
  simp [joined, edgeGraph, SimpleGraph.fromRel_adj, Fin.ext_iff]
  tauto

/-! ### Soundness -/

private theorem check_sound {i : Inst} {c : Cert} (h : check (i, c) = true) :
    WellFormed i ∧ BridgeConnectivityAugmentationFeasible i := by
  obtain ⟨hw, ha, hs, hr⟩ := check_iff.mp h
  refine ⟨hw, c.1, ha, hs, SimpleGraph.isEdgeConnected_two_iff_forall_preconnected.mpr ?_⟩
  refine Sym2.ind fun a b => ?_
  obtain ⟨r, -, hr⟩ := hr a a.isLt b b.isLt
  have reach (u : Fin i.1) :
      ((edgeGraph i.1 (i.2.1 ++ c.1)).deleteEdges {s(a, b)}).Reachable u ⟨0, hw.1⟩ := by
    induction u using (measure fun u : Fin i.1 => r.getD u 0).wf.induction with
    | h u ih =>
      by_cases hu : u.val = 0
      · exact (show u = ⟨0, hw.1⟩ from Fin.ext hu) ▸ .rfl
      obtain ⟨v, hv, hadj, hlt⟩ := hr u u.isLt hu
      exact (joined_iff (v := ⟨v, hv⟩).mp hadj).reachable.trans (ih ⟨v, hv⟩ hlt)
  exact fun u v => (reach u).trans (reach v).symm

/-! ### Completeness -/

-- A yes-instance has an accepted certificate of polynomially bounded encoded length: a list of
-- added edges without repetitions, and for all vertices `a` and `b` the distances from vertex zero
-- without the edge between `a` and `b`.
private theorem check_complete {i : Inst} (hw : WellFormed i)
    (hf : BridgeConnectivityAugmentationFeasible i) : ∃ c, check (i, c) = true ∧
      (bitEncode c).length ≤ (4 * Polynomial.X ^ 4 + 14 * Polynomial.X ^ 3 +
        7 * Polynomial.X ^ 2 + 1 : Polynomial ℕ).eval (bitEncode i).length := by
  obtain ⟨A, ha, hb, hc⟩ := hf
  let G := edgeGraph i.1 (i.2.1 ++ A)
  have hG : edgeGraph i.1 (i.2.1 ++ A.dedup) = G := by
    ext u v
    simp [G, edgeGraph, SimpleGraph.fromRel_adj]
  have hd (e : Sym2 (Fin i.1)) : (G.deleteEdges {e}).Connected :=
    { preconnected := SimpleGraph.isEdgeConnected_two_iff_forall_preconnected.mp hc e
      nonempty := ⟨⟨0, hw.1⟩⟩ }
  let ranks (p : Fin i.1 × Fin i.1) : List ℕ :=
    List.ofFn fun u => (G.deleteEdges {s(p.1, p.2)}).dist ⟨0, hw.1⟩ u
  refine ⟨(A.dedup, (List.finRange i.1 ×ˢ List.finRange i.1).map ranks), check_iff.mpr
    ⟨hw, fun e he => ha e (List.mem_dedup.mp he), ((A.dedup_sublist.map _).sum_le_sum
      fun _ _ => Nat.zero_le _).trans hb, fun a ha b hb => ⟨ranks (⟨a, ha⟩, ⟨b, hb⟩),
      List.mem_map_of_mem (by simp), fun u hu h0 => ?_⟩⟩, ?_⟩
  · obtain ⟨v, hv, hlt⟩ := SimpleGraph.exists_parent (hd s(⟨a, ha⟩, ⟨b, hb⟩)) (s := ⟨0, hw.1⟩)
      (v := ⟨u, hu⟩) fun h => h0 (congrArg Fin.val h)
    refine ⟨v, v.isLt, joined_iff (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (u := ⟨u, hu⟩).mpr (hG ▸ hv), ?_⟩
    simp [ranks, hu, ← hlt]
  have hN : i.1 ≤ (bitEncode i).length := by
    have := length_le_length_bitEncode i.2.2.1
    rw [hw.2.2.2.1] at this
    simp only [length_bitEncode_prod]
    omega
  rw [length_bitEncode_prod (A.dedup, _)]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  generalize (bitEncode i).length = N at hN ⊢
  have size {m : ℕ} (h : m < i.1) : (bitEncode m).length ≤ N := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (size_le_self m).trans (h.le.trans hN)
  have hA := length_bitEncode_list_le (l := A.dedup) (m := 3 * N + 1) fun e he => by
    obtain ⟨h1, h2, -⟩ := ha e (List.mem_dedup.mp he)
    have := size h1
    have := size h2
    rw [length_bitEncode_prod]
    omega
  have hl := (List.nodup_dedup A).length_le_of_subset (l₂ := List.range i.1 ×ˢ List.range i.1)
    fun e he => by
      obtain ⟨h1, h2, -⟩ := ha e (List.mem_dedup.mp he)
      exact List.mem_product.mpr ⟨List.mem_range.mpr h1, List.mem_range.mpr h2⟩
  have hD := length_bitEncode_list_le (l := (List.finRange i.1 ×ˢ List.finRange i.1).map ranks)
    (m := N * (2 * N + 1)) <| List.forall_mem_map.mpr fun p _ => by
      refine (length_bitEncode_list_le (m := N) fun d h => ?_).trans
        (Nat.mul_le_mul_right _ (by simpa [ranks] using hN))
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp h
      obtain ⟨q, hq, h⟩ := (hd s(p.1, p.2)).exists_path_of_dist ⟨0, hw.1⟩ u
      exact size (by simpa [h] using hq.length_lt)
  simp only [List.length_map, List.length_product, List.length_finRange, List.length_range] at hl hD
  have hN2 := Nat.mul_le_mul hN hN
  have := hA.trans (Nat.mul_le_mul_right _ (hl.trans hN2))
  have := hD.trans (Nat.mul_le_mul_right _ hN2)
  linarith

/-- **BRIDGE-CONNECTIVITY AUGMENTATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem bridgeConnectivityAugmentation_mem_NP :
    bridgeConnectivityAugmentationDec ∈ Cslib.Complexity.NP := by
  have ce := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have de := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have cr := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have dr := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod ce
      (polyCanonical_prod cr polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod de
      (polyDecodable_prod dr polyDecodable_nat)))
    (polyCanonical_prod ce cr) (polyDecodable_prod de dr)
    (P := fun i => WellFormed i ∧ BridgeConnectivityAugmentationFeasible i) (fun x => ?_)
    polyCheck (fun _ _ h => check_sound h) _ fun _ h => check_complete h.1 h.2
  cases h : bitDecode (α := Inst) x <;> simp [bridgeConnectivityAugmentationDec, h]

end MetaMathlibExt.Complexity.NPComplete.BridgeConnectivityAugmentation
