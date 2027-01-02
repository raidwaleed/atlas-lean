/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LongestDirectedPathDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# LONGEST DIRECTED PATH belongs to NP

The certificate lists the arcs of a path from `s` to `t` in order, each with its length. We check
that the instance is well formed, that every entry is a listed arc of the instance, and that `s`
followed by the heads of the entries is the list of their tails followed by `t`. The vertices, `s`
followed by the heads, must be distinct, and the lengths must sum to at least `K`.

A simple path has at most as many arcs as the instance lists. This matters because the vertex count
itself is given in binary and need not be polynomial in the size of the input.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LongestDirectedPath

open MetaMathlibExt BitstringEncoding
open Cslib.Algorithms.Lean.DirectedAdjacency (pathWeight)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := LongestDirectedPathInstance
private abbrev Arc := ℕ × ℕ × ℕ

private def ends (a : Arc) := (a.1, a.2.1)

private theorem edge_iff {i : Inst} {u v : Fin i.1} :
    (Graph i).Edge u v ↔ ∃ a ∈ i.2.1, ends a = (u.val, v.val) := by
  simp [Cslib.Algorithms.Lean.DirectedAdjacency.Edge, Graph, ends]

private theorem weight_eq {i : Inst} (hw : WellFormed i) {u v : Fin i.1} {a : Arc}
    (ha : a ∈ i.2.1) (he : ends a = (u.val, v.val)) : arcLength i u v = a.2.2 := by
  unfold arcLength
  cases hf : i.2.1.find? (fun b => decide (b.1 = u.val ∧ b.2.1 = v.val)) with
  | none =>
    exact absurd (decide_eq_true (show a.1 = u.val ∧ a.2.1 = v.val from Prod.mk.inj he))
      (List.find?_eq_none.mp hf a ha)
  | some b =>
    have hb := List.find?_some hf
    simp only [decide_eq_true_eq] at hb
    have hh : ends b = (u.val, v.val) := Prod.ext hb.1 hb.2
    have hba := List.inj_on_of_nodup_map hw.1 (List.mem_of_find?_eq_some hf) ha
      (hh.trans he.symm)
    subst b
    rfl

-- The entries of `c` are listed arcs that lead from `s` to `t` along distinct vertices, of total
-- length at least `K`, in a well-formed instance.
private def Check (i : Inst) (c : List Arc) : Prop :=
  WellFormed i ∧ (∀ a ∈ c, a ∈ i.2.1) ∧
    i.2.2.2.1 :: c.map (fun a => a.2.1) = c.map Prod.fst ++ [i.2.2.2.2] ∧
    (i.2.2.2.1 :: c.map fun a => a.2.1).Nodup ∧ i.2.2.1 ≤ (c.map fun a => a.2.2).sum

private instance instDecidableCheck (i : Inst) (c : List Arc) : Decidable (Check i c) := by
  unfold Check WellFormed
  infer_instance

-- In a well-formed instance, listed arcs that lead from `u` to `t` are the arcs of a chain from `u`
-- to `t` whose vertices are `u` and the heads of the arcs and whose weight is their total length.
private theorem path_of_arcs {i : Inst} (hw : WellFormed i) {t : Fin i.1} :
    ∀ {c : List Arc} {u : Fin i.1}, (∀ a ∈ c, a ∈ i.2.1) →
      u.val :: c.map (fun a => a.2.1) = c.map Prod.fst ++ [t.val] →
      ∃ p : List (Fin i.1), p.IsChainFromTo (Graph i).Edge u t ∧
        p.map Fin.val = u.val :: c.map (fun a => a.2.1) ∧
        pathWeight (arcLength i) p = (c.map fun a => a.2.2).sum
  | [], u, _, h => by
    obtain rfl : u = t := Fin.ext (List.cons.inj h).1
    exact ⟨[u], List.isChainFromTo_singleton, rfl, rfl⟩
  | a :: c, u, hc, h => by
    obtain ⟨ha, hc⟩ := List.forall_mem_cons.mp hc
    obtain ⟨hu, h⟩ := List.cons.inj h
    let v : Fin i.1 := ⟨a.2.1, (hw.2.1 a ha).2.1⟩
    have he : ends a = (u.val, v.val) := Prod.ext hu.symm rfl
    obtain ⟨p, hp, hm, hs⟩ := path_of_arcs hw (u := v) hc h
    refine ⟨u :: p, hp.cons (edge_iff.mpr ⟨a, ha, he⟩), congrArg (u.val :: ·) hm, ?_⟩
    cases p with
    | nil => exact absurd rfl hp.ne_nil
    | cons b p =>
      obtain rfl : b = v := hp.head_eq
      rw [pathWeight, weight_eq hw ha he, hs, List.map_cons, List.sum_cons]

-- Conversely, in a well-formed instance every chain from `u` to `t` comes from such a list of arcs,
-- with the same vertices and total length.
private theorem arcs_of_path {i : Inst} (hw : WellFormed i) {t : Fin i.1} :
    ∀ {p : List (Fin i.1)} {u : Fin i.1}, p.IsChainFromTo (Graph i).Edge u t →
      ∃ c : List Arc, (∀ a ∈ c, a ∈ i.2.1) ∧
        u.val :: c.map (fun a => a.2.1) = c.map Prod.fst ++ [t.val] ∧
        p.map Fin.val = u.val :: c.map (fun a => a.2.1) ∧
        pathWeight (arcLength i) p = (c.map fun a => a.2.2).sum
  | [], _, hp => absurd rfl hp.ne_nil
  | [v], u, hp => by
    obtain rfl : v = u := hp.head_eq
    obtain rfl : v = t := hp.getLast_eq
    exact ⟨[], by simp, rfl, rfl, rfl⟩
  | w :: v :: p, u, hp => by
    obtain rfl : w = u := hp.head_eq
    obtain ⟨a, ha, he⟩ := edge_iff.mp (List.isChain_cons_cons.mp hp.isChain).1
    obtain ⟨c, hc, h, hm, hs⟩ := arcs_of_path hw hp.of_cons_cons
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    refine ⟨a :: c, List.forall_mem_cons.mpr ⟨ha, hc⟩, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.map_cons, h₁, h₂, h, List.cons_append]
    · rw [List.map_cons, hm, List.map_cons, h₂]
    · rw [pathWeight, weight_eq hw ha he, hs, List.map_cons, List.sum_cons]

private theorem sound {i : Inst} {c : List Arc} (h : Check i c) :
    WellFormed i ∧ LongestDirectedPathFeasible i := by
  obtain ⟨hw, hc, he, hd, hk⟩ := h
  obtain ⟨p, hp, hm, hs⟩ := path_of_arcs hw (u := ⟨_, hw.2.2.2.1⟩) (t := ⟨_, hw.2.2.2.2⟩) hc he
  exact ⟨hw, _, _, rfl, rfl, p, hp, List.Nodup.of_map _ (hm ▸ hd), hs ▸ hk⟩

-- A well-formed instance with a simple path from `s` to `t` of length at least `K` has an accepted
-- certificate of encoded length at most `m (2 m + 1)`, `m` the encoded length of the instance: the
-- arcs of the path, which are distinct and listed.
private theorem complete {i : Inst} (hw : WellFormed i) (hf : LongestDirectedPathFeasible i) :
    ∃ c, Check i c ∧
      (bitEncode c).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨s, t, hs, ht, p, hp, hd, hk⟩ := hf
  obtain ⟨c, hc, he, hm, hl⟩ := arcs_of_path hw hp
  have hd := hm ▸ hd.map Fin.val_injective
  have hE : (bitEncode i.2.1).length ≤ (bitEncode i).length :=
    (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
  refine ⟨c, ⟨hw, hc, hs ▸ ht ▸ he, hs ▸ hd, hl ▸ hk⟩,
    (PolyRaw.length_encode_list_le c _ fun a ha =>
      (PolyRaw.length_encode_mem_le (hc a ha)).trans hE).trans (Nat.mul_le_mul_right _ ?_)⟩
  exact (((List.nodup_cons.mp hd).2.of_map _).subperm hc).length_le.trans
    ((PolyRaw.length_le_encode_list _).trans hE)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyCheck : PolyRaw fun q : Inst × List Arc => decide (Check q.1 q.2) := by
  simp only [Check, WellFormed, ← List.dedup_eq_self, ne_eq, Bool.decide_and, decide_not,
    List.decide_forall_mem]
  fun_prop

/-- **LONGEST DIRECTED PATH belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem longestDirectedPath_mem_NP :
    longestDirectedPathDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ca : PolyCanonical Arc := polyCanonical_prod cn (polyCanonical_prod cn cn)
  have da : PolyDecodable Arc := polyDecodable_prod dn (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (α := Inst) (β := List Arc)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list ca) ca))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list da) da))
    (polyCanonical_list ca) (polyDecodable_list da)
    (P := fun i => WellFormed i ∧ LongestDirectedPathFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.X * (2 * Polynomial.X + 1)) fun i h => ?_
  · cases h : bitDecode (α := Inst) x <;> simp [longestDirectedPathDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.LongestDirectedPath
