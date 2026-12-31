/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphMotifDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Finset.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# GRAPH MOTIF belongs to NP

List the selected vertices in the order of the motif, so that even repeated colors can be
checked in lockstep. A second list gives a rank for each vertex (defaulting to zero for
missing entries). Some selected root must be reachable from each selected vertex by steps
to selected neighbors of strictly lower rank. The verifier checks for a first step from
each non-root vertex; distances in the induced graph supply the ranks. For a feasible
instance on `n` vertices, `complete` builds two such lists of length at most `n` with entries
below `n`. A well-formed instance lists `n` colors, so a yes-instance whose encoding has `m`
bits has an accepted certificate of at most `7 (m + 1)²` bits.

The verifier tests `WellFormed` and `Valid` on the decoded instance and certificate. `polyVerify`
shows that this test is raw polynomial-time, and the shared theorem `mem_NP_of_polyRaw` then
gives `graphMotif_mem_NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphMotif

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The certificate on decoded data -/

private def Valid (i : GraphMotifInstance) (vs ds : List ℕ) : Prop :=
  (∀ v ∈ vs, v < i.1) ∧ vs.Nodup ∧ (vs.map fun v => i.2.2.1.getD v 0) = i.2.2.2 ∧
    ∃ r ∈ vs, ∀ v ∈ vs, v = r ∨ ∃ u ∈ vs, ds.getD u 0 < ds.getD v 0 ∧
      ((v, u) ∈ i.2.1 ∨ (u, v) ∈ i.2.1)

private theorem sound {i : GraphMotifInstance} {vs ds : List ℕ} (h : Valid i vs ds) :
    GraphMotifFeasible i := by
  obtain ⟨hb, hn, hc, r, hr, step⟩ := h
  let T : Finset ℕ := ⟨vs, Multiset.coe_nodup.mpr hn⟩
  have ht : ∀ v ∈ T, v < i.1 := hb
  let S := T.attachFin ht
  let G := (Graph i).induce (S : Set (Fin i.1))
  let root : S := ⟨⟨r, hb r hr⟩, (Finset.mem_attachFin ht).mpr hr⟩
  have reach (v : S) : G.Reachable v root := by
    induction hd : ds.getD v.val.val 0 using Nat.strong_induction_on generalizing v with
    | _ d ih =>
      rcases step v.val.val ((Finset.mem_attachFin ht).mp v.property) with he | ⟨u, hu, hl, hu'⟩
      · have : v = root := Subtype.ext (Fin.ext he)
        rw [this]
      · let w : S := ⟨⟨u, hb u hu⟩, (Finset.mem_attachFin ht).mpr hu⟩
        have ha : G.Adj v w := by
          refine ⟨?_, hu'⟩
          intro hvw
          have : v.val.val = u := congrArg Fin.val hvw
          rw [this] at hl
          exact lt_irrefl _ hl
        exact ha.reachable.trans (ih _ (hl.trans_eq hd) w rfl)
  refine ⟨S, (SimpleGraph.connected_iff _).mpr
    ⟨fun u v => (reach u).trans (reach v).symm, ⟨root⟩⟩, ?_⟩
  let f := fun v => i.2.2.1.getD v 0
  change S.val.map (f ∘ Fin.valEmbedding) = _
  rw [← Multiset.map_map, ← Finset.map_val, Finset.map_valEmbedding_attachFin]
  exact congrArg (fun l : List ℕ => (l : Multiset ℕ)) hc

private theorem complete {i : GraphMotifInstance} (h : GraphMotifFeasible i) :
    ∃ vs ds : List ℕ, Valid i vs ds ∧ vs.length ≤ i.1 ∧ ds.length ≤ i.1 ∧
      ∀ d ∈ ds, d < i.1 := by
  classical
  obtain ⟨S, hG, hm⟩ := h
  let G := (Graph i).induce (S : Set (Fin i.1))
  obtain ⟨r⟩ := hG.nonempty
  let T := S.map Fin.valEmbedding
  let f := fun v => i.2.2.1.getD v 0
  have hp : i.2.2.2.Perm (T.toList.map f) := by
    apply Multiset.coe_eq_coe.mp
    rw [← Multiset.map_coe, Finset.coe_toList, Finset.map_val, Multiset.map_map]
    exact hm.symm
  -- Lift the permutation of colors, without assuming the coloring is injective.
  have hl : Relation.Comp (fun a b => a = List.map f b) List.Perm i.2.2.2 T.toList := by
    rw [List.eq_map_comp_perm]
    exact hp
  obtain ⟨vs, hvs, hperm⟩ := hl
  have mem (v : ℕ) : v ∈ vs ↔ ∃ u : S, u.val.val = v := by
    rw [hperm.mem_iff, Finset.mem_toList, Finset.mem_map]
    simp [Subtype.exists]
  let rank (v : Fin i.1) := if hv : v ∈ S then G.dist r ⟨v, hv⟩ else 0
  let ds := List.ofFn rank
  have get (v : S) : ds.getD v.val.val 0 = G.dist r v := by
    rw [List.getD_eq_getElem _ _ (by simp [ds]), List.getElem_ofFn]
    simp [rank, v.property]
  refine ⟨vs, ds, ⟨?_, hperm.nodup_iff.mpr T.nodup_toList, hvs.symm,
    r.val.val, (mem _).mpr ⟨r, rfl⟩, ?_⟩, ?_, by simp [ds], ?_⟩
  · intro v hv
    obtain ⟨u, rfl⟩ := (mem v).mp hv
    exact u.val.isLt
  · intro a ha
    obtain ⟨v, rfl⟩ := (mem a).mp ha
    by_cases hv : v = r
    · left; rw [hv]
    obtain ⟨u, hu, hd⟩ := SimpleGraph.exists_parent (G := G) hG hv
    exact Or.inr ⟨u.val.val, (mem _).mpr ⟨u, rfl⟩, by rw [get, get]; omega,
      (SimpleGraph.induce_adj.mp hu).2⟩
  · rw [hperm.length_eq, Finset.length_toList, Finset.card_map]
    simpa using Finset.card_le_univ S
  · intro d hd
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hd
    have hcard : Fintype.card S ≤ i.1 := by simpa using Finset.card_le_univ S
    unfold rank
    split
    · rename_i hv
      obtain ⟨p, hpath, hp⟩ := (hG.preconnected r ⟨v, hv⟩).exists_path_of_dist
      exact lt_of_eq_of_lt hp.symm (lt_of_lt_of_le hpath.length_lt hcard)
    · exact Nat.zero_lt_of_lt v.isLt

/-! ### Membership in NP -/

open Classical in
/-- Testing `WellFormed` and `Valid` on a decoded instance and certificate is raw
polynomial-time. -/
private theorem polyVerify : PolyRaw fun q : GraphMotifInstance × List ℕ × List ℕ =>
    decide (WellFormed q.1 ∧ Valid q.1 q.2.1 q.2.2) := by
  simp only [WellFormed, Valid, ← List.dedup_eq_self, ne_eq, Bool.decide_and, Bool.decide_or,
    List.decide_forall_mem, List.decide_exists_mem, decide_not]
  fun_prop

/-- **GRAPH MOTIF belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem graphMotif_mem_NP :
    graphMotifDec ∈ Cslib.Complexity.NP := by
  classical
  have nats := polyCanonical_list polyCanonical_nat
  have nats' := polyDecodable_list polyDecodable_nat
  have edges := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have edges' := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have cert := polyCanonical_prod nats nats
  have cert' := polyDecodable_prod nats' nats'
  refine mem_NP_of_polyRaw (α := GraphMotifInstance) (P := fun i => WellFormed i ∧
      GraphMotifFeasible i) (polyCanonical_prod polyCanonical_nat (polyCanonical_prod edges cert))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod edges' cert')) cert cert'
    (fun x => ?_) polyVerify (fun i c h => ?_) (Polynomial.C 7 * (Polynomial.X + 1) ^ 2) ?_
  · cases hx : bitDecode (α := GraphMotifInstance) x <;> simp [graphMotifDec, hx]
  · obtain ⟨hw, hv⟩ := of_decide_eq_true h
    exact ⟨hw, sound hv⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨vs, ds, hv, lv, ld, hd⟩ := complete hf
    refine ⟨(vs, ds), decide_eq_true ⟨hw, hv⟩, ?_⟩
    have hn : i.1 ≤ (bitEncode i).length := by
      have hc := PolyRaw.length_le_encode_list i.2.2.1
      simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
      have := hw.2
      omega
    have bv := bounded_nat_list_encode_length_le vs i.1 lv hv.1
    have bd := bounded_nat_list_encode_length_le ds i.1 ld hd
    simp only [PolyRaw.encode_pair, List.length_append, length_delimit, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    nlinarith

end MetaMathlibExt.Complexity.NPComplete.GraphMotif
