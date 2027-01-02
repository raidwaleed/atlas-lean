/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SetPackingSetSizeAtMostThreeDefs
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.Dedup

/-!
# SAT reduces to SET PACKING with sets of size at most three

The reduction composes the one from SAT to EXACT COVER BY 3-SETS with the following step. If the
intermediate bit string does not decode to a pair `(q, C)` of a natural number and a list of lists
of natural numbers, or if some list of `C` has a length other than three, the step returns the
encoding of `(0, [], 0)`, which is rejected because its bound is `0`. Otherwise it returns the
encoding of `(0, [] :: C, 1)` when `q = 0` and of `(3q, C, q)` when `q > 0`. Lists with a repeated
entry or an entry out of range are kept, and they make the output malformed.

For `q = 0` the only well-formed input has `C = []`, and the added empty set is a packing of one
set. For `q > 0` and a well-formed input, at least `q` distinct, pairwise disjoint triples cover
each of the `3q` elements exactly once. Conversely, the distinct values among the triples of an
exact cover are `q` pairwise disjoint triples.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SetPackingSetSizeAtMostThree

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open ExactCoverBy3Sets (ExactCoverBy3SetsInstance ExactCoverBy3SetsFeasible exactCoverBy3SetsDec)
open SetPacking (SetPackingInstance SetPackingFeasible)

/-- For distinct, pairwise disjoint lists, each of three distinct numbers below `3 * q`, there are
at least `q` lists exactly when every number below `3 * q` occurs in one of them. -/
private theorem packing_count {q : ℕ} {sub : List (List ℕ)}
    (hw : ExactCoverBy3Sets.WellFormed (q, sub)) (hnd : sub.Nodup)
    (hdis : ∀ s ∈ sub, ∀ t ∈ sub, s ≠ t → ∀ x, x ∈ s → x ∉ t) :
    q ≤ sub.length ↔ ∀ x < 3 * q, ∃ s ∈ sub, x ∈ s := by
  have hflat : sub.flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨fun s hs => (hw s hs).2.1, hnd.imp_of_mem fun hs ht hne => ?_⟩
    exact List.disjoint_left.2 fun x hx => hdis _ hs _ ht hne x hx
  have hlen : sub.flatten.length = 3 * sub.length := by
    rw [List.length_flatten, List.sum_eq_length_nsmul _ 3 (by
      intro n hn
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hn
      exact (hw s hs).1), List.length_map, smul_eq_mul, mul_comm]
  have hsub : sub.flatten.toFinset ⊆ Finset.range (3 * q) := fun x hx => by
    obtain ⟨s, hs, hxs⟩ := List.mem_flatten.1 (List.mem_toFinset.1 hx)
    exact Finset.mem_range.2 ((hw s hs).2.2 x hxs)
  have hcard : sub.flatten.toFinset.card = 3 * sub.length := by
    rw [List.toFinset_card_of_nodup hflat, hlen]
  constructor
  · intro h x hx
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range]; omega)
    exact List.mem_flatten.1 (List.mem_toFinset.1 (heq ▸ Finset.mem_range.2 hx))
  · intro h
    have hle : Finset.range (3 * q) ⊆ sub.flatten.toFinset := fun x hx =>
      List.mem_toFinset.2 (List.mem_flatten.2 (h x (Finset.mem_range.1 hx)))
    have := Finset.card_le_card hle
    rw [hcard, Finset.card_range] at this
    omega

/-- The map on instances. -/
private def toPacking (i : ExactCoverBy3SetsInstance) : SetPackingInstance :=
  if i.2.all (fun s => decide (s.length = 3)) then
    if decide (i.1 = 0) then (0, [] :: i.2, 1) else (3 * i.1, i.2, i.1)
  else (0, [], 0)

private theorem toPacking_correct (i : ExactCoverBy3SetsInstance) :
    ExactCoverBy3Sets.WellFormed i ∧ ExactCoverBy3SetsFeasible i ↔
      WellFormed (toPacking i) ∧ SetPackingFeasible (toPacking i) := by
  obtain ⟨q, sets⟩ := i
  simp only [toPacking, List.all_eq_true, decide_eq_true_eq]
  split
  · rename_i hlen
    have hsize : ∀ s ∈ sets, s.length ≤ 3 := fun s hs => (hlen s hs).le
    split
    · subst q
      constructor
      · rintro ⟨hw, _⟩
        refine ⟨⟨?_, ?_, by simp, by simp⟩, [[]], by simp, by simp, by simp, by simp⟩
        · simpa [SetPacking.WellFormed] using fun s hs => (hw s hs).2
        · simpa using hsize
      · rintro ⟨hw, _⟩
        refine ⟨fun s hs => ⟨hlen s hs, ?_⟩, [], List.nil_sublist _, by simp⟩
        simpa using hw.1 s (List.mem_cons_of_mem _ hs)
    · rename_i hq
      constructor
      · rintro ⟨hw, sub, hsub, hex⟩
        have hd := (List.dedup_sublist sub).trans hsub
        have hw' : ExactCoverBy3Sets.WellFormed (q, sub.dedup) := fun s hs => hw s (hd.subset hs)
        have hdis : ∀ s ∈ sub.dedup, ∀ t ∈ sub.dedup, s ≠ t → ∀ x, x ∈ s → x ∉ t :=
          fun s hs t ht hne x hxs hxt => hne ((hex x ((hw' s hs).2.2 x hxs)).unique
            ⟨List.mem_dedup.1 hs, hxs⟩ ⟨List.mem_dedup.1 ht, hxt⟩)
        have hle := (packing_count hw' (List.nodup_dedup _) hdis).2 fun x hx => by
          obtain ⟨s, hs, hxs⟩ := (hex x hx).exists
          exact ⟨s, List.mem_dedup.2 hs, hxs⟩
        exact ⟨⟨fun s hs => (hw s hs).2, hsize, Nat.pos_of_ne_zero hq, hle.trans hd.length_le⟩,
          sub.dedup, hd, List.nodup_dedup _, hle, hdis⟩
      · rintro ⟨hw, sub, hsub, hnd, hle, hdis⟩
        have valid : ExactCoverBy3Sets.WellFormed (q, sets) := fun s hs => ⟨hlen s hs, hw.1 s hs⟩
        refine ⟨valid, sub, hsub, fun x hx => ?_⟩
        obtain ⟨s, hs, hxs⟩ := (packing_count (q := q) (sub := sub)
          (fun s hs => valid s (hsub.subset hs)) hnd hdis).1 hle x hx
        exact ⟨s, ⟨hs, hxs⟩, fun t ht => by_contra fun hne => hdis t ht.1 s hs hne x ht.2 hxs⟩
  · rename_i hlen
    have bad : ¬ ExactCoverBy3Sets.WellFormed (q, sets) := fun hw => hlen fun s hs => (hw s hs).1
    simp [bad, WellFormed]

private theorem polyToPacking : PolyRaw toPacking := by
  have q : PolyRaw (fun i : ExactCoverBy3SetsInstance => i.1) := PolyRaw.fst
  have sets : PolyRaw (fun i : ExactCoverBy3SetsInstance => i.2) := PolyRaw.snd
  have guard : PolyRaw (fun i : ExactCoverBy3SetsInstance =>
      i.2.all fun s => decide (s.length = 3)) := by
    have len : PolyRaw (fun p : ExactCoverBy3SetsInstance × List ℕ => p.2.length) :=
      PolyRaw.snd.comp PolyRaw.length
    have marks := sets.listFlatMap (f := fun _ s => if decide (s.length = 3) then [] else [false])
      (((len.pair (PolyRaw.const 3)).comp PolyRaw.natEq).ite PolyRaw.nil (PolyRaw.const [false]))
    refine (((marks.comp PolyRaw.length).pair (PolyRaw.const 0)).comp PolyRaw.natEq).congr
      fun i => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
    simp
  have size : PolyRaw (fun i : ExactCoverBy3SetsInstance => 3 * i.1) :=
    ((PolyRaw.const 3).pair q).comp BinaryNatArith.natMul_raw
  exact guard.ite (((q.pair (PolyRaw.const 0)).comp PolyRaw.natEq).ite
    ((PolyRaw.const 0).pair (((PolyRaw.const []).cons sets).pair (PolyRaw.const 1)))
    (size.pair (sets.pair q))) (PolyRaw.const (0, [], 0))

/-- **SAT reduces to SET PACKING for sets of size at most 3.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SP3]; Karp (1972). -/
public theorem satDec_polyManyOneRed_setPackingSetSizeAtMostThree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec setPackingSetSizeAtMostThreeDec := by
  apply ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets.trans
  have hc := polyCanonical_prod polyCanonical_nat (polyCanonical_list
    (polyCanonical_list polyCanonical_nat))
  have hd := polyDecodable_prod polyDecodable_nat (polyDecodable_list
    (polyDecodable_list polyDecodable_nat))
  have h := PolyRaw.decodeElim hc hd polyToPacking (0, [], 0)
  refine ⟨_, h.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [Bool.eq_iff_iff, Function.comp_apply]
  unfold exactCoverBy3SetsDec setPackingSetSizeAtMostThreeDec
  rw [bitDecode_bitEncode]
  cases bitDecode (α := ExactCoverBy3SetsInstance) x with
  | none => simp [WellFormed]
  | some i =>
    classical
    rw [Option.elim_some, decide_eq_true_eq, decide_eq_true_eq]
    exact toPacking_correct i

end MetaMathlibExt.Complexity.NPComplete.SetPackingSetSizeAtMostThree
