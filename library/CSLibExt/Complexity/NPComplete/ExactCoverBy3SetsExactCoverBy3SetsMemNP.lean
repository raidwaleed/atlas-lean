/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsDefs

import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Flatten

/-!
# EXACT COVER BY 3-SETS belongs to NP

This module proves `exactCoverBy3Sets_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolyTimeKit

section Helpers

-- Check every candidate, then check that the selection consists of q candidates
-- with no repeated element across the flattened triples.
private def verify (z : ExactCoverBy3SetsInstance × List (List ℕ)) : Bool :=
  (z.1.2.all fun s => decide (s.length = 3) && decide (s.dedup = s) &&
    s.all fun v => decide (v < 3 * z.1.1)) &&
  (z.2.all fun s => decide (s ∈ z.1.2)) &&
  decide (z.2.length = z.1.1) && decide (z.2.flatten.dedup = z.2.flatten)

private theorem polyVerify : PolyRaw verify := by
  unfold verify
  fun_prop

private theorem verify_iff (i : ExactCoverBy3SetsInstance) (ts : List (List ℕ)) :
    verify (i, ts) = true ↔ WellFormed i ∧ ts ⊆ i.2 ∧ ts.length = i.1 ∧ ts.flatten.Nodup := by
  simp only [verify, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.dedup_eq_self, List.subset_def, and_assoc]

/-- If each list in `ts` has length three, flattening `ts` gives a list of length
`3 * ts.length`. -/
theorem length_flatten_triples {ts : List (List ℕ)} (h : ∀ s ∈ ts, s.length = 3) :
    ts.flatten.length = 3 * ts.length := by
  induction ts with
  | nil => rfl
  | cons s ts ih =>
    rw [List.flatten_cons, List.length_append, h s (by simp),
      ih (fun t ht => h t (by simp [ht])), List.length_cons]
    omega

private theorem completeSelection {q : ℕ} {C : List (List ℕ)}
    (hw : WellFormed (q, C)) (hf : ExactCoverBy3SetsFeasible (q, C)) :
    ∃ ts : List (List ℕ), ts.Sublist C ∧ ts.length = q ∧ ts.flatten.Nodup := by
  obtain ⟨sub, hsub, hcover⟩ := hf
  let ts := sub.dedup
  have ht : ts.Sublist C := (List.dedup_sublist sub).trans hsub
  have hd : ts.Nodup := List.nodup_dedup sub
  have hnd : ts.flatten.Nodup := by
    refine List.nodup_flatten.mpr ⟨fun s hs => (hw s (ht.subset hs)).2.1, hd.imp_of_mem ?_⟩
    intro s t hs ht' hne
    refine List.disjoint_left.mpr ?_
    intro v hv hv'
    obtain ⟨_, _, hu⟩ := hcover v ((hw s (ht.subset hs)).2.2 v hv)
    exact hne ((hu s ⟨List.mem_dedup.mp hs, hv⟩).trans (hu t ⟨List.mem_dedup.mp ht', hv'⟩).symm)
  have hset : ts.flatten.toFinset = Finset.range (3 * q) := by
    ext v
    simp only [List.mem_toFinset, List.mem_flatten, Finset.mem_range]
    constructor
    · rintro ⟨s, hs, hv⟩
      exact (hw s (ht.subset hs)).2.2 v hv
    · intro hv
      obtain ⟨s, hs, _⟩ := hcover v hv
      exact ⟨s, List.mem_dedup.mpr hs.1, hs.2⟩
  have hl := length_flatten_triples (fun s hs => (hw s (ht.subset hs)).1)
  rw [← List.toFinset_card_of_nodup hnd, hset, Finset.card_range] at hl
  exact ⟨ts, ht, by omega, hnd⟩

private theorem soundSelection {q : ℕ} {C ts : List (List ℕ)}
    (hw : WellFormed (q, C)) (hsub : ts ⊆ C) (hlen : ts.length = q)
    (hnd : ts.flatten.Nodup) :
    ExactCoverBy3SetsFeasible (q, C) := by
  have hr : ts.flatten.toFinset ⊆ Finset.range (3 * q) := by
    intro v hv
    obtain ⟨s, hs, hvs⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hv)
    exact Finset.mem_range.mpr ((hw s (hsub hs)).2.2 v hvs)
  have he : ts.flatten.toFinset = Finset.range (3 * q) := by
    apply Finset.eq_of_subset_of_card_le hr
    rw [List.toFinset_card_of_nodup hnd, Finset.card_range,
      length_flatten_triples (fun s hs => (hw s (hsub hs)).1), hlen]
  let sub := C.filter fun s => decide (s ∈ ts)
  have hmem (s : List ℕ) : s ∈ sub ↔ s ∈ ts := by
    simp only [sub, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hs => ⟨hsub hs, hs⟩⟩
  refine ⟨sub, List.filter_sublist, fun v hv => ?_⟩
  have hv' : v ∈ ts.flatten.toFinset := he ▸ Finset.mem_range.mpr hv
  obtain ⟨s, hs, hvs⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hv')
  refine ⟨s, ⟨(hmem s).mpr hs, hvs⟩, fun t ht => ?_⟩
  have hp := (List.nodup_flatten.mp hnd).2
  by_contra hne
  exact List.disjoint_left.mp (hp.forall ((hmem t).mp ht.1) hs hne) ht.2 hvs

end Helpers

/-- **EXACT COVER BY 3-SETS belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem exactCoverBy3Sets_mem_NP :
    exactCoverBy3SetsDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_polyRaw (polyCanonical_prod polyCanonical_nat hc)
    (polyDecodable_prod polyDecodable_nat hd) hc hd
    (P := fun i => WellFormed i ∧ ExactCoverBy3SetsFeasible i) ?_ polyVerify ?_ Polynomial.X ?_
  · intro x
    cases h : bitDecode (α := ExactCoverBy3SetsInstance) x <;> simp [exactCoverBy3SetsDec, h]
  · rintro ⟨q, C⟩ ts h
    obtain ⟨hw, hsub, hlen, hnd⟩ := (verify_iff _ _).mp h
    exact ⟨hw, soundSelection hw hsub hlen hnd⟩
  · rintro ⟨q, C⟩ ⟨hw, hf⟩
    obtain ⟨ts, hsub, hlen, hnd⟩ := completeSelection hw hf
    refine ⟨ts, (verify_iff _ _).mpr ⟨hw, hsub.subset, hlen, hnd⟩, ?_⟩
    rw [Polynomial.eval_X, length_bitEncode_prod]
    exact (length_bitEncode_sublist hsub).trans (Nat.le_add_left _ _)

end MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets
