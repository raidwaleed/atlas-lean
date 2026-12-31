/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SetCoverDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.Perm.Subperm

/-!
# SET COVER belongs to NP

For an instance `(n, C, k)`, the verifier checks that every row in `C` has distinct entries
below `n` and that the proposed cover lists at most `k` rows, all in `C`. It then suffices to
count at least `n` distinct entries across the proposed rows, without enumerating the universe.
Removing repeated rows from an accepted list and putting the remaining rows in input order gives
a covering sublist of `C`. For a well-formed feasible instance, a covering sublist of at most `k`
rows gives an accepted witness whose encoding is no longer than the canonical instance encoding.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SetCover

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private def check (i : SetCoverInstance) (D : List (List ℕ)) : Bool :=
  i.2.1.all (fun s => decide s.Nodup && s.all fun a => decide (a < i.1)) &&
    D.all (fun s => decide (s ∈ i.2.1)) && decide (D.length ≤ i.2.2) &&
    decide (i.1 ≤ D.flatten.dedup.length)

private theorem check_sound {i : SetCoverInstance} {D : List (List ℕ)} (h : check i D = true) :
    WellFormed i ∧ SetCoverFeasible i := by
  obtain ⟨n, C, k⟩ := i
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hw, hd⟩, hk⟩, hn⟩ := h
  have hsub : D.flatten.dedup ⊆ List.range n := by
    intro a ha
    obtain ⟨s, hs, ha⟩ := List.mem_flatten.mp (List.mem_dedup.mp ha)
    exact List.mem_range.mpr ((hw s (hd s hs)).2 a ha)
  have hcov := ((List.nodup_dedup _).subperm hsub).perm_of_length_le (by simpa using hn)
  obtain ⟨E, he, hs⟩ := (List.nodup_dedup D).subperm (l₂ := C) fun s h =>
    hd s (List.mem_dedup.mp h)
  refine ⟨hw, E, hs, he.length_eq.le.trans (D.dedup_sublist.length_le.trans hk), ?_⟩
  intro a ha
  have hm := hcov.mem_iff.mpr (List.mem_range.mpr ha)
  obtain ⟨s, hs, ha⟩ := List.mem_flatten.mp (List.mem_dedup.mp hm)
  exact ⟨s, he.mem_iff.mpr (List.mem_dedup.mpr hs), ha⟩

private theorem check_complete {n k : ℕ} {C D : List (List ℕ)} (hw : WellFormed (n, C, k))
    (hd : D.Sublist C) (hk : D.length ≤ k) (hc : ∀ a < n, ∃ s ∈ D, a ∈ s) :
    check (n, C, k) D = true := by
  have hsub : List.range n ⊆ D.flatten.dedup := fun a ha =>
    List.mem_dedup.mpr (List.mem_flatten.mpr (hc a (List.mem_range.mp ha)))
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨hw, fun _ hs => hd.subset hs⟩, hk⟩, ?_⟩
  simpa using (List.nodup_range.subperm hsub).length_le

/-- **SET COVER belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem setCover_mem_NP :
    setCoverDec ∈ Cslib.Complexity.NP := by
  have hcanon := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have hdec := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ SetCoverFeasible i)
    (V := fun z => check z.1 z.2)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hcanon polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hdec polyDecodable_nat))
    hcanon hdec ?_ ?_ (fun _ _ => check_sound) Polynomial.X ?_
  · intro x
    cases hx : bitDecode (α := SetCoverInstance) x <;> simp [setCoverDec, hx]
  · simp only [check, ← List.dedup_eq_self, ← not_lt, decide_not]
    fun_prop
  · rintro ⟨n, C, k⟩ ⟨hw, D, hd, hk, hc⟩
    refine ⟨D, check_complete hw hd hk hc, (length_bitEncode_sublist hd).trans ?_⟩
    simp only [Polynomial.eval_X, length_bitEncode_prod]
    omega

end MetaMathlibExt.Complexity.NPComplete.SetCover
