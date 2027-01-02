/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumCoverSetSizeAtMostThreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MINIMUM COVER with sets of size at most 3 belongs to NP

A certificate is a list `D` of sets. The check `check i D` asks that the instance `i = (n, C, K)`
is well formed, that every set of `D` belongs to `C`, that `D` has at most `K` sets, and that the
sets of `D` have exactly `n` distinct elements in total. The elements of the sets of a well-formed
instance are below `n`, so `n` distinct ones are all the numbers below `n` (`card_union_iff`), and
the check never lists the universe `{0, ..., n - 1}`.

* `check_sound`: a passing certificate gives a well-formed instance with a cover, the sets of `C`
  that are in `D`, each listed once.
* `check_complete`: a well-formed instance passes the certificate `D` for every cover `D`, a
  sublist of `C` with at most `K` sets. As a sublist of `C`, this certificate is encoded with at
  most as many bits as the instance.
* `minimumCoverSetSizeAtMostThree_mem_NP`: MINIMUM COVER with sets of size at most 3 belongs to
  NP, by `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCoverSetSizeAtMostThree

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolyTimeKit
open SetCover (SetCoverInstance SetCoverFeasible)

/-- The check of a certificate `D`, a list of sets, against a decoded instance `(n, C, K)`: the
instance is well formed, every set of `D` is in `C`, `D` has at most `K` sets, and the sets of `D`
have exactly `n` distinct elements in total. -/
private def check (i : SetCoverInstance) (D : List (List ℕ)) : Bool :=
  letI : Decidable (WellFormed i) := by
    unfold WellFormed SetCover.WellFormed
    infer_instance
  decide (WellFormed i ∧ (∀ s ∈ D, s ∈ i.2.1) ∧ D.length ≤ i.2.2 ∧ D.flatten.dedup.length = i.1)

/-- If all elements of the lists in `D` are below `n`, then these lists have exactly `n` distinct
elements in total if and only if every number below `n` belongs to one of them. -/
private theorem card_union_iff {D : List (List ℕ)} {n : ℕ} (h : ∀ s ∈ D, ∀ x ∈ s, x < n) :
    D.flatten.dedup.length = n ↔ ∀ x < n, ∃ s ∈ D, x ∈ s := by
  have hsub : D.flatten.toFinset ⊆ Finset.range n := by
    simpa [Finset.subset_iff] using fun x s hs hx => h s hs x hx
  have hcov : (∀ x < n, ∃ s ∈ D, x ∈ s) ↔ Finset.range n ⊆ D.flatten.toFinset := by
    simp [Finset.subset_iff]
  rw [hcov, ← List.card_toFinset]
  constructor
  · intro hn
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hn, Finset.card_range])).ge
  · intro hc
    rw [hsub.antisymm hc, Finset.card_range]

/-- **Soundness.** A passing certificate gives a well-formed instance with a cover. -/
private theorem check_sound {i : SetCoverInstance} {D : List (List ℕ)} (h : check i D = true) :
    WellFormed i ∧ SetCoverFeasible i := by
  simp only [check, decide_eq_true_eq] at h
  obtain ⟨hw, hD, hK, hn⟩ := h
  have hcov := (card_union_iff fun s hs => (hw.1 s (hD s hs)).2).1 hn
  refine ⟨hw, i.2.1.dedup.filter fun s => decide (s ∈ D),
    List.filter_sublist.trans (List.dedup_sublist _), ?_, fun x hx => ?_⟩
  · exact (List.subperm_of_subset ((List.nodup_dedup _).filter _) fun s hs =>
      of_decide_eq_true (List.mem_filter.1 hs).2).length_le.trans hK
  · obtain ⟨s, hs, hxs⟩ := hcov x hx
    exact ⟨s, List.mem_filter.2 ⟨List.mem_dedup.2 (hD s hs), decide_eq_true hs⟩, hxs⟩

/-- **Completeness.** A well-formed instance passes the certificate `D` for every cover `D`: a
sublist of its sets, with at most as many sets as its bound, whose sets contain every element of
the universe. -/
private theorem check_complete {i : SetCoverInstance} (hw : WellFormed i) {D : List (List ℕ)}
    (hD : D.Sublist i.2.1) (hK : D.length ≤ i.2.2) (hcov : ∀ x < i.1, ∃ s ∈ D, x ∈ s) :
    check i D = true := by
  simp only [check, decide_eq_true_eq]
  exact ⟨hw, fun _ hs => hD.subset hs, hK,
    (card_union_iff fun s hs => (hw.1 s (hD.subset hs)).2).2 hcov⟩

/-- **MINIMUM COVER belongs to NP for sets of size at most 3.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem minimumCoverSetSizeAtMostThree_mem_NP :
    minimumCoverSetSizeAtMostThreeDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ SetCoverFeasible i)
    (V := fun z => check z.1 z.2)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd polyDecodable_nat)) hc hd
    ?_ ?_ (fun _ _ => check_sound) Polynomial.X ?_
  · intro x
    cases hx : bitDecode (α := SetCoverInstance) x <;>
      simp [minimumCoverSetSizeAtMostThreeDec, hx]
  · simp only [check, WellFormed, SetCover.WellFormed, ← List.dedup_eq_self, ← not_lt,
      List.decide_forall_mem, Bool.decide_and, decide_not]
    fun_prop
  · rintro i ⟨hw, D, hD, hK, hcov⟩
    refine ⟨D, check_complete hw hD hK hcov, (length_bitEncode_sublist hD).trans ?_⟩
    rw [Polynomial.eval_X, length_bitEncode_prod, length_bitEncode_prod]
    omega

end MetaMathlibExt.Complexity.NPComplete.MinimumCoverSetSizeAtMostThree
