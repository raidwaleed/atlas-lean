/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MAXIMUM INDUCED MATCHING belongs to NP

Source:
L. J. Stockmeyer and V. V. Vazirani, "NP-completeness of some generalizations of the maximum
matching problem", Information Processing Letters 15 (1982), 14-19; K. Cameron, "Induced
matchings", Discrete Applied Mathematics 24 (1989), 97-102 (NP-completeness for bipartite
graphs, polynomial for chordal graphs).
-/
module

public import CSLibExt.Complexity.NPComplete.MaximumInducedMatchingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# MAXIMUM INDUCED MATCHING belongs to NP

A certificate is a list `M` of edges, the matching. The check `check i M` asks that the instance
`(n, E, K)` is well formed, that `M` has no repeated entries and lists only edges of `E`, that
`K ≤ |M|`, and that no edge of `E` joins an endpoint of one edge of `M` to an endpoint of a
different edge of `M`. Applied to an edge of `M` itself, the last condition also says that two
different edges of `M` share no endpoint, so the check does not test that separately.

* `check_sound`: if the check passes, the instance is well formed and the edges of `E` listed
  in `M`, taken in the order of `E`, form an induced matching of at least `K` edges.
* `check_complete`: for a well-formed instance, a sublist `M` of `E` of length at least `K`
  passes the check if no edge of `E` joins endpoints of two distinct edges of `M`.
  The canonical encoding of this witness is no longer than that of `E`, hence no longer than
  that of the instance.
* `checkPoly` proves that the check on decoded values runs in polynomial time.
  `maximumInducedMatching_mem_NP` then applies `mem_NP_of_polyRaw`.

The certificate type follows `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatching

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

/-! ### The check on decoded instances -/

/-- The certificate: the edges of an induced matching. -/
private abbrev Certificate := List (ℕ × ℕ)

-- The edge `e` joins an endpoint of `e₁` to an endpoint of `e₂`.
private def joins (e e₁ e₂ : ℕ × ℕ) : Bool :=
  (decide (e.1 = e₁.1) || decide (e.1 = e₁.2)) && (decide (e.2 = e₂.1) || decide (e.2 = e₂.2)) ||
    (decide (e.2 = e₁.1) || decide (e.2 = e₁.2)) && (decide (e.1 = e₂.1) || decide (e.1 = e₂.2))

/-- The check of a certificate against a decoded instance `(n, E, K)`: every edge of `E` has
endpoints below `n` that differ and does not occur reversed in `E`, neither `E` nor `M` has
repeated entries, every edge of `M` is an edge of `E`, `K ≤ |M|`, and no edge of `E` joins an
endpoint of one edge of `M` to an endpoint of a different edge of `M`. -/
private def check (i : MaximumInducedMatchingInstance) (M : Certificate) : Bool :=
  (i.2.1.all fun e => decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ i.2.1)) &&
    decide i.2.1.Nodup && decide M.Nodup && (M.all fun e => decide (e ∈ i.2.1)) &&
    decide (i.2.2 ≤ M.length) &&
    i.2.1.all fun e => M.all fun e₁ => M.all fun e₂ => decide (e₁ = e₂) || !joins e e₁ e₂

private theorem joins_iff {e e₁ e₂ : ℕ × ℕ} : joins e e₁ e₂ = true ↔
    ((e.1 = e₁.1 ∨ e.1 = e₁.2) ∧ (e.2 = e₂.1 ∨ e.2 = e₂.2) ∨
      (e.2 = e₁.1 ∨ e.2 = e₁.2) ∧ (e.1 = e₂.1 ∨ e.1 = e₂.2)) := by
  simp [joins]

/-- **Soundness.** A passing certificate gives a well-formed instance with an induced matching of
at least `K` edges: the edges of `E` that `M` lists, in the order of `E`. -/
private theorem check_sound {i : MaximumInducedMatchingInstance} {M : Certificate}
    (h : check i M = true) : WellFormed i ∧ MaximumInducedMatchingFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨hedge, hE⟩, hM⟩, hsub⟩, hK⟩, hind⟩ := h
  refine ⟨⟨hE, fun e he => ?_⟩, E.filter (fun f => decide (f ∈ M)), List.filter_sublist, ?_, ?_,
    ?_⟩
  · obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hedge e he
    exact ⟨h₁, h₂, h₃, h₄⟩
  · -- the filtered list has the elements of `M`, without repetitions, so its length is `|M|`
    have hperm : (E.filter fun f => decide (f ∈ M)).Perm M := by
      refine (List.perm_ext_iff_of_nodup (hE.sublist List.filter_sublist) hM).mpr fun a => ?_
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hsub a h, h⟩⟩
    rw [hperm.length_eq]
    exact hK
  · -- the induced condition at the edge `e₁` itself: `e₁` meets `e₂` in no endpoint
    intro e₁ he₁ e₂ he₂ hne
    simp only [List.mem_filter, decide_eq_true_eq] at he₁ he₂
    rcases hind e₁ he₁.1 e₁ he₁.2 e₂ he₂.2 with h | h
    · exact absurd h hne
    · have hj : ¬ ((e₁.1 = e₁.1 ∨ e₁.1 = e₁.2) ∧ (e₁.2 = e₂.1 ∨ e₁.2 = e₂.2) ∨
          (e₁.2 = e₁.1 ∨ e₁.2 = e₁.2) ∧ (e₁.1 = e₂.1 ∨ e₁.1 = e₂.2)) := fun hj =>
        absurd (joins_iff.mpr hj) (by simp [h])
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> exact hj (by tauto)
  · intro e he e₁ he₁ e₂ he₂ hne
    simp only [List.mem_filter, decide_eq_true_eq] at he₁ he₂
    rcases hind e he e₁ he₁.2 e₂ he₂.2 with h | h
    · exact absurd h hne
    · exact fun hj => absurd (joins_iff.mpr hj) (by simp [h])

/-- **Completeness.** A well-formed instance with an induced matching of at least `K` edges passes
the certificate of the matching. -/
private theorem check_complete {i : MaximumInducedMatchingInstance} (hw : WellFormed i)
    {M : List (ℕ × ℕ)} (hsub : M.Sublist i.2.1) (hK : i.2.2 ≤ M.length)
    (hind : ∀ e ∈ i.2.1, ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
      ¬ ((e.1 = e₁.1 ∨ e.1 = e₁.2) ∧ (e.2 = e₂.1 ∨ e.2 = e₂.2) ∨
        (e.2 = e₁.1 ∨ e.2 = e₁.2) ∧ (e.1 = e₂.1 ∨ e.1 = e₂.2))) :
    check i M = true := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hE, hedge⟩ := hw
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨fun e he => ?_, hE⟩, hE.sublist hsub⟩, fun e he => hsub.subset he⟩, hK⟩,
    fun e he e₁ he₁ e₂ he₂ => ?_⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hedge e he
    exact ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  · by_cases hne : e₁ = e₂
    · exact Or.inl hne
    · right
      cases hj : joins e e₁ e₂
      · rfl
      · exact absurd (joins_iff.mp hj) (hind e he e₁ he₁ e₂ he₂ hne)

/-! ### Polynomial time and membership in NP -/

attribute [local fun_prop] PolyRaw.le

private theorem checkPoly :
    PolyRaw (fun z : MaximumInducedMatchingInstance × Certificate => check z.1 z.2) := by
  simp only [check, joins, ← List.dedup_eq_self]
  fun_prop

/-- **MAXIMUM INDUCED MATCHING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem maximumInducedMatching_mem_NP :
    maximumInducedMatchingDec ∈ Cslib.Complexity.NP := by
  classical
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MaximumInducedMatchingFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd polyDecodable_nat))
    hc hd (fun x => ?_) checkPoly (fun _ _ => check_sound) Polynomial.X ?_
  · cases hx : bitDecode (α := MaximumInducedMatchingInstance) x <;>
      simp [maximumInducedMatchingDec, hx]
  · rintro i ⟨hw, M, hsub, hK, -, hind⟩
    refine ⟨M, check_complete hw hsub hK hind, ?_⟩
    rw [Polynomial.eval_X]
    exact (length_bitEncode_sublist hsub).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))

end MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatching

