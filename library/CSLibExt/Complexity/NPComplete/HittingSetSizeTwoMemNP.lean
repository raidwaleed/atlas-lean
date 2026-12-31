/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HittingSetSizeTwoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# HITTING SET with subsets of size at most 2 belongs to NP

A certificate is a list `L` of natural numbers. The check `check i L` asks that the instance
`(n, C, K)` is well formed (`0 < K ≤ n`, and each subset in `C` has at most two entries, each
below `n`, and two different entries when it has two), that `L` has at most `K` entries, and that
each subset in `C` has an entry that `L` lists.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  hitting set of at most `K` elements, the elements of `{0, …, n - 1}` that `L` lists. Conversely,
  for a well-formed instance with a hitting set `S'` of at most `K` elements, `check_complete`
  lists the elements of `S'` that occur in a subset in `C`, without repetition. This witness is a
  sublist of `C.flatten`, so its encoding is no longer than the canonical encoding of the instance.
* `checkPoly`: bounded quantifiers test the subsets and their intersections with `L`. Two
  indexed lookups check that the entries of a two-element list differ.
* `hittingSetSizeTwo_mem_NP`: HITTING SET with subsets of size at most 2 belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HittingSetSizeTwo

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open HittingSet (HittingSetInstance HittingSetFeasible)

/-! ### The check on decoded instances -/

/-- A subset `c` with at most two entries, each below `n`, and two different entries when it has
two. -/
private def subsetOk (n : ℕ) (c : List ℕ) : Bool :=
  !decide (2 < c.length) && c.all (fun e => decide (e < n)) &&
    (!decide (1 < c.length) || !decide (c.getD 0 0 = c.getD 1 0))

/-- The check of a certificate `L` against a decoded instance `(n, C, K)`. -/
private def check (i : HittingSetInstance) (L : List ℕ) : Bool :=
  decide (0 < i.2.2) && !decide (i.1 < i.2.2) && i.2.1.all (subsetOk i.1) &&
    !decide (i.2.2 < L.length) && i.2.1.all fun c => c.any fun e => L.any fun y => decide (y = e)

private theorem subsetOk_iff (n : ℕ) (c : List ℕ) :
    subsetOk n c = true ↔ c.length ≤ 2 ∧ (∀ e ∈ c, e < n) ∧ c.Nodup := by
  match c with
  | [] => simp [subsetOk]
  | [a] => simp [subsetOk]
  | [a, b] => simp [subsetOk, and_assoc]
  | a :: b :: d :: l => simp [subsetOk]

/-- **Soundness.** A passing certificate gives a well-formed instance with a hitting set of at
most `K` elements. -/
private theorem check_sound {i : HittingSetInstance} {L : List ℕ} (h : check i L = true) :
    WellFormed i ∧ HittingSetFeasible i := by
  obtain ⟨n, C, K⟩ := i
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hK, hKn⟩, hC⟩, hL⟩, hhit⟩ := h
  have hsub := fun c hc => (subsetOk_iff n c).mp (hC c hc)
  refine ⟨⟨⟨fun c hc => ⟨(hsub c hc).2.2, (hsub c hc).2.1⟩, hK, by dsimp only; omega⟩,
    fun c hc => (hsub c hc).1⟩, Finset.univ.filter fun x : Fin n => (x : ℕ) ∈ L, ?_, ?_⟩
  · calc (Finset.univ.filter fun x : Fin n => (x : ℕ) ∈ L).card ≤ L.toFinset.card :=
          Finset.card_le_card_of_injOn Fin.val (fun x hx => by simpa using hx)
            Fin.val_injective.injOn
      _ ≤ L.length := List.toFinset_card_le L
      _ ≤ K := by omega
  · intro c hc
    obtain ⟨e, he, y, hy, rfl⟩ := hhit c hc
    exact ⟨⟨y, (hsub c hc).2.1 y he⟩, by simpa using hy, he⟩

/-- The certificate of a hitting set `T`: the entries of the subsets in `C` that lie in `T`,
without repetition. -/
private def certificateOf (C : List (List ℕ)) (T : Finset ℕ) : List ℕ :=
  (C.flatten.filter (· ∈ T)).dedup

private theorem mem_certificateOf {C : List (List ℕ)} {T : Finset ℕ} {y : ℕ} :
    y ∈ certificateOf C T ↔ y ∈ C.flatten ∧ y ∈ T := by
  simp only [certificateOf, List.mem_dedup, List.mem_filter, decide_eq_true_eq]

/-- **Completeness.** A well-formed instance with a hitting set of at most `K` elements passes the
certificate of that hitting set. -/
private theorem check_complete {i : HittingSetInstance} (hw : WellFormed i)
    {S : Finset (Fin i.1)} (hS : S.card ≤ i.2.2) (hhit : ∀ c ∈ i.2.1, ∃ x ∈ S, (x : ℕ) ∈ c) :
    check i (certificateOf i.2.1 (S.map Fin.valEmbedding)) = true := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨⟨hC, hK, hKn⟩, h2⟩ := hw
  dsimp only at S hS hhit hC hK hKn h2 ⊢
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true, not_lt]
  refine ⟨⟨⟨⟨hK, hKn⟩, fun c hc => (subsetOk_iff n c).mpr ⟨h2 c hc, (hC c hc).2, (hC c hc).1⟩⟩,
    ?_⟩, ?_⟩
  · calc (certificateOf C (S.map Fin.valEmbedding)).length
        = (certificateOf C (S.map Fin.valEmbedding)).toFinset.card :=
          (List.toFinset_card_of_nodup (List.nodup_dedup _)).symm
      _ ≤ (S.map Fin.valEmbedding).card :=
          Finset.card_le_card fun y hy => (mem_certificateOf.mp (List.mem_toFinset.mp hy)).2
      _ = S.card := Finset.card_map _
      _ ≤ K := hS
  · intro c hc
    obtain ⟨x, hx, hxc⟩ := hhit c hc
    exact ⟨x, hxc, x, mem_certificateOf.mpr ⟨List.mem_flatten.mpr ⟨c, hc, hxc⟩,
      Finset.mem_map_of_mem _ hx⟩, rfl⟩

/-! ### Polynomial-time check -/

private theorem checkPoly :
    PolyRaw (fun z : HittingSetInstance × List ℕ => check z.1 z.2) := by
  unfold check subsetOk
  fun_prop

private theorem length_certificateOf_le (i : HittingSetInstance) (T : Finset ℕ) :
    (bitEncode (certificateOf i.2.1 T)).length ≤ (bitEncode i).length := by
  have hsub : (certificateOf i.2.1 T).Sublist i.2.1.flatten :=
    (List.dedup_sublist _).trans List.filter_sublist
  have hflat (C : List (List ℕ)) : (bitEncode C.flatten).length ≤ (bitEncode C).length := by
    induction C with
    | nil => exact le_rfl
    | cons c C ih =>
      rw [List.flatten_cons, PolyRaw.encode_append, List.length_append, length_bitEncode_cons]
      omega
  refine (length_bitEncode_sublist hsub).trans ((hflat i.2.1).trans ?_)
  rw [length_bitEncode_prod i, length_bitEncode_prod i.2]
  omega

/-- **HITTING SET with subsets of size at most 2 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem hittingSetSizeTwo_mem_NP :
    hittingSetSizeTwoDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have hc := polyCanonical_list hn
  have hi : PolyCanonical HittingSetInstance :=
    polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list hc) hn)
  have hn' := polyDecodable_nat
  have hc' := polyDecodable_list hn'
  have hi' : PolyDecodable HittingSetInstance :=
    polyDecodable_prod hn' (polyDecodable_prod (polyDecodable_list hc') hn')
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ HittingSetFeasible i)
    hi hi' hc hc' (fun x => ?_) checkPoly (fun _ _ h => check_sound h) Polynomial.X ?_
  · cases hx : bitDecode (α := HittingSetInstance) x <;> simp [hittingSetSizeTwoDec, hx]
  · rintro i ⟨hw, S, hS, hhit⟩
    refine ⟨_, check_complete hw hS hhit, ?_⟩
    rw [Polynomial.eval_X]
    exact length_certificateOf_le i (S.map Fin.valEmbedding)

end MetaMathlibExt.Complexity.NPComplete.HittingSetSizeTwo
