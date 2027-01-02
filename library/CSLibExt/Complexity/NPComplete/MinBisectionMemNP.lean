/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinBisectionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Finset.Card

/-!
# MINIMUM BISECTION belongs to NP

The vertex count is binary, so listing half the vertices can cost exponentially many bits.
Instead the certificate lists two disjoint partial sides and at most `K` exceptional edges.
Every other edge must have both endpoints on the same listed side. We extend the partial sides
without moving any listed endpoint; only exceptional edges can then cross. Conversely, from a
bisection we list just its incident vertices and crossing edges.

The verifier checks well-formedness and the partial sides on decoded data, without expanding
either the vertex count or the cut bound in unary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinBisection

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Certificate := List ℕ × List ℕ × List (ℕ × ℕ)

private def Valid (i : MinBisectionInstance) (c : Certificate) : Prop :=
  c.1.length ≤ i.1 / 2 ∧ c.2.1.length ≤ i.1 / 2 ∧ c.2.2.length ≤ i.2.2 ∧
  (∀ a ∈ c.1, a ∉ c.2.1) ∧ ∀ e ∈ i.2.1,
    (e.1 ∈ c.1 ∧ e.2 ∈ c.1) ∨ (e.1 ∈ c.2.1 ∧ e.2 ∈ c.2.1) ∨ e ∈ c.2.2

/-! ### Extending and compressing a bisection -/

private theorem extend {n K : ℕ} {E : List (ℕ × ℕ)} {A B : List ℕ} {C : List (ℕ × ℕ)}
    (hw : WellFormed (n, E, K)) (hc : Valid (n, E, K) (A, B, C)) :
    MinBisectionFeasible (n, E, K) := by
  obtain ⟨hA, hB, hC, hd, he⟩ := hc
  obtain ⟨-, hnd, hE⟩ := hw
  dsimp only at hA hB hC hd he hnd hE
  let V := Finset.range n
  have hsub : V ∩ A.toFinset ⊆ V \ B.toFinset := by
    intro v hv
    obtain ⟨hv, ha⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_sdiff.mpr ⟨hv, fun hb => hd v (List.mem_toFinset.mp ha)
      (List.mem_toFinset.mp hb)⟩
  have hmin : (V ∩ A.toFinset).card ≤ n / 2 := (Finset.card_le_card Finset.inter_subset_right).trans
    ((List.toFinset_card_le A).trans hA)
  have hmax : n / 2 ≤ (V \ B.toFinset).card := by
    have := Finset.card_le_card_sdiff_add_card (s := V) (t := B.toFinset)
    have := (List.toFinset_card_le B).trans hB
    have : V.card = n := Finset.card_range n
    omega
  obtain ⟨S, hAS, hSB, hcard⟩ := Finset.exists_subsuperset_card_eq hsub hmin hmax
  have left (v : ℕ) (hv : v < n) (ha : v ∈ A) : v ∈ S :=
    hAS (Finset.mem_inter.mpr ⟨Finset.mem_range.mpr hv, List.mem_toFinset.mpr ha⟩)
  have right (v : ℕ) (hb : v ∈ B) : v ∉ S := fun hs =>
    (Finset.mem_sdiff.mp (hSB hs)).2 (List.mem_toFinset.mpr hb)
  refine ⟨S, fun _ hv => Finset.mem_range.mp (Finset.mem_sdiff.mp (hSB hv)).1, hcard, ?_⟩
  rintro ⟨cut, hcut, hl, crosses⟩
  have hs : cut ⊆ C := by
    intro e hm
    have hm' := hcut.subset hm
    obtain ⟨hu, hv, -⟩ := hE e hm'
    rcases he e hm' with ha | hb | hc
    · exact False.elim ((crosses e hm).elim (fun h => h.2 (left _ hv ha.2))
        (fun h => h.1 (left _ hu ha.1)))
    · exact False.elim ((crosses e hm).elim (fun h => right _ hb.1 h.1)
        (fun h => right _ hb.2 h.2))
    · exact hc
  have := ((hcut.nodup hnd).subperm hs).length_le
  dsimp only at hl
  omega

private theorem compress {n K : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, K))
    (hf : MinBisectionFeasible (n, E, K)) :
    ∃ A B C, Valid (n, E, K) (A, B, C) ∧
      A.length ≤ 2 * E.length ∧ B.length ≤ 2 * E.length ∧
      (∀ v ∈ A, v < n) ∧ (∀ v ∈ B, v < n) ∧ C.Sublist E := by
  obtain ⟨S, hS, hs, hcut⟩ := hf
  obtain ⟨hn, -, he⟩ := hw
  dsimp only at hS hs hcut hn he
  let V := (E.map Prod.fst ++ E.map Prod.snd).toFinset
  let T := Finset.range n \ S
  let A := V ∩ S
  let B := V ∩ T
  let C := E.filter fun e => decide ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S))
  have hC : C.Sublist E := List.filter_sublist
  have hc : C.length ≤ K := by
    by_contra! h
    refine hcut ⟨C.take (K + 1), (List.take_sublist _ _).trans hC, ?_, fun e hm => ?_⟩
    · rw [List.length_take, min_eq_left h]
    · exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hm)).2
  have ht : T.card = n / 2 := by
    have hsub : S ⊆ Finset.range n := fun v hv => Finset.mem_range.mpr (hS v hv)
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_range]
    omega
  have hV : V.card ≤ 2 * E.length := (List.toFinset_card_le _).trans (by simp [two_mul])
  refine ⟨A.toList, B.toList, C, ?_, ?_⟩
  · simp only [Valid, Finset.length_toList, Finset.mem_toList]
    refine ⟨(Finset.card_le_card Finset.inter_subset_right).trans hs.le,
      (Finset.card_le_card Finset.inter_subset_right).trans ht.le, hc, ?_, ?_⟩
    · intro a ha hb
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb).2).2 (Finset.mem_inter.mp ha).2
    · intro e hm
      have hu : e.1 ∈ V := List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map.mpr
        ⟨e, hm, rfl⟩))
      have hv : e.2 ∈ V := List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map.mpr
        ⟨e, hm, rfl⟩))
      obtain ⟨hu', hv', -⟩ := he e hm
      simp only [A, B, T, C, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_range, hu, hv,
        hu', hv', List.mem_filter, hm, decide_eq_true_eq, true_and]
      tauto
  · simp only [Finset.length_toList, Finset.mem_toList]
    exact ⟨(Finset.card_le_card Finset.inter_subset_left).trans hV,
      (Finset.card_le_card Finset.inter_subset_left).trans hV,
      fun v hv => hS v (Finset.mem_inter.mp hv).2,
      fun _ hv => Finset.mem_range.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).1, hC⟩

/-! ### Membership in a list of framed vertices -/

public def listed (L v : List Bool) : Bool :=
  anyF (fun p q => decide (decodeNat p = decodeNat q)) v L

public theorem listed_eq {L : List Bool} {A : List ℕ} (h : bitDecode L = some A)
    (v : List Bool) : listed L v = decide (decodeNat v ∈ A) := by
  unfold listed
  rw [anyF_decode (Q := fun a => decide (decodeNat v = a)) h
    (fun p a hp => by rw [Option.some.inj hp])]
  rw [Bool.eq_iff_iff]
  simp [List.any_eq_true]

public theorem polyListed {L v : List Bool → List Bool} (hL : IsPolyTime L)
    (hv : IsPolyTime v) : IsPolyTime fun s => listed (L s) (v s) :=
  polyAnyF (P := fun p q => decide (decodeNat p = decodeNat q))
    (polyNatEq polyFirstFrame polyAfterFrame) hv hL

/-! ### Polynomial running time and witness size -/

private def check (i : MinBisectionInstance) (c : Certificate) : Bool :=
  @decide (WellFormed i ∧ Valid i c) (by unfold WellFormed Valid; infer_instance)

attribute [local fun_prop] PolyRaw.le BinaryNatGcd.mod2

private theorem polyCheck :
    PolyRaw (fun z : MinBisectionInstance × Certificate => check z.1 z.2) := by
  simp only [check, WellFormed, Valid, ← List.dedup_eq_self, List.decide_forall_mem,
    Bool.decide_and, Bool.decide_or, ne_eq, decide_not]
  fun_prop

private theorem short {n : ℕ} (K : ℕ) {E C : List (ℕ × ℕ)} {A B : List ℕ}
    (ha : A.length ≤ 2 * E.length) (hb : B.length ≤ 2 * E.length)
    (hA : ∀ v ∈ A, v < n) (hB : ∀ v ∈ B, v < n) (hC : C.Sublist E) :
    (bitEncode (A, B, C)).length ≤ 10 * ((bitEncode (n, E, K)).length + 1) ^ 2 := by
  let N := (bitEncode (n, E, K)).length
  have hn : (bitEncode n).length ≤ N := PolyRaw.length_encode_fst_le (n, E, K)
  have he : (bitEncode E).length ≤ N :=
    (PolyRaw.length_encode_fst_le (E, K)).trans (PolyRaw.length_encode_snd_le (n, E, K))
  have hlen : 2 * E.length ≤ N := by
    simp only [N, PolyRaw.length_encode_prod]
    have := PolyRaw.length_le_encode_list E
    omega
  have side (L : List ℕ) (hl : L.length ≤ 2 * E.length) (hv : ∀ v ∈ L, v < n) :
      (bitEncode L).length ≤ N * (2 * N + 1) :=
    (PolyRaw.length_encode_list_le L N fun v hm =>
      (PolyRaw.length_encode_nat_mono (hv v hm).le).trans hn).trans
        (Nat.mul_le_mul_right _ (hl.trans hlen))
  have edges : (bitEncode C).length ≤ N * (2 * N + 1) :=
    (PolyRaw.length_encode_list_le C N fun _ hm =>
      (PolyRaw.length_encode_mem_le (hC.subset hm)).trans he).trans
        (Nat.mul_le_mul_right _ (hC.length_le.trans (by omega)))
  change _ ≤ 10 * (N + 1) ^ 2
  simp only [PolyRaw.length_encode_prod]
  nlinarith only [side A ha hA, side B hb hB, edges]

/-- **MINIMUM BISECTION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem minBisection_mem_NP :
    minBisectionDec ∈ Cslib.Complexity.NP := by
  have cp := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have dp := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have cl := polyCanonical_list polyCanonical_nat
  have dl := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MinBisectionFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod cp polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod dp polyDecodable_nat))
    (polyCanonical_prod cl (polyCanonical_prod cl cp))
    (polyDecodable_prod dl (polyDecodable_prod dl dp)) ?_ polyCheck ?_
    (Polynomial.C 10 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := MinBisectionInstance) x <;> simp [minBisectionDec, hx]
  · simp only [check, decide_eq_true_eq]
    rintro ⟨n, E, K⟩ ⟨A, B, C⟩ ⟨hw, hc⟩
    exact ⟨hw, extend hw hc⟩
  · rintro ⟨n, E, K⟩ ⟨hw, hf⟩
    obtain ⟨A, B, C, hc, ha, hb, hA, hB, hC⟩ := compress hw hf
    simp only [check, decide_eq_true_eq]
    exact ⟨(A, B, C), ⟨hw, hc⟩, by simpa using short K ha hb hA hB hC⟩

end MetaMathlibExt.Complexity.NPComplete.MinBisection
