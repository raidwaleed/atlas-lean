/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolutionUnitWeightsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MINIMUM WEIGHT AND/OR GRAPH SOLUTION with unit weights belongs to NP

INSTANCE: a directed acyclic graph `G = (V, A)` with a single vertex `s ∈ V` of in-degree `0`,
an assignment `f(v) ∈ {and, or}` for each `v ∈ V` of nonzero out-degree, the weight `w(a) = 1`
for each `a ∈ A`, and a positive integer `K`. QUESTION: is there a subgraph `G' = (V', A')` of
`G` such that `s ∈ V'`, such that if `v ∈ V'` and `f(v) = and` then every arc leaving `v`
belongs to `A'`, such that if `v ∈ V'` and `f(v) = or` then at least one arc leaving `v`
belongs to `A'`, and such that `A'` has at most `K` arcs?

A certificate is a triple `(r, V', A')` of lists of natural numbers. The list `r` numbers the
vertices so that every arc goes from a smaller to a larger number, which witnesses that the
graph is acyclic; `V'` lists the chosen vertices and `A'` the positions of the chosen arcs. The
verifier checks the well-formedness of the instance with the numbering `r`, and the conditions
of a solution with `V'` and `A'`; with unit weights the weight of `A'` is its number of distinct
positions. Every quantifier over vertices ranges over the list of labels, whose length the
verifier checks to be `n`, so even a malformed instance cannot force an exponentially long
loop.

Conversely, a well-formed instance has an acyclicity numbering `h`, which need not be small.
Replacing `h v` by the number of vertices `w < n` with `h w < h v` keeps every arc increasing
and bounds the numbers by `n`, so a solution gives a certificate whose encoding is
polynomially bounded in that of the instance.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [MS16] MINIMUM WEIGHT
AND/OR GRAPH SOLUTION (p. 283), comment "Remains NP-complete even if w(a) = 1 for all a ∈ A"
(credited there to Garey and Johnson, unpublished).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolutionUnitWeights

open MetaMathlibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolution
  (MinimumWeightAndOrGraphSolutionInstance MinimumWeightAndOrGraphSolutionFeasible)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := MinimumWeightAndOrGraphSolutionInstance

private abbrev Cert := List ℕ × List ℕ × List ℕ

/-- The arc at position `k`, or a dummy arc if there is none. -/
private def arcAt (i : Inst) (k : ℕ) : ℕ × ℕ × ℕ := i.2.2.1.getD k (0, 0, 0)

private theorem arcAt_eq {i : Inst} {k : ℕ} (hk : k < i.2.2.1.length) :
    arcAt i k = i.2.2.1[k] :=
  List.getD_eq_getElem _ _ hk

/-- The verifier's test for the instance `i` and the certificate `c = (r, V', A')`. -/
private def Check (i : Inst) (c : Cert) : Prop :=
  i.2.2.2.1.length = i.1 ∧ i.2.1 < i.1 ∧ 0 < i.2.2.2.2 ∧
    (∀ a ∈ i.2.2.1, a.1 < i.1 ∧ a.2.1 < i.1 ∧ a.2.2 = 1 ∧
      c.1.getD a.1 0 < c.1.getD a.2.1 0) ∧
    (i.2.2.1.map fun a => (a.1, a.2.1)).Nodup ∧
    (∀ v ∈ List.range i.2.2.2.1.length, (∀ a ∈ i.2.2.1, a.2.1 ≠ v) ↔ v = i.2.1) ∧
    i.2.1 ∈ c.2.1 ∧ (∀ v ∈ c.2.1, v < i.1) ∧
    (∀ k ∈ c.2.2, k < i.2.2.1.length ∧ (arcAt i k).1 ∈ c.2.1 ∧ (arcAt i k).2.1 ∈ c.2.1) ∧
    (∀ v ∈ c.2.1, i.2.2.2.1.getD v false = false ∨
      ∀ k ∈ List.range i.2.2.1.length, (arcAt i k).1 ≠ v ∨ k ∈ c.2.2) ∧
    (∀ v ∈ c.2.1, i.2.2.2.1.getD v false = true ∨ (∀ a ∈ i.2.2.1, a.1 ≠ v) ∨
      ∃ k ∈ c.2.2, (arcAt i k).1 = v) ∧
    c.2.2.dedup.length ≤ i.2.2.2.2

/-- The same test as a Boolean function. -/
private def check (i : Inst) (c : Cert) : Bool :=
  decide (i.2.2.2.1.length = i.1) && decide (i.2.1 < i.1) && decide (0 < i.2.2.2.2) &&
    i.2.2.1.all (fun a => decide (a.1 < i.1) && decide (a.2.1 < i.1) && decide (a.2.2 = 1) &&
      decide (c.1.getD a.1 0 < c.1.getD a.2.1 0)) &&
    decide ((i.2.2.1.map fun a => (a.1, a.2.1)).dedup = i.2.2.1.map fun a => (a.1, a.2.1)) &&
    (List.range i.2.2.2.1.length).all (fun v =>
      decide (decide (∀ a ∈ i.2.2.1, a.2.1 ≠ v) = decide (v = i.2.1))) &&
    decide (i.2.1 ∈ c.2.1) && c.2.1.all (fun v => decide (v < i.1)) &&
    c.2.2.all (fun k => decide (k < i.2.2.1.length) && decide ((arcAt i k).1 ∈ c.2.1) &&
      decide ((arcAt i k).2.1 ∈ c.2.1)) &&
    c.2.1.all (fun v => !i.2.2.2.1.getD v false || (List.range i.2.2.1.length).all (fun k =>
      !decide ((arcAt i k).1 = v) || decide (k ∈ c.2.2))) &&
    c.2.1.all (fun v => i.2.2.2.1.getD v false || i.2.2.1.all (fun a => !decide (a.1 = v)) ||
      c.2.2.any (fun k => decide ((arcAt i k).1 = v))) &&
    decide (c.2.2.dedup.length ≤ i.2.2.2.2)

private theorem check_iff (i : Inst) (c : Cert) : check i c = true ↔ Check i c := by
  simp [check, Check, List.dedup_eq_self, decide_eq_decide, and_assoc, or_assoc]

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw fun q : Inst × Cert => check q.1 q.2 := by
  unfold check arcAt
  simp only [List.decide_forall_mem, decide_not]
  fun_prop

/-- With unit weights, the weight of a set of valid arc positions is its size. -/
private theorem weight_eq_card {i : Inst} (hu : ∀ a ∈ i.2.2.1, a.2.2 = 1) {A : Finset ℕ}
    (hA : ∀ k ∈ A, k < i.2.2.1.length) :
    ∑ k ∈ A, (i.2.2.1.getD k (0, 0, 0)).2.2 = A.card := by
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [List.getD_eq_getElem _ _ (hA k hk)]
  exact hu _ (List.getElem_mem _)

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem sound {i : Inst} {c : Cert} (h : Check i c) :
    WellFormed i ∧ MinimumWeightAndOrGraphSolutionFeasible i := by
  obtain ⟨hlab, hs, hK, harcs, hnd, hin, hsV, hV, hA, hand, hor, hcard⟩ := h
  refine ⟨⟨⟨hs, fun a ha => ⟨(harcs a ha).1, (harcs a ha).2.1, by
      rw [(harcs a ha).2.2.1]; exact Nat.one_pos⟩, hnd,
      ⟨fun v => c.1.getD v 0, fun a ha => (harcs a ha).2.2.2⟩,
      fun v hv => hin v (List.mem_range.mpr (hlab ▸ hv)), hlab, hK⟩,
    fun a ha => (harcs a ha).2.2.1⟩, ?_⟩
  refine ⟨c.2.1.toFinset, c.2.2.toFinset, List.mem_toFinset.mpr hsV,
    fun v hv => hV v (List.mem_toFinset.mp hv), fun k hk => ?_, fun v hv hl k hk hkv => ?_,
    fun v hv hl hex => ?_, ?_⟩
  · obtain ⟨hk', h1, h2⟩ := hA k (List.mem_toFinset.mp hk)
    rw [arcAt_eq hk'] at h1 h2
    exact ⟨hk', List.mem_toFinset.mpr h1, List.mem_toFinset.mpr h2⟩
  · have h := ((hand v (List.mem_toFinset.mp hv)).resolve_left (by rw [hl]; simp)) k
      (List.mem_range.mpr hk)
    rw [arcAt_eq hk] at h
    exact List.mem_toFinset.mpr (h.resolve_left (not_not.mpr hkv))
  · obtain ⟨a, ha, hav⟩ := hex
    obtain ⟨k, hk, hkv⟩ := ((hor v (List.mem_toFinset.mp hv)).resolve_left
      (by rw [hl]; simp)).resolve_left fun h => h a ha hav
    have hk' := (hA k hk).1
    rw [arcAt_eq hk'] at hkv
    exact ⟨k, List.mem_toFinset.mpr hk, hk', hkv⟩
  · rw [weight_eq_card (fun a ha => (harcs a ha).2.2.1)
      (fun k hk => (hA k (List.mem_toFinset.mp hk)).1), List.card_toFinset]
    exact hcard

/-- The rank of `h v` among the values of `h` below `n`: the number of `w < n` with
`h w < h v`. -/
private def rank (n : ℕ) (h : ℕ → ℕ) (v : ℕ) : ℕ :=
  ((Finset.range n).filter fun w => h w < h v).card

private theorem rank_le (n : ℕ) (h : ℕ → ℕ) (v : ℕ) : rank n h v ≤ n :=
  (Finset.card_filter_le _ _).trans (Finset.card_range n).le

private theorem rank_lt {n : ℕ} {h : ℕ → ℕ} {u v : ℕ} (hu : u < n) (huv : h u < h v) :
    rank n h u < rank n h v := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (fun w hw => ?_) |>.mpr ⟨u, ?_, ?_⟩
  · simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.trans huv⟩
  · simp [Finset.mem_filter, hu, huv]
  · simp [Finset.mem_filter]

/-- The certificate built from a numbering `h` and a solution `(V', A')`. -/
private noncomputable def certOf (n : ℕ) (h : ℕ → ℕ) (V A : Finset ℕ) : Cert :=
  ((List.range n).map (rank n h), V.toList, A.toList)

private theorem getD_certOf {n : ℕ} {h : ℕ → ℕ} {v : ℕ} (hv : v < n) :
    ((List.range n).map (rank n h)).getD v 0 = rank n h v := by
  rw [List.getD_eq_getElem _ _ (by simpa using hv)]
  simp

/-- **Completeness.** A solution of a well-formed instance gives a passing certificate. -/
private theorem complete {i : Inst} (hw : WellFormed i)
    (hf : MinimumWeightAndOrGraphSolutionFeasible i) :
    ∃ h : ℕ → ℕ, ∃ V A : Finset ℕ, Check i (certOf i.1 h V A) ∧ (∀ v ∈ V, v < i.1) ∧
      ∀ k ∈ A, k < i.2.2.1.length := by
  obtain ⟨⟨hs, harcs, hnd, ⟨h, hh⟩, hin, hlab, hK⟩, hu⟩ := hw
  obtain ⟨V, A, hsV, hV, hA, hand, hor, hwt⟩ := hf
  have hA' : ∀ k ∈ A, k < i.2.2.1.length := fun k hk => (hA k hk).1
  refine ⟨h, V, A, ⟨hlab, hs, hK, fun a ha => ?_, hnd, fun v hv => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hV, hA'⟩
  · obtain ⟨h1, h2, -⟩ := harcs a ha
    refine ⟨h1, h2, hu a ha, ?_⟩
    simp only [certOf, getD_certOf h1, getD_certOf h2]
    exact rank_lt h1 (hh a ha)
  · have hv' : v < i.1 := hlab ▸ List.mem_range.mp hv
    exact hin v hv'
  · simpa [certOf] using hsV
  · intro v hv
    exact hV v (by simpa [certOf] using hv)
  · intro k hk
    have hk : k ∈ A := by simpa [certOf] using hk
    obtain ⟨hk', h1, h2⟩ := hA k hk
    rw [arcAt_eq hk']
    exact ⟨hk', by simpa [certOf] using h1, by simpa [certOf] using h2⟩
  · intro v hv
    have hv : v ∈ V := by simpa [certOf] using hv
    cases hl : i.2.2.2.1.getD v false
    · exact .inl rfl
    · refine .inr fun k hk => ?_
      have hk' := List.mem_range.mp hk
      rw [arcAt_eq hk']
      by_cases hkv : i.2.2.1[k].1 = v
      · exact .inr (by simpa [certOf] using hand v hv hl k hk' hkv)
      · exact .inl hkv
  · intro v hv
    have hv : v ∈ V := by simpa [certOf] using hv
    cases hl : i.2.2.2.1.getD v false
    · by_cases hex : ∃ a ∈ i.2.2.1, a.1 = v
      · obtain ⟨k, hk, hk', hkv⟩ := hor v hv hl hex
        exact .inr (.inr ⟨k, by simpa [certOf] using hk, by rw [arcAt_eq hk']; exact hkv⟩)
      · exact .inr (.inl fun a ha hav => hex ⟨a, ha, hav⟩)
    · exact .inl rfl
  · simp only [certOf, List.dedup_eq_self.mpr (Finset.nodup_toList A), Finset.length_toList]
    rwa [weight_eq_card hu hA'] at hwt

/-- **MINIMUM WEIGHT AND/OR GRAPH SOLUTION belongs to NP with unit weights.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumWeightAndOrGraphSolutionUnitWeights_mem_NP :
    minimumWeightAndOrGraphSolutionUnitWeightsDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := Inst) (β := Cert)
    (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn)))
      (polyCanonical_prod (polyCanonical_list polyCanonical_bool) cn))))
    (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn)))
      (polyDecodable_prod (polyDecodable_list polyDecodable_bool) dn))))
    (polyCanonical_prod (polyCanonical_list cn)
      (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list cn)))
    (polyDecodable_prod (polyDecodable_list dn)
      (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list dn)))
    (P := fun i => WellFormed i ∧ MinimumWeightAndOrGraphSolutionFeasible i) (fun x => ?_)
    polyCheck (fun _ _ h => sound ((check_iff _ _).mp h))
    (Polynomial.C 10 * ((Polynomial.X + 1) * (Polynomial.X + 1))) ?_
  · cases h : bitDecode (α := Inst) x <;> simp [minimumWeightAndOrGraphSolutionUnitWeightsDec, h]
  · rintro i ⟨hw, hf⟩
    obtain ⟨h, V, A, hc, hV, hA⟩ := complete hw hf
    refine ⟨certOf i.1 h V A, (check_iff _ _).mpr hc, ?_⟩
    set m := (bitEncode i).length
    have hn : i.1 ≤ m := by
      rw [← hw.1.2.2.2.2.2.1]
      exact (PolyRaw.length_le_encode_list _).trans ((PolyRaw.length_encode_fst_le _).trans
        ((PolyRaw.length_encode_snd_le _).trans ((PolyRaw.length_encode_snd_le _).trans
          (PolyRaw.length_encode_snd_le i))))
    have hl : i.2.2.1.length ≤ m :=
      (PolyRaw.length_le_encode_list _).trans ((PolyRaw.length_encode_fst_le _).trans
        ((PolyRaw.length_encode_snd_le _).trans (PolyRaw.length_encode_snd_le i)))
    have hnat {x : ℕ} (hx : x ≤ m) : (bitEncode x).length ≤ m := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans hx
    have h1 : (bitEncode ((List.range i.1).map (rank i.1 h))).length ≤ m * (2 * m + 1) := by
      refine (PolyRaw.length_encode_list_le _ m fun x hx => ?_).trans ?_
      · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
        exact hnat ((rank_le _ _ _).trans hn)
      · simp only [List.length_map, List.length_range]
        exact Nat.mul_le_mul_right _ hn
    have h2 : (bitEncode V.toList).length ≤ m * (2 * m + 1) := by
      refine (PolyRaw.length_encode_list_le _ m fun x hx => ?_).trans ?_
      · exact hnat ((hV x (Finset.mem_toList.mp hx)).le.trans hn)
      · refine Nat.mul_le_mul_right _ ?_
        rw [Finset.length_toList]
        exact ((Finset.card_le_card fun v hv => Finset.mem_range.mpr (hV v hv)).trans
          (Finset.card_range _).le).trans hn
    have h3 : (bitEncode A.toList).length ≤ m * (2 * m + 1) := by
      refine (PolyRaw.length_encode_list_le _ m fun x hx => ?_).trans ?_
      · exact hnat ((hA x (Finset.mem_toList.mp hx)).le.trans hl)
      · refine Nat.mul_le_mul_right _ ?_
        rw [Finset.length_toList]
        exact ((Finset.card_le_card fun k hk => Finset.mem_range.mpr (hA k hk)).trans
          (Finset.card_range _).le).trans hl
    simp only [certOf, PolyRaw.encode_prod, List.length_append, length_delimit,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_C]
    nlinarith

end MetaMathlibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolutionUnitWeights
