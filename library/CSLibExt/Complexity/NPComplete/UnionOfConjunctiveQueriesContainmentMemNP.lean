/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnionOfConjunctiveQueriesContainmentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# UNION OF CONJUNCTIVE QUERIES CONTAINMENT belongs to NP

A union `U₁` of conjunctive queries is contained in a union `U₂` exactly when every query `Q` of
`U₁` receives a homomorphism from some query `Q'` of `U₂`: a map of variables that sends the head
of `Q'` onto the head of `Q` and every body atom of `Q'` to a body atom of `Q`
(`unionContained_iff_hom`, from `unionContained_iff_uContained`,
`WithConstants.ucontained_iff`, `WithConstants.contained_ofCQ_iff` and `contained_iff_hom`).

The development follows that of `CSLibExt.Complexity.NPComplete.ConjunctiveQueryContainmentMemNP`,
whose certificate is a single list of pairs `(v, w)`. The tests on such a list are those of
`CSLibExt.Complexity.NPComplete.Internal.VariableMapCertificates`.

Here each certificate entry records just a sequence of images. The verifier checks
well-formedness and, for each `Q` of `U₁`, looks for an entry and a query `Q'` of `U₂` that
give a homomorphism from `Q'` to `Q`. It reads each image at the position of the variable's
first occurrence in `Q'`, defaulting to zero if the entry is too short. Repeated occurrences
therefore always have the same image.

For a well-formed instance with `U₁` contained in `U₂`, `check_complete` constructs an accepted
certificate of encoded length at most `n (2 n (2 n + 1) + 1)` for canonical instance length `n`.
`mem_NP_of_polyRaw` combines this bound with `check_sound` and `checkPoly` to give NP membership.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnionOfConjunctiveQueriesContainment

open MetaMathlibExt BitstringEncoding
open Cslib.Databases.ConjunctiveQueries
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

/-! ### Containment by homomorphisms -/

/-- A union `U₁` is contained in a union `U₂` exactly when every query of `U₁` receives a
homomorphism from some query of `U₂`. -/
private theorem unionContained_iff_hom (U₁ U₂ : List CQ) :
    UnionContained U₁ U₂ ↔ ∀ Q ∈ U₁, ∃ Q' ∈ U₂, ∃ h, Hom Q' Q h := by
  rw [unionContained_iff_uContained, WithConstants.ucontained_iff, List.forall_mem_map]
  refine forall₂_congr fun Q _ => ⟨?_, ?_⟩
  · rintro ⟨_, hq', hc⟩
    obtain ⟨Q', hQ', rfl⟩ := List.mem_map.1 hq'
    exact ⟨Q', hQ', (contained_iff_hom Q Q').1 ((WithConstants.contained_ofCQ_iff Q Q').1 hc)⟩
  · rintro ⟨Q', hQ', hh⟩
    exact ⟨_, List.mem_map_of_mem hQ',
      (WithConstants.contained_ofCQ_iff Q Q').2 ((contained_iff_hom Q Q').2 hh)⟩

/-! ### The check on decoded instances -/

/-- A query of an instance: its head tuple and its body atoms `(relation, argument tuple)`. -/
private abbrev Disjunct := List ℕ × List (ℕ × List ℕ)

/-- A list of candidate lists of variable images. -/
private abbrev Certificate := List (List ℕ)

/-- The variable occurrences of a query: its head, then the arguments of its atoms. -/
private def occ (q : Disjunct) : List ℕ := q.1 ++ q.2.flatMap Prod.snd

/-- Read `t` at the first occurrence of `v` in `q'` (at the occurrence count if absent),
using zero when the index is out of range. -/
private def valueOf (q' : Disjunct) (t : List ℕ) (v : ℕ) : ℕ :=
  t.getD ((occ q').idxOf v) 0

/-- Test whether the images read from `t` send the head of `q'` to the head of `q` and
send each body atom of `q'` to a body atom of `q`. -/
private def itemOk (q q' : Disjunct) (t : List ℕ) : Bool :=
  decide (q'.1.map (valueOf q' t) = q.1) &&
    q'.2.all fun b => decide ((b.1, b.2.map (valueOf q' t)) ∈ q.2)

/-- Every query of `us` has a head of the length of the head of `q₀`. -/
private def headsLike (q₀ : Disjunct) (us : List Disjunct) : Bool :=
  us.all fun q => decide (q.1.length = q₀.1.length)

/-- The atom `a` and every atom of the queries of `us` with the same relation name have the same
arity. -/
private def arityWith (a : ℕ × List ℕ) (us : List Disjunct) : Bool :=
  us.all fun q => q.2.all fun b => !decide (a.1 = b.1) || decide (a.2.length = b.2.length)

/-- Every head variable of `q` occurs in an atom of `q`. -/
private def rangeOk (q : Disjunct) : Bool :=
  q.1.all fun v => q.2.any fun a => a.2.any fun e => decide (v = e)

/-- The well-formedness part of the check: some query `q₀` of `U₁` has a head whose length every
head shares, `U₂` has a query, atoms with the same relation name have the same arity, and every
head variable occurs in an atom of its query. -/
private def wfCheck (i : UnionOfConjunctiveQueriesContainmentInstance) : Bool :=
  i.1.any (fun q₀ => headsLike q₀ i.1 && headsLike q₀ i.2) && i.2.any (fun _ => true) &&
    i.1.all (fun q => q.2.all fun a => arityWith a i.1 && arityWith a i.2) &&
    i.2.all (fun q => q.2.all fun a => arityWith a i.1 && arityWith a i.2) &&
    i.1.all rangeOk && i.2.all rangeOk

/-- Accept a well-formed instance if every query of the first union receives a homomorphism
from some query of the second union using some image list in `T`. -/
private def check (i : UnionOfConjunctiveQueriesContainmentInstance) (T : Certificate) : Bool :=
  wfCheck i && i.1.all fun q => T.any fun t => i.2.any fun q' => itemOk q q' t

/-- The well-formedness part of the check is `WellFormed`. -/
private theorem wfCheck_iff (i : UnionOfConjunctiveQueriesContainmentInstance) :
    wfCheck i = true ↔ WellFormed i := by
  obtain ⟨u₁, u₂⟩ := i
  simp only [wfCheck, headsLike, arityWith, rangeOk, WellFormed, union₁, union₂, ← List.map_append,
    List.forall_mem_map, toCQ, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.mem_append, ne_eq, List.map_eq_nil_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨q₀, hq₀, h₁, h₂⟩, q₂, hq₂, -⟩, ha₁⟩, ha₂⟩, hr₁⟩, hr₂⟩
    refine ⟨List.ne_nil_of_mem hq₀, List.ne_nil_of_mem hq₂, ?_, ?_, ?_⟩
    · intro q hq q' hq'
      have e : ∀ r, r ∈ u₁ ∨ r ∈ u₂ → r.1.length = q₀.1.length := by
        rintro r (hr | hr)
        · exact h₁ r hr
        · exact h₂ r hr
      rw [e q hq, e q' hq']
    · intro q hq q' hq' a ha b hb hab
      have ha' : ∀ b ∈ q'.2, ¬a.1 = b.1 ∨ a.2.length = b.2.length := by
        rcases hq with hq | hq <;> rcases hq' with hq' | hq'
        · exact ((ha₁ q hq a ha).1 q' hq')
        · exact ((ha₁ q hq a ha).2 q' hq')
        · exact ((ha₂ q hq a ha).1 q' hq')
        · exact ((ha₂ q hq a ha).2 q' hq')
      rcases ha' b hb with h | h
      · exact absurd hab h
      · exact h
    · intro q hq v hv
      obtain ⟨a, ha, e, he, rfl⟩ : ∃ a ∈ q.2, ∃ e ∈ a.2, v = e := by
        rcases hq with hq | hq
        · exact hr₁ q hq v hv
        · exact hr₂ q hq v hv
      exact ⟨a, ha, he⟩
  · rintro ⟨h₁, h₂, hh, ha, hr⟩
    obtain ⟨q₀, hq₀⟩ := List.exists_mem_of_ne_nil u₁ h₁
    obtain ⟨q₂, hq₂⟩ := List.exists_mem_of_ne_nil u₂ h₂
    refine ⟨⟨⟨⟨⟨⟨q₀, hq₀, fun q hq => hh q (Or.inl hq) q₀ (Or.inl hq₀),
      fun q hq => hh q (Or.inr hq) q₀ (Or.inl hq₀)⟩, q₂, hq₂, trivial⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro q hq a hb
      refine ⟨fun q' hq' b hb' => ?_, fun q' hq' b hb' => ?_⟩ <;>
        · by_cases hab : a.1 = b.1
          · exact Or.inr (ha q (Or.inl hq) q' (by simp [hq']) a hb b hb' hab)
          · exact Or.inl hab
    · intro q hq a hb
      refine ⟨fun q' hq' b hb' => ?_, fun q' hq' b hb' => ?_⟩ <;>
        · by_cases hab : a.1 = b.1
          · exact Or.inr (ha q (Or.inr hq) q' (by simp [hq']) a hb b hb' hab)
          · exact Or.inl hab
    · intro q hq v hv
      obtain ⟨a, ha, hva⟩ := hr q (Or.inl hq) v hv
      exact ⟨a, ha, v, hva, rfl⟩
    · intro q hq v hv
      obtain ⟨a, ha, hva⟩ := hr q (Or.inr hq) v hv
      exact ⟨a, ha, v, hva, rfl⟩

private theorem itemOk_iff (q q' : Disjunct) (t : List ℕ) :
    itemOk q q' t = true ↔ Hom (toCQ q') (toCQ q) (valueOf q' t) := by
  simp only [itemOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Hom, toCQ]

/-- **Soundness.** A passing certificate gives a well-formed instance whose first union is
contained in the second. -/
private theorem check_sound {i : UnionOfConjunctiveQueriesContainmentInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ UnionOfConjunctiveQueriesContainmentFeasible i := by
  simp only [check, Bool.and_eq_true, wfCheck_iff, List.all_eq_true, List.any_eq_true, itemOk_iff]
    at h
  refine ⟨h.1, (unionContained_iff_hom _ _).2 fun Q hQ => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hQ
  obtain ⟨t, -, q', hq', hg⟩ := h.2 q hq
  exact ⟨toCQ q', List.mem_map_of_mem hq', valueOf q' t, hg⟩

/-- A homomorphism from `q'` to `q` gives a passing list of images in occurrence order. -/
private theorem itemOk_of_hom {q' q : Disjunct} {g : ℕ → ℕ} (hg : Hom (toCQ q') (toCQ q) g) :
    itemOk q q' ((occ q').map g) = true := by
  have he : ∀ v ∈ occ q', valueOf q' ((occ q').map g) v = g v := by
    intro v hv
    simp [valueOf, List.getD_eq_getElem?_getD, List.getElem?_idxOf hv]
  rw [itemOk_iff]
  refine ⟨(List.map_congr_left fun v hv => he v (List.mem_append_left _ hv)).trans hg.1, ?_⟩
  intro b hb
  rw [List.map_congr_left fun v hv => he v (List.mem_append_right _
    (List.mem_flatMap.2 ⟨b, hb, hv⟩))]
  exact hg.2 b hb

/-- A homomorphism sends the variable occurrences of `q'` to variable occurrences of `q`. -/
private theorem mem_occ_of_hom {q' q : Disjunct} {g : ℕ → ℕ} (hg : Hom (toCQ q') (toCQ q) g)
    {v : ℕ} (hv : v ∈ occ q') : g v ∈ occ q := by
  obtain ⟨hhead, hbody⟩ := hg
  simp only [toCQ] at hhead hbody
  rcases List.mem_append.1 hv with hv | hv
  · exact List.mem_append_left _ (hhead ▸ List.mem_map_of_mem hv)
  · obtain ⟨b, hb, hvb⟩ := List.mem_flatMap.1 hv
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hbody b hb, List.mem_map_of_mem hvb⟩)

/-- The occurrence list of a query takes no more bits to encode than the query. -/
private theorem length_encode_occ_le (q : Disjunct) :
    (bitEncode (occ q)).length ≤ (bitEncode q).length := by
  have hb (B : List (ℕ × List ℕ)) :
      (bitEncode (B.flatMap Prod.snd)).length ≤ (bitEncode B).length := by
    induction B with
    | nil => exact le_rfl
    | cons a B ih =>
      rw [List.flatMap_cons, PolyRaw.encode_append, List.length_append, length_bitEncode_cons,
        length_bitEncode_prod]
      omega
  rw [occ, PolyRaw.encode_append, List.length_append, length_bitEncode_prod]
  have := hb q.2
  omega

/-- **Completeness.** For a well-formed instance whose first union is contained in the second,
there is a passing certificate of encoded length at most `n (2 n (2 n + 1) + 1)`, where `n` is
the length of the canonical instance encoding. -/
private theorem check_complete {i : UnionOfConjunctiveQueriesContainmentInstance}
    (hw : WellFormed i) (hf : UnionOfConjunctiveQueriesContainmentFeasible i) :
    let n := (bitEncode i).length
    ∃ T, check i T = true ∧ (bitEncode T).length ≤ n * (2 * (n * (2 * n + 1)) + 1) := by
  let n := (bitEncode i).length
  have hn : (bitEncode i.1).length + (bitEncode i.2).length ≤ n := by
    unfold n
    rw [length_bitEncode_prod]
    omega
  have hocc (q : Disjunct) (hq : q ∈ i.1 ++ i.2) : (bitEncode (occ q)).length ≤ n := by
    have h := length_bitEncode_le_of_mem hq
    rw [PolyRaw.encode_append, List.length_append] at h
    have := length_encode_occ_le q
    omega
  have ht : ∀ q ∈ i.1, ∃ t, (∃ q' ∈ i.2, itemOk q q' t = true) ∧
      (bitEncode t).length ≤ n * (2 * n + 1) := by
    intro q hq
    obtain ⟨Q', hQ', g, hg⟩ :=
      (unionContained_iff_hom _ _).1 hf (toCQ q) (List.mem_map_of_mem hq)
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hQ'
    refine ⟨(occ q').map g, ⟨q', hq', itemOk_of_hom hg⟩, ?_⟩
    refine (length_bitEncode_list_le (m := n) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro w hw'
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw'
      have himage := length_bitEncode_le_of_mem (mem_occ_of_hom hg hv)
      have hquery := hocc q (List.mem_append_left _ hq)
      omega
    · rw [List.length_map]
      exact (length_le_length_bitEncode _).trans (hocc q' (List.mem_append_right _ hq'))
  let item (q : {q // q ∈ i.1}) := (ht q.1 q.2).choose
  refine ⟨i.1.attach.map item, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, wfCheck_iff, List.all_eq_true, List.any_eq_true]
    exact ⟨hw, fun q hq => ⟨item ⟨q, hq⟩, List.mem_map_of_mem (List.mem_attach _ _),
      (ht q hq).choose_spec.1⟩⟩
  · refine (length_bitEncode_list_le (m := n * (2 * n + 1)) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro t ht'
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 ht'
      exact (ht q.1 q.2).choose_spec.2
    · rw [List.length_map, List.length_attach]
      have := length_le_length_bitEncode i.1
      omega

/-! ### Polynomial time on decoded instances -/

/-- The Boolean check on a decoded instance and a list of image lists is raw polynomial-time. -/
private theorem checkPoly :
    PolyRaw (fun z : UnionOfConjunctiveQueriesContainmentInstance × Certificate =>
      check z.1 z.2) := by
  unfold check wfCheck headsLike arityWith rangeOk itemOk valueOf occ
  fun_prop

/-- **UNION OF CONJUNCTIVE QUERIES CONTAINMENT belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem unionOfConjunctiveQueriesContainment_mem_NP :
    unionOfConjunctiveQueriesContainmentDec ∈ Cslib.Complexity.NP := by
  classical
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  have hcU := polyCanonical_list (polyCanonical_prod hc
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat hc)))
  have hdU := polyDecodable_list (polyDecodable_prod hd
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat hd)))
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ UnionOfConjunctiveQueriesContainmentFeasible i)
    (polyCanonical_prod hcU hcU) (polyDecodable_prod hdU hdU)
    (polyCanonical_list hc) (polyDecodable_list hd) (fun x => ?_) checkPoly
    (fun _ _ => check_sound) (Polynomial.X * (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1))
    (fun i h => ?_)
  · cases hx : bitDecode (α := UnionOfConjunctiveQueriesContainmentInstance) x <;>
      simp [unionOfConjunctiveQueriesContainmentDec, hx]
  · simpa using check_complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.UnionOfConjunctiveQueriesContainment
