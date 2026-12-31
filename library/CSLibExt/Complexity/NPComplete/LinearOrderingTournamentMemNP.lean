/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LinearOrderingTournamentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# LINEAR ORDERING (TOURNAMENTS) belongs to NP

Suppose a nonempty tournament is given by a list of arcs without repetitions and some ordering
has at least $K$ forward arcs. An accepted certificate lists the ranks in vertex order followed
by $K$ distinct forward arcs. There is such a witness of encoded length at most $16 (m + 1)^2$,
where $m$ is the length of the canonical instance encoding. See `LinearOrderingTournamentDefs`
for the problem and its references.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LinearOrderingTournament

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Certificate := List ℕ × List (ℕ × ℕ)

-- Inverting a permutation interchanges the order list and the table of ranks.
private def inverseOrder (n : ℕ) (L : List ℕ) := (List.range n).map fun a => L.idxOf a

private theorem inverseOrder_perm {n : ℕ} {L : List ℕ} (hp : L.Perm (List.range n)) :
    (inverseOrder n L).Perm (List.range n) := by
  have hd : (inverseOrder n L).Nodup := List.nodup_range.map_on fun _ ha _ _ h =>
    (List.idxOf_inj (hp.mem_iff.mpr ha)).mp h
  refine (List.subperm_of_subset hd ?_).perm_of_length_le (by simp [inverseOrder])
  intro v hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
  have h := List.idxOf_lt_length_iff.mpr (hp.mem_iff.mpr ha)
  exact List.mem_range.mpr (h.trans_eq (hp.length_eq.trans List.length_range))

private def rank (R : List ℕ) (a : ℕ) : ℕ := R[a]?.getD 0

private theorem rank_inverseOrder {n a : ℕ} (L : List ℕ) (ha : a < n) :
    rank (inverseOrder n L) a = L.idxOf a := by
  have h : a < (inverseOrder n L).length := by simpa [inverseOrder]
  simp only [rank, List.getElem?_eq_getElem h, Option.getD_some]
  simp only [inverseOrder, List.getElem_map, List.getElem_range]

private theorem idxOf_inverseOrder {n a : ℕ} {R : List ℕ} (hp : R.Perm (List.range n))
    (ha : a < n) : (inverseOrder n R).idxOf a = rank R a := by
  have h : a < R.length := by rwa [hp.length_eq, List.length_range]
  have hv := List.mem_range.mp (hp.subset (List.getElem_mem h))
  have hi : R[a] < (inverseOrder n R).length := by simpa [inverseOrder]
  have he : (inverseOrder n R)[R[a]] = a := by
    simp only [inverseOrder, List.getElem_map, List.getElem_range,
      (hp.nodup_iff.mpr List.nodup_range).idxOf_getElem a h]
  have hd := (inverseOrder_perm hp).nodup_iff.mpr List.nodup_range
  simpa only [he, rank, List.getElem?_eq_getElem h, Option.getD_some] using hd.idxOf_getElem _ hi

private def Valid (i : LinearOrderingTournamentInstance) (R : List ℕ) (F : List (ℕ × ℕ)) : Prop :=
  WellFormed i ∧ R.Perm (List.range i.1) ∧ F.Nodup ∧ F.length = i.2.2 ∧
    ∀ e ∈ F, e ∈ i.2.1 ∧ rank R e.1 < rank R e.2

private theorem valid_sound {i : LinearOrderingTournamentInstance} {R : List ℕ}
    {F : List (ℕ × ℕ)} (h : Valid i R F) : WellFormed i ∧ LinearOrderingTournamentFeasible i := by
  obtain ⟨hw, hp, hd, hl, hf⟩ := h
  obtain ⟨G, hg, hs⟩ := List.subperm_of_subset hd (show F ⊆ i.2.1 from fun _ he => (hf _ he).1)
  refine ⟨hw, inverseOrder i.1 R, inverseOrder_perm hp, G, hs, (hg.length_eq.trans hl).ge, ?_⟩
  intro e he
  obtain ⟨ha, hb, -⟩ := hw.2.2.1 e (hs.subset he)
  rw [idxOf_inverseOrder hp ha, idxOf_inverseOrder hp hb]
  exact (hf _ (hg.subset he)).2

private theorem valid_complete {i : LinearOrderingTournamentInstance} (hw : WellFormed i)
    (hf : LinearOrderingTournamentFeasible i) : ∃ R F, Valid i R F := by
  obtain ⟨L, hp, G, hs, hl, hforward⟩ := hf
  have ht := List.take_sublist i.2.2 G
  refine ⟨inverseOrder i.1 L, G.take i.2.2, hw, inverseOrder_perm hp,
    (ht.trans hs).nodup hw.2.1, by rw [List.length_take, min_eq_left hl], ?_⟩
  intro e he
  have hm := hs.subset (ht.subset he)
  obtain ⟨ha, hb, -⟩ := hw.2.2.1 e hm
  refine ⟨hm, ?_⟩
  rw [rank_inverseOrder L ha, rank_inverseOrder L hb]
  exact hforward e (ht.subset he)

/-! ### Size of the certificate -/

-- Every nonzero vertex is the sum of the endpoints of some arc incident to zero.
private theorem vertex_bound {n k : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, k)) :
    n ≤ E.length + 1 := by
  have hs : List.range n ⊆ 0 :: E.map (fun e => e.1 + e.2) := by
    intro a ha
    by_cases h : 0 = a
    · exact List.mem_cons.mpr (.inl h.symm)
    refine List.mem_cons.mpr (.inr (List.mem_map.mpr ?_))
    rcases hw.2.2.2 0 hw.1 a (List.mem_range.mp ha) h with hm | hm
    · exact ⟨(0, a), hm, Nat.zero_add _⟩
    · exact ⟨(a, 0), hm, Nat.add_zero _⟩
  simpa using (List.subperm_of_subset List.nodup_range hs).length_le

private theorem certificate_bound {i : LinearOrderingTournamentInstance} {R : List ℕ}
    {F : List (ℕ × ℕ)} (hv : Valid i R F) :
    (bitEncode (R, F)).length ≤ 16 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨hw, hp, hd, -, hf⟩ := hv
  have hE := (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
  have hm := (PolyRaw.length_le_encode_list i.2.1).trans hE
  have hn := (vertex_bound hw).trans (Nat.add_le_add_right hm 1)
  have hR := bounded_nat_list_encode_length_le R _
    ((hp.length_eq.trans List.length_range).le.trans hn)
    (fun _ ha => (List.mem_range.mp (hp.subset ha)).trans_le hn)
  have hl := (List.subperm_of_subset hd
    (show F ⊆ i.2.1 from fun _ he => (hf _ he).1)).length_le.trans hm
  have hF := PolyRaw.length_encode_list_le F (bitEncode i).length fun e he =>
    (PolyRaw.length_encode_mem_le (hf e he).1).trans hE
  rw [PolyRaw.length_encode_prod]
  dsimp only
  nlinarith only [hR, hF.trans (Nat.mul_le_mul_right _ hl)]

/-! ### Verification on decoded values -/

-- Once the ranks form a permutation, they enumerate all vertices. Loop over them rather
-- than constructing a range from the binary vertex count of a possibly malformed input.
private def check (z : LinearOrderingTournamentInstance × Certificate) : Bool :=
  let n := z.1.1
  let E := z.1.2.1
  let R := z.2.1
  let F := z.2.2
  decide (0 < n) && decide (E.dedup = E) &&
    E.all (fun e => decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ E)) &&
    decide (R.dedup = R) && decide (R.length = n) && R.all (fun a => decide (a < n)) &&
    R.all (fun a => R.all fun b => decide (a = b) || decide ((a, b) ∈ E) || decide ((b, a) ∈ E)) &&
    decide (F.dedup = F) && decide (F.length = z.1.2.2) &&
    F.all (fun e => decide (e ∈ E) && decide (rank R e.1 < rank R e.2))

private theorem check_iff {i : LinearOrderingTournamentInstance} {R : List ℕ} {F : List (ℕ × ℕ)} :
    check (i, R, F) = true ↔ Valid i R F := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.dedup_eq_self, List.all_eq_true, and_assoc, or_assoc]
  constructor
  · rintro ⟨hn, hd, he, hr, hl, hb, hc, hf⟩
    have hp : R.Perm (List.range i.1) := (List.subperm_of_subset hr fun a ha =>
      List.mem_range.mpr (hb a ha)).perm_of_length_le (by simp [hl])
    refine ⟨⟨hn, hd, he, ?_⟩, hp, hf⟩
    intro a ha b hbr hne
    exact (hc a (hp.mem_iff.mpr (List.mem_range.mpr ha)) b
      (hp.mem_iff.mpr (List.mem_range.mpr hbr))).resolve_left hne
  · rintro ⟨⟨hn, hd, he, hc⟩, hp, hf⟩
    have hb : ∀ a ∈ R, a < i.1 := fun _ ha => List.mem_range.mp (hp.subset ha)
    refine ⟨hn, hd, he, hp.nodup_iff.mpr List.nodup_range, hp.length_eq.trans List.length_range,
      hb, ?_, hf⟩
    exact fun a ha b hbr => or_iff_not_imp_left.mpr (hc a (hb a ha) b (hb b hbr))

private theorem polyCheck : PolyRaw check := by
  unfold check
  simp only [rank, ← List.getD_eq_getElem?_getD]
  fun_prop

/-- **LINEAR ORDERING (TOURNAMENTS) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem linearOrderingTournament_mem_NP :
    linearOrderingTournamentDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ LinearOrderingTournamentFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd polyDecodable_nat))
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat) hc)
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) hd)
    ?_ polyCheck (fun _ _ h => valid_sound (check_iff.mp h))
    (Polynomial.C 16 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := LinearOrderingTournamentInstance) x <;>
      simp [linearOrderingTournamentDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨R, F, hv⟩ := valid_complete hw hf
    exact ⟨(R, F), check_iff.mpr hv, by simpa using certificate_bound hv⟩

end MetaMathlibExt.Complexity.NPComplete.LinearOrderingTournament
