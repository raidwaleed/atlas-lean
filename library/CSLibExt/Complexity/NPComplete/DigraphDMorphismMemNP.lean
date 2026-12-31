/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DigraphDMorphismDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameRows
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Digraph D-morphism belongs to NP

The vertex counts are binary, so even a table with one entry per source vertex can be too
long. For a well-formed instance admitting a D-morphism, `exists_table` lists the images of
the endpoints of source arcs in increasing order of vertex. An omitted source vertex is
isolated, so it has no outgoing arc with which to lift an arc from its image. Its image is
therefore a sink and can serve as a common image for all omitted vertices.

`mem_NP_of_polyRaw` handles decoding. On the decoded instance and certificate, `Valid` checks
that both arc lists are loop-free and in range, the table has strictly increasing keys and
in-range entries, and the fallback is a target sink unless the table covers all vertices.
It checks that each source arc maps to a target arc in either direction and that every
target arc leaving a listed image lifts to a source arc from the corresponding key.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DigraphDMorphism

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Table := List (ℕ × ℕ)

/-- `T` gives distinct keys and in-range values. The fallback `d` is needed only when
some source vertex has no row. The last two clauses check the two arc conditions. -/
private def Valid (i : DigraphDMorphismInstance) (d : ℕ) (T : Table) : Prop :=
  WellFormed i ∧
  (T.map Prod.fst).Pairwise (· < ·) ∧ (∀ p ∈ T, p.1 < i.1) ∧ (∀ p ∈ T, p.2 < i.2.2.1) ∧
  (T.length = i.1 ∨ (d < i.2.2.1 ∧ ∀ b ∈ i.2.2.2, d ≠ b.1)) ∧
  (∀ a ∈ i.2.1, ∃ b ∈ i.2.2.2,
    ((a.1, b.1) ∈ T ∧ (a.2, b.2) ∈ T) ∨ ((a.1, b.2) ∈ T ∧ (a.2, b.1) ∈ T)) ∧
  ∀ p ∈ T, ∀ b ∈ i.2.2.2, p.2 = b.1 → ∃ q ∈ T, (p.1, q.1) ∈ i.2.1 ∧ q.2 = b.2

private theorem Valid.sound {i : DigraphDMorphismInstance} {d : ℕ} {T : Table}
    (h : Valid i d T) : WellFormed i ∧ DigraphDMorphismFeasible i := by
  obtain ⟨hw, hsort, hk, hv, hd, hmap, hlift⟩ := h
  have total (u : Fin i.1) : ∃ y : Fin i.2.2.1,
      ((u.val, y.val) ∈ T ∨ (u.val ∉ T.map Prod.fst ∧ ∀ b ∈ i.2.2.2, y.val ≠ b.1)) := by
    by_cases hu : u.val ∈ T.map Prod.fst
    · obtain ⟨p, hp, he⟩ := List.mem_map.mp hu
      exact ⟨⟨p.2, hv p hp⟩, Or.inl (by rw [← he]; exact hp)⟩
    · rcases hd with hlen | ⟨hlt, hsink⟩
      · exact (hu (FrameRows.mem_of_nodup_of_lt_of_length_le (hsort.imp ne_of_lt)
          (by simpa using hk) (by simp [hlen]) u.isLt)).elim
      · exact ⟨⟨d, hlt⟩, Or.inr ⟨hu, hsink⟩⟩
  choose f hf using total
  have readRow (u : Fin i.1) {y : ℕ} (hy : (u.val, y) ∈ T) : (f u).val = y := by
    rcases hf u with hp | ⟨hmiss, -⟩
    · exact congrArg Prod.snd (List.inj_on_of_nodup_map (hsort.imp ne_of_lt) hp hy rfl)
    · exact (hmiss (List.mem_map.mpr ⟨_, hy, rfl⟩)).elim
  refine ⟨hw, f, fun u v huv => ?_, fun u y huy => ?_⟩
  · obtain ⟨b, hb, h | h⟩ := hmap (u.val, v.val) huv
    · left
      change ((f u).val, (f v).val) ∈ i.2.2.2
      rw [readRow u h.1, readRow v h.2]
      exact hb
    · right
      change ((f v).val, (f u).val) ∈ i.2.2.2
      rw [readRow v h.2, readRow u h.1]
      exact hb
  · rcases hf u with hp | ⟨-, hsink⟩
    · obtain ⟨q, hq, ha, he⟩ := hlift _ hp ((f u).val, y.val) huy rfl
      let v : Fin i.1 := ⟨q.1, hk q hq⟩
      exact ⟨v, Fin.ext ((readRow v hq).trans he), ha⟩
    · exact (hsink ((f u).val, y.val) huy rfl).elim

/-- Restrict the map to the endpoints of listed arcs. An omitted vertex, if there is one,
provides the fallback through its image. -/
private theorem exists_table {i : DigraphDMorphismInstance} (hw : WellFormed i)
    (hf : DigraphDMorphismFeasible i) :
    ∃ d T, Valid i d T ∧ d ≤ i.2.2.1 ∧ T.length ≤ 2 * i.2.1.length := by
  obtain ⟨f, hmap, hlift⟩ := hf
  let ends := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  let keys := (List.range i.1).filter fun u => ends.contains u
  let g (u : ℕ) := if hu : u < i.1 then (f ⟨u, hu⟩).val else 0
  let T := keys.map fun u => (u, g u)
  have hkeys : T.map Prod.fst = keys := by simp [T, List.map_map, Function.comp_def]
  have hk (u : ℕ) : u ∈ keys ↔ u < i.1 ∧ u ∈ ends := by simp [keys]
  have hrow (u : Fin i.1) (hu : u.val ∈ ends) : (u.val, (f u).val) ∈ T :=
    List.mem_map.mpr ⟨u.val, (hk _).mpr ⟨u.isLt, hu⟩, by simp [g]⟩
  have hlen : T.length ≤ 2 * i.2.1.length := by
    have hsub : keys ⊆ ends := fun u hu => ((hk u).mp hu).2
    have h := ((List.nodup_range.filter _).subperm hsub).length_le
    simpa [T, keys, ends, two_mul] using h
  have hd : ∃ d ≤ i.2.2.1, T.length = i.1 ∨ (d < i.2.2.1 ∧ ∀ b ∈ i.2.2.2, d ≠ b.1) := by
    by_cases h : ∀ u : Fin i.1, u.val ∈ ends
    · have he : keys = List.range i.1 := List.filter_eq_self.mpr fun u hu =>
        List.contains_iff_mem.mpr (h ⟨u, List.mem_range.mp hu⟩)
      exact ⟨0, Nat.zero_le _, Or.inl (by simp [T, he])⟩
    · obtain ⟨u, hu⟩ := not_forall.mp h
      refine ⟨(f u).val, (f u).isLt.le, Or.inr ⟨(f u).isLt, fun b hb he => ?_⟩⟩
      have ha : (DigraphH i).Adj (f u) ⟨b.2, (hw.2 b hb).2.1⟩ := by
        change ((f u).val, b.2) ∈ i.2.2.2
        rw [he]
        exact hb
      obtain ⟨v, -, huv⟩ := hlift u _ ha
      exact hu (List.mem_append_left _ (List.mem_map.mpr ⟨(u.val, v.val), huv, rfl⟩))
  obtain ⟨d, hd, hs⟩ := hd
  refine ⟨d, T, ⟨hw, ?_, ?_, ?_, hs, ?_, ?_⟩, hd, hlen⟩
  · rw [hkeys]
    exact List.pairwise_lt_range.filter _
  · intro p hp
    exact ((hk p.1).mp (hkeys ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)).1
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    simp only [g, dite_eq_left ((hk u).mp hu).1]
    exact (f _).isLt
  · intro a ha
    let u : Fin i.1 := ⟨a.1, (hw.1 a ha).1⟩
    let v : Fin i.1 := ⟨a.2, (hw.1 a ha).2.1⟩
    have hu := hrow u (List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
    have hv := hrow v (List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
    rcases hmap u v ha with hb | hb
    · exact ⟨((f u).val, (f v).val), hb, Or.inl ⟨hu, hv⟩⟩
    · exact ⟨((f v).val, (f u).val), hb, Or.inr ⟨hu, hv⟩⟩
  · intro p hp b hb he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    let u : Fin i.1 := ⟨a, ((hk a).mp ha).1⟩
    have hu : (f u).val = b.1 := by simpa [g, u, ((hk a).mp ha).1] using he
    have hy : (DigraphH i).Adj (f u) ⟨b.2, (hw.2 b hb).2.1⟩ := by
      change ((f u).val, b.2) ∈ i.2.2.2
      rw [hu]
      exact hb
    obtain ⟨v, hv, huv⟩ := hlift u _ hy
    exact ⟨(v.val, (f v).val), hrow v (List.mem_append_right _
      (List.mem_map.mpr ⟨(u.val, v.val), huv, rfl⟩)), huv, congrArg Fin.val hv⟩

private instance instDecidableValid (i : DigraphDMorphismInstance) (d : ℕ) (T : Table) :
    Decidable (Valid i d T) := by
  letI : Decidable (WellFormed i) := by unfold WellFormed; infer_instance
  unfold Valid
  infer_instance

private theorem polyValid : PolyRaw (fun z : DigraphDMorphismInstance × ℕ × Table =>
    decide (Valid z.1 z.2.1 z.2.2)) := by
  unfold Valid WellFormed
  refine PolyRaw.decide_and ?_ (PolyRaw.decide_and ?_ ?_)
  · simp only [Bool.decide_and, List.decide_forall_mem, ne_eq, decide_not]
    fun_prop
  · simpa only [decide_eq_true_eq] using PolyRaw.listPairwise
      (h := fun z : DigraphDMorphismInstance × ℕ × Table => z.2.2.map Prod.fst)
      (R := fun _ x y => decide (x < y)) (by fun_prop) (by fun_prop)
  · simp only [Bool.decide_and, Bool.decide_or, ne_eq, decide_not, List.decide_forall_mem,
      List.decide_exists_mem, decide_implies, dite_eq_ite]
    fun_prop

private theorem certificate_bound {i : DigraphDMorphismInstance} {d : ℕ} {T : Table}
    (h : Valid i d T) (hd : d ≤ i.2.2.1) (hlen : T.length ≤ 2 * i.2.1.length) :
    (bitEncode (d, T)).length ≤ 2 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨-, -, hk, hv, -⟩ := h
  set N := (bitEncode i).length
  have hsize : 2 * i.1.size + 1 + i.2.2.1.size + 2 * i.2.1.length ≤ N := by
    simp only [N, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    have := PolyRaw.length_le_encode_list i.2.1
    omega
  have hT : (bitEncode T).length ≤ N * (2 * N + 1) := by
    refine (PolyRaw.length_encode_list_le T N ?_).trans (Nat.mul_le_mul_right _ (by omega))
    intro p hp
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := Nat.size_le_size (hk p hp).le
    have := Nat.size_le_size (hv p hp).le
    omega
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  have hd' : d.size ≤ N := (Nat.size_le_size hd).trans (by omega)
  nlinarith

/-- **DIGRAPH D-MORPHISM belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem digraphDMorphism_mem_NP :
    digraphDMorphismDec ∈ Cslib.Complexity.NP := by
  have canTable := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have decTable := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have canCert := polyCanonical_prod polyCanonical_nat canTable
  have decCert := polyDecodable_prod polyDecodable_nat decTable
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ DigraphDMorphismFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod canTable canCert))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod decTable decCert))
    canCert decCert ?_ polyValid
    (fun _ _ h => Valid.sound (of_decide_eq_true h)) (Polynomial.C 2 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := DigraphDMorphismInstance) x <;> simp [digraphDMorphismDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨d, T, h, hd, hl⟩ := exists_table hw hf
    exact ⟨(d, T), decide_eq_true h, by simpa using certificate_bound h hd hl⟩

end MetaMathlibExt.Complexity.NPComplete.DigraphDMorphism
