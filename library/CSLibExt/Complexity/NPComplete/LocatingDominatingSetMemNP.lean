/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LocatingDominatingSetDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# LOCATING-DOMINATING SET belongs to NP

The vertex count `n` is binary, so even a minimum dominating set may be too large to list:
it must include every isolated vertex. Instead, for a well-formed yes-instance `(n, E, d)`,
list the complement `T` of a locating-dominating set of size at most `d`. Every vertex in `T`
is an endpoint of a listed edge, so this witness has at most `2 * E.length` entries.

The typed verifier checks well-formedness, that `T` lists distinct vertices below `n`, and
that `n ≤ T.length + d`. For each pair of distinct vertices in `T`, it looks for a neighbor
outside `T` of one but not the other. On the diagonal it asks only for a neighbor outside `T`,
which checks domination.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LocatingDominatingSet

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### A sparse description of the complement -/

private def Joined (E : List (ℕ × ℕ)) (u z : ℕ) : Prop := (u, z) ∈ E ∨ (z, u) ∈ E

private def Mark (E : List (ℕ × ℕ)) (T : List ℕ) (u v : ℕ) : Prop :=
  ∃ z, Joined E u z ∧ z ∉ T ∧ (u = v ∨ ¬Joined E v z)

private def Located (E : List (ℕ × ℕ)) (T : List ℕ) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, Mark E T u v ∨ Mark E T v u

private theorem mark_iff {n d : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, d))
    {S : Finset (Fin n)} {T : List ℕ} (ht : ∀ a : Fin n, a.val ∈ T ↔ a ∉ S) (u v : Fin n) :
    Mark E T u.val v.val ↔ ∃ z ∈ S, (Graph (n, E, d)).Adj u z ∧
      (u = v ∨ ¬(Graph (n, E, d)).Adj v z) := by
  have adj (a z : Fin n) : (Graph (n, E, d)).Adj a z ↔ Joined E a.val z.val := by
    change a ≠ z ∧ Joined E a.val z.val ↔ _
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    rintro rfl
    exact (hw.2 _ (Or.elim h id id)).2.2.1 rfl
  simp only [adj, ← Fin.val_inj]
  constructor
  · rintro ⟨z, hz, hn, hv⟩
    have hz' : z < n := hz.elim (fun h => (hw.2 _ h).2.1) (fun h => (hw.2 _ h).1)
    exact ⟨⟨z, hz'⟩, not_not.mp (mt (ht _).mpr hn), hz, hv⟩
  · rintro ⟨z, hz, h, hv⟩
    exact ⟨z.val, h, fun he => (ht z).mp he hz, hv⟩

private theorem located_iff {n d : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, d))
    {S : Finset (Fin n)} {T : List ℕ} (ht : ∀ a : Fin n, a.val ∈ T ↔ a ∉ S)
    (hb : ∀ a ∈ T, a < n) : Located E T ↔ IsLocatingDominating (Graph (n, E, d)) S := by
  constructor
  · intro h
    constructor
    · intro u
      by_cases hu : u ∈ S
      · exact Or.inl hu
      have hm := h u.val ((ht u).mpr hu) u.val ((ht u).mpr hu)
      obtain ⟨z, hz, haz, -⟩ := (mark_iff hw ht u u).mp (hm.elim id id)
      exact Or.inr ⟨z, hz, haz.symm⟩
    · intro u v hu hv hne he
      have sub (a b : Fin n) (hab : a ≠ b)
          (hs : (Graph (n, E, d)).neighborSet a ∩ ↑S = (Graph (n, E, d)).neighborSet b ∩ ↑S) :
          ¬Mark E T a.val b.val := by
        intro hm
        obtain ⟨z, hz, ha, hnot⟩ := (mark_iff hw ht a b).mp hm
        have hz' : z ∈ (Graph (n, E, d)).neighborSet a ∩ ↑S := ⟨ha, hz⟩
        rw [hs] at hz'
        exact (hnot.resolve_left hab) hz'.1
      exact (h _ ((ht u).mpr hu) _ ((ht v).mpr hv)).elim (sub u v hne he) (sub v u hne.symm he.symm)
  · rintro ⟨dom, loc⟩ a ha b hb'
    let u : Fin n := ⟨a, hb a ha⟩
    let v : Fin n := ⟨b, hb b hb'⟩
    have hu := (ht u).mp ha
    have hv := (ht v).mp hb'
    rw [show a = u.val from rfl, show b = v.val from rfl, mark_iff hw ht, mark_iff hw ht]
    by_cases he : u = v
    · obtain ⟨z, hz, h⟩ := (dom u).resolve_left hu
      exact Or.inl ⟨z, hz, h.symm, Or.inl he⟩
    by_contra! h
    apply loc u v hu hv he
    ext z
    simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Finset.mem_coe]
    grind

private theorem length_of_located {E : List (ℕ × ℕ)} {T : List ℕ} (h : Located E T)
    (hnd : T.Nodup) : T.length ≤ 2 * E.length := by
  have sub : T ⊆ E.map Prod.fst ++ E.map Prod.snd := by
    intro u hu
    obtain ⟨z, he, -⟩ := (h u hu u hu).elim id id
    exact List.mem_append.mpr (he.imp (fun h => List.mem_map_of_mem (f := Prod.fst) h)
      fun h => List.mem_map_of_mem (f := Prod.snd) h)
  simpa [two_mul] using (List.subperm_of_subset hnd sub).length_le

/-! ### Checking the complement on decoded values -/

private def hasMark (E : List (ℕ × ℕ)) (T : List ℕ) (u v : ℕ) : Bool :=
  let side (a z : ℕ) := decide (u = a) && !decide (z ∈ T) &&
    (decide (u = v) || !(decide ((v, z) ∈ E) || decide ((z, v) ∈ E)))
  E.any fun e => side e.1 e.2 || side e.2 e.1

private theorem hasMark_iff (E : List (ℕ × ℕ)) (T : List ℕ) (u v : ℕ) :
    hasMark E T u v = true ↔ Mark E T u v := by
  simp only [hasMark, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, decide_eq_true_eq, and_assoc, Mark, Joined]
  constructor
  · rintro ⟨⟨i, j⟩, hij, ⟨hu, hz⟩ | ⟨hu, hz⟩⟩
    · exact ⟨j, Or.inl (by rw [hu]; exact hij), hz⟩
    · exact ⟨i, Or.inr (by rw [hu]; exact hij), hz⟩
  · rintro ⟨z, h | h, hz⟩
    · exact ⟨_, h, Or.inl ⟨rfl, hz⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, hz⟩⟩

private def checkComplement (i : LocatingDominatingSetInstance) (T : List ℕ) : Bool :=
  let E := i.2.1
  decide (E.dedup = E) &&
    E.all (fun e => decide (e.1 < i.1) && decide (e.2 < i.1) &&
      !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ E)) &&
    decide (T.dedup = T) && !decide (T.length + i.2.2 < i.1) &&
    T.all (fun u => decide (u < i.1)) &&
    T.all fun u => T.all fun v => hasMark E T u v || hasMark E T v u

private theorem checkComplement_iff (n : ℕ) (E : List (ℕ × ℕ)) (d : ℕ) (T : List ℕ) :
    checkComplement (n, E, d) T = true ↔ WellFormed (n, E, d) ∧ T.Nodup ∧
      n ≤ T.length + d ∧ (∀ a ∈ T, a < n) ∧ Located E T := by
  simp only [checkComplement, WellFormed, Located, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true,
    List.dedup_eq_self, hasMark_iff, not_lt, and_assoc]

private theorem polyCheckComplement :
    PolyRaw (fun p : LocatingDominatingSetInstance × List ℕ => checkComplement p.1 p.2) := by
  simp only [checkComplement, hasMark]
  fun_prop

private theorem sound (i : LocatingDominatingSetInstance) (T : List ℕ)
    (hv : checkComplement i T = true) : WellFormed i ∧ LocatingDominatingSetFeasible i := by
  obtain ⟨n, E, d⟩ := i
  obtain ⟨hE, hnd, hd, hb, hl⟩ := (checkComplement_iff n E d T).mp hv
  let S := Finset.univ.filter fun a : Fin n => a.val ∉ T
  have ht : ∀ a : Fin n, a.val ∈ T ↔ a ∉ S := by simp [S]
  have himage : Sᶜ.image Fin.val = T.toFinset := by
    ext a
    simp only [Finset.mem_image, Finset.mem_compl, List.mem_toFinset, ← ht]
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz, fun ha => ⟨⟨a, hb a ha⟩, ha, rfl⟩⟩
  have hcard := congrArg Finset.card himage
  rw [Finset.card_image_of_injective _ Fin.val_injective,
    List.toFinset_card_of_nodup hnd] at hcard
  have hn := Finset.card_compl_add_card S
  rw [Fintype.card_fin] at hn
  exact ⟨hE, S, show S.card ≤ d by omega, (located_iff hE ht hb).mp hl⟩

/-- **LOCATING-DOMINATING SET belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem locatingDominatingSet_mem_NP :
    locatingDominatingSetDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ LocatingDominatingSetFeasible i)
    (polyCanonical_prod hc (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hc hc)) hc))
    (polyDecodable_prod hd (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hd hd)) hd))
    (polyCanonical_list hc) (polyDecodable_list hd) ?_ polyCheckComplement sound
    (Polynomial.X ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := LocatingDominatingSetInstance) x <;>
      simp [locatingDominatingSetDec, hx]
  · rintro ⟨n, E, d⟩ ⟨hw, S, hcard, hS⟩
    change Finset (Fin n) at S
    change S.card ≤ d at hcard
    let T := (Sᶜ.image Fin.val).toList
    have ht : ∀ a : Fin n, a.val ∈ T ↔ a ∉ S := by simp [T, Fin.val_inj]
    have hb : ∀ a ∈ T, a < n := by
      intro a ha
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp ha)
      exact z.isLt
    have hsum : T.length + S.card = n := by
      simp only [T, Finset.length_toList, Finset.card_image_of_injective _ Fin.val_injective,
        Finset.card_compl_add_card, Fintype.card_fin]
    have hl := (located_iff hw ht hb).mpr hS
    have hnd : T.Nodup := Finset.nodup_toList _
    refine ⟨T, (checkComplement_iff n E d T).mpr ⟨hw, hnd, by omega, hb, hl⟩, ?_⟩
    have hlen := length_of_located hl hnd
    have he := PolyRaw.length_le_encode_list E
    refine (list_nat_encode_length_le T n.size fun a ha => Nat.size_le_size (hb a ha).le).trans ?_
    rw [Polynomial.eval_pow, Polynomial.eval_X, pow_two]
    simp only [PolyRaw.encode_pair, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode]
    exact Nat.mul_le_mul (by omega) (by omega)

end MetaMathlibExt.Complexity.NPComplete.LocatingDominatingSet
