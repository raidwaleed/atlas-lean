/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CodeGenerationParallelAssignmentsTwoOperandsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Code generation for parallel assignments with at most two operands belongs to NP

The certificate gives the execution rank of each assignment and a list of at most `K` ranks
whose overwritten variables may be read later. To check that the ranks form a permutation, require
that every positive number among `n` and the listed ranks has a predecessor in the list. This forces
all `n` ranks to occur without generating a range from a binary integer. Each operand is checked
against the rank table: if its rank is strictly earlier, that rank must be on the saved list.

The verifier checks the decoded lists directly. For a well-formed, feasible instance with `n`
assignments, `complete` constructs an accepted certificate of encoded length at most `6 (n + 1)²`.
The operand lists ensure that `n` is at most the length of the instance encoding.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationParallelAssignmentsTwoOperands

open CodeGenerationParallelAssignments
  (CodeGenerationParallelAssignmentsInstance CodeGenerationParallelAssignmentsFeasible)
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Certificate := List ℕ × List ℕ

private abbrev HasPred (rs : List ℕ) (r : ℕ) : Prop :=
  r = 0 ∨ ∃ p ∈ rs, p + 1 = r

private abbrev Row (rs saved b : List ℕ) (r : ℕ) : Prop :=
  b.length ≤ 2 ∧ b.Nodup ∧ ∀ v ∈ b,
    v < rs.length ∧ (rs.getD v 0 < r → rs.getD v 0 ∈ saved)

private abbrev Valid (i : CodeGenerationParallelAssignmentsInstance) (c : Certificate) : Prop :=
  c.1.length = i.1 ∧ 0 < i.2.2 ∧ c.2.length ≤ i.2.2 ∧ HasPred c.1 i.1 ∧
  (∀ r ∈ c.1, r < c.1.length ∧ HasPred c.1 r) ∧ i.2.1.length = c.1.length ∧
  ∀ p ∈ i.2.1.zip c.1, Row c.1 c.2 p.1 p.2

/-- Downward closure from `n` forces a length-`n` rank table to be a bijection. -/
private theorem rankPerm {rs : List ℕ} {n : ℕ} (hlen : rs.length = n) (hn : HasPred rs n)
    (hr : ∀ r ∈ rs, r < rs.length ∧ HasPred rs r) :
    ∃ π : Equiv.Perm (Fin n), ∀ p, rs.getD (π p) 0 = p.val := by
  have hidx (v : Fin n) : v.val < rs.length := hlen.symm ▸ v.isLt
  let rank : Fin n → Fin n := fun v =>
    ⟨rs[v.val], (hr _ (List.getElem_mem (hidx v))).1.trans_eq hlen⟩
  have hall (k : ℕ) (hk : k ≤ n) : HasPred rs k := by
    induction hk using Nat.decreasingInduction with
    | self => exact hn
    | of_succ k _ ih =>
      obtain h | ⟨p, hp, he⟩ := ih
      · omega
      · exact (show p = k by omega) ▸ (hr p hp).2
  have hs : Function.Surjective rank := by
    intro p
    obtain h | ⟨k, hk, he⟩ := hall (p.val + 1) p.isLt
    · omega
    obtain ⟨v, hv, hvk⟩ := List.getElem_of_mem hk
    exact ⟨⟨v, hv.trans_eq hlen⟩, Fin.ext (hvk.trans (Nat.succ.inj he))⟩
  let e := Equiv.ofBijective rank ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  refine ⟨e.symm, fun p => ?_⟩
  rw [List.getD_eq_getElem _ _ (hidx _)]
  exact congrArg Fin.val (e.apply_symm_apply p)

private theorem sound {i : CodeGenerationParallelAssignmentsInstance} {c : Certificate}
    (h : Valid i c) : WellFormed i ∧ CodeGenerationParallelAssignmentsFeasible i := by
  obtain ⟨hlen, hK, hsave, hn, hr, hb, rows⟩ := h
  have atRow (j : Fin i.1) : Row c.1 c.2 (i.2.1.getD j []) (c.1.getD j 0) := by
    have hj : j.val < c.1.length := j.isLt.trans_eq hlen.symm
    have hz : j.val < (i.2.1.zip c.1).length := by simp [hb, hj]
    have hrow := rows _ (List.getElem_mem hz)
    rw [List.getElem_zip] at hrow
    rw [List.getD_eq_getElem _ _ (hj.trans_eq hb.symm), List.getD_eq_getElem _ _ hj]
    exact hrow
  have each (b) (hmem : b ∈ i.2.1) : b.length ≤ 2 ∧ b.Nodup ∧ ∀ v ∈ b, v < i.1 := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
    have hrow := atRow ⟨j, hj.trans_eq (hb.trans hlen)⟩
    rw [List.getD_eq_getElem _ _ hj] at hrow
    exact ⟨hrow.1, hrow.2.1, fun v hv => (hrow.2.2 v hv).1.trans_eq hlen⟩
  refine ⟨⟨⟨hb.trans hlen, fun b h => (each b h).2, hK⟩, fun b h => (each b h).1⟩, ?_⟩
  obtain ⟨π, hπ⟩ := rankPerm hlen hn hr
  refine ⟨π, ?_⟩
  rw [← Set.ncard_image_of_injective _ Fin.val_injective]
  refine le_trans (Set.ncard_le_ncard (t := ↑c.2.toFinset) ?_) ?_
  · rintro _ ⟨p, ⟨q, hpq, hread⟩, rfl⟩
    have hsaved := ((atRow (π q)).2.2 _ hread).2
    rw [hπ, hπ] at hsaved
    exact List.mem_toFinset.mpr (hsaved hpq)
  · rw [Set.ncard_coe_finset]
    exact c.2.toFinset_card_le.trans hsave

/-- Use the inverse permutation for ranks and save exactly the positions read later. -/
private theorem complete {i : CodeGenerationParallelAssignmentsInstance} (hw : WellFormed i)
    (hf : CodeGenerationParallelAssignmentsFeasible i) :
    ∃ c : Certificate, Valid i c ∧ (bitEncode c).length ≤ 6 * (i.1 + 1) ^ 2 := by
  classical
  obtain ⟨⟨hb, hsets, hK⟩, htwo⟩ := hw
  obtain ⟨π, hπ⟩ := hf
  let rs := List.ofFn fun v => (π.symm v).val
  let bad := {p : Fin i.1 | ∃ q, p < q ∧ (π p).val ∈ i.2.1.getD (π q) []}
  let saved := (bad.toFinset.toList.map Fin.val)
  have hlen : rs.length = i.1 := List.length_ofFn
  have hget (v : Fin i.1) : rs.getD v 0 = (π.symm v).val := by
    rw [List.getD_eq_getElem _ _ (v.isLt.trans_eq hlen.symm), List.getElem_ofFn]
  have hr (r) (h : r ∈ rs) : r < i.1 := by
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp h
    exact (π.symm v).isLt
  have hpred (r) (h : r ≤ i.1) : HasPred rs r := by
    cases r with
    | zero => exact Or.inl rfl
    | succ r =>
      refine Or.inr ⟨r, List.mem_ofFn.mpr ⟨π ⟨r, h⟩, ?_⟩, rfl⟩
      simp
  have hs : saved.length = bad.ncard := by simp [saved, Set.ncard_eq_toFinset_card']
  refine ⟨(rs, saved), ⟨hlen, hK, hs.trans_le hπ, hpred _ le_rfl,
    fun r h => ⟨(hr r h).trans_eq hlen.symm, hpred r (hr r h).le⟩,
    hb.trans hlen.symm, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    rw [List.getElem_zip]
    have hjb : j < i.2.1.length := (List.length_zip ▸ hj : j < min _ _).trans_le (min_le_left _ _)
    let a : Fin i.1 := ⟨j, hjb.trans_eq hb⟩
    have hm := List.getElem_mem hjb
    refine ⟨htwo _ hm, (hsets _ hm).1, fun v hv => ?_⟩
    let u : Fin i.1 := ⟨v, (hsets _ hm).2 v hv⟩
    refine ⟨u.isLt.trans_eq hlen.symm, ?_⟩
    change rs.getD u 0 < (List.ofFn fun w => (π.symm w).val)[j] → rs.getD u 0 ∈ saved
    rw [hget, List.getElem_ofFn]
    intro hlt
    refine List.mem_map.mpr ⟨π.symm u, Finset.mem_toList.mpr (Set.mem_toFinset.mpr ?_), rfl⟩
    refine ⟨π.symm a, hlt, ?_⟩
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, List.getD_eq_getElem _ _ hjb]
    exact hv
  · have h₁ := bounded_nat_list_encode_length_le rs i.1 hlen.le hr
    have h₂ := bounded_nat_list_encode_length_le saved i.1 (by
      rw [hs]; simpa using bad.ncard_le_card) (by
        intro r h
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
        exact p.isLt)
    change (delimit (bitEncode rs) ++ bitEncode saved).length ≤ _
    rw [List.length_append, length_delimit]
    nlinarith

attribute [local fun_prop] PolyRaw.le PolyRaw.zip in
private theorem polyValid :
    PolyRaw fun z : CodeGenerationParallelAssignmentsInstance × Certificate =>
      decide (Valid z.1 z.2) := by
  simp only [Valid, HasPred, Row, ← List.dedup_eq_self, Bool.decide_and, Bool.decide_or,
    List.decide_forall_mem, List.decide_exists_mem, decide_implies, dite_eq_ite]
  fun_prop

/-- **CODE GENERATION FOR PARALLEL ASSIGNMENTS with at most two operands belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem codeGenerationParallelAssignmentsTwoOperands_mem_NP :
    codeGenerationParallelAssignmentsTwoOperandsDec ∈ Cslib.Complexity.NP := by
  have hcan := polyCanonical_list polyCanonical_nat
  have hdec := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list hcan) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hdec) polyDecodable_nat))
    (polyCanonical_prod hcan hcan) (polyDecodable_prod hdec hdec)
    (P := fun i => WellFormed i ∧ CodeGenerationParallelAssignmentsFeasible i)
    ?_ polyValid (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.C 6 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := CodeGenerationParallelAssignmentsInstance) x <;>
      simp [codeGenerationParallelAssignmentsTwoOperandsDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨c, hc, hlen⟩ := complete hw hf
    refine ⟨c, decide_eq_true hc, hlen.trans ?_⟩
    have hn : i.1 ≤ (bitEncode i).length :=
      hw.1.1.symm.trans_le (decoded_middle_list_length_le (bitDecode_bitEncode i))
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    gcongr

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationParallelAssignmentsTwoOperands
