/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumSnpRemovalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Fintype.Fin

/-!
# Minimum SNP removal belongs to NP

The verifier checks that every row has the declared width and all entries lie in `{0, 1, 2}`.
A certificate marks at most `K` columns for removal and assigns one of two colors to each row.
Rows of the same color must not record opposite alleles in any retained column. With no rows,
both bit lists may be empty, regardless of the binary-encoded width.

## References

* [G. Lancia, V. Bafna, S. Istrail, R. Lippert and R. Schwartz, *SNPs Problems, Complexity,
  and Algorithms* (§1.3)][lancia2001snps] (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSnpRemoval

open MinimumErrorCorrection (MinimumErrorCorrectionInstance)
open MinimumFragmentRemoval (ConflictAt fragmentConflictGraph)
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

private def rowIndex (i : MinimumErrorCorrectionInstance) (C : Finset (Fin i.1)) :
    Fin i.2.1.length ≃ Fin (removeColumns i C).2.1.length :=
  finCongr (by simp [removeColumns])

private theorem maskedEntry (i : MinimumErrorCorrectionInstance) (C : Finset (Fin i.1))
    (r : Fin i.2.1.length) (k : Fin i.1) :
    ((removeColumns i C).2.1.get (rowIndex i C r)).getD k 2 =
      if k ∈ C then 2 else (i.2.1.get r).getD k 2 := by
  have hmem : k.val ∈ C.map Fin.valEmbedding ↔ k ∈ C := by
    simp [Finset.mem_map, Fin.val_inj]
  simp only [removeColumns, List.get_eq_getElem, List.getElem_map]
  change (i.2.1[r.val].mapIdx fun j x => if j ∈ C.map Fin.valEmbedding then 2 else x).getD k 2 = _
  by_cases h : k.val < i.2.1[r.val].length
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_mapIdx,
      List.getD_eq_getElem _ _ h, if_congr hmem rfl rfl]
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt h),
      List.getD_eq_default _ _ (Nat.le_of_not_lt h), ite_self]

private theorem adj_iff {i : MinimumErrorCorrectionInstance} {C : Finset (Fin i.1)}
    {a b : Fin i.2.1.length} :
    (fragmentConflictGraph (removeColumns i C)).Adj (rowIndex i C a) (rowIndex i C b) ↔
      ∃ k : Fin i.1, k ∉ C ∧ ConflictAt (i.2.1.get a) (i.2.1.get b) k := by
  let row := fun r => (removeColumns i C).2.1.get (rowIndex i C r)
  have cell (u v : Fin i.2.1.length) (k : Fin i.1) :
      ConflictAt (row u) (row v) k ↔ k ∉ C ∧ ConflictAt (i.2.1.get u) (i.2.1.get v) k := by
    unfold row ConflictAt
    rw [maskedEntry, maskedEntry]
    by_cases h : k ∈ C <;> simp [h]
  change (_ ≠ _ ∧ ((∃ k : Fin i.1, ConflictAt (row a) (row b) k) ∨
    ∃ k : Fin i.1, ConflictAt (row b) (row a) k)) ↔ _
  simp only [cell]
  constructor
  · rintro ⟨-, h | ⟨k, hk, h⟩⟩
    · exact h
    · exact ⟨k, hk, by unfold ConflictAt at *; tauto⟩
  · intro h
    refine ⟨(rowIndex i C).injective.ne ?_, Or.inl h⟩
    rintro rfl
    obtain ⟨k, -, hc⟩ := h
    unfold ConflictAt at hc
    omega

private theorem bipartite_iff {i : MinimumErrorCorrectionInstance} {C : Finset (Fin i.1)} :
    (fragmentConflictGraph (removeColumns i C)).IsBipartite ↔
      ∃ side : Fin i.2.1.length → Bool, ∀ a b, side a = side b → ∀ k : Fin i.1, k ∉ C →
        ¬ConflictAt (i.2.1.get a) (i.2.1.get b) k := by
  constructor
  · rintro ⟨color⟩
    refine ⟨fun r => finTwoEquiv (color (rowIndex i C r)), fun a b he k hk h => ?_⟩
    exact color.valid ((@adj_iff i C a b).mpr ⟨k, hk, h⟩) (finTwoEquiv.injective he)
  · rintro ⟨side, hs⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => finTwoEquiv.symm (side ((rowIndex i C).symm v))) ?_⟩
    intro u v huv he
    obtain ⟨a, rfl⟩ := (rowIndex i C).surjective u
    obtain ⟨b, rfl⟩ := (rowIndex i C).surjective v
    obtain ⟨k, hk, hc⟩ := (@adj_iff i C a b).mp huv
    exact hs a b (by simpa using finTwoEquiv.symm.injective he) k hk hc

private abbrev Cert := List Bool × List Bool

private def validRows (i : MinimumErrorCorrectionInstance) : Bool :=
  i.2.1.all fun r => decide (r.length = i.1) && r.all fun x => decide (x < 3)

private def cellOK (p : Bool × ℕ × ℕ) : Bool :=
  p.1 || !((decide (p.2.1 = 0) && decide (p.2.2 = 1)) ||
    (decide (p.2.1 = 1) && decide (p.2.2 = 0)))

private def consistent (mask : List Bool) (colored : List (List ℕ × Bool)) : Bool :=
  colored.all fun a => colored.all fun b =>
    (a.2 != b.2) || (mask.zip (a.1.zip b.1)).all cellOK

private def check (p : MinimumErrorCorrectionInstance × Cert) : Bool :=
  let i := p.1
  let (mask, side) := p.2
  validRows i && (decide (i.2.1.length = 0) ||
    (decide (mask.length = i.1) && decide (side.length = i.2.1.length) &&
      !decide (i.2.2 < mask.count true) && consistent mask (i.2.1.zip side)))

private theorem validRows_iff {i : MinimumErrorCorrectionInstance} :
    validRows i = true ↔ WellFormed i := by
  simp [validRows, WellFormed, MinimumFragmentRemoval.WellFormed,
    MinimumErrorCorrection.WellFormed, Nat.lt_succ_iff]

private theorem zip_entries {m : ℕ} {r s : List ℕ} (mask : Fin m → Bool)
    (hr : r.length = m) (hs : s.length = m) :
    (List.ofFn mask).zip (r.zip s) = List.ofFn (fun j => (mask j, r.getD j 2, s.getD j 2)) := by
  apply List.ext_getElem (by simp [hr, hs])
  intro j hj hj'
  simp [hr, hs]

private theorem consistent_iff {i : MinimumErrorCorrectionInstance} (hw : WellFormed i)
    {mask : Fin i.1 → Bool} {side : Fin i.2.1.length → Bool} :
    consistent (List.ofFn mask) (i.2.1.zip (List.ofFn side)) = true ↔
      ∀ a b, side a = side b → ∀ k : Fin i.1, mask k = false →
        ¬ConflictAt (i.2.1.get a) (i.2.1.get b) k := by
  have hrows : i.2.1.zip (List.ofFn side) = List.ofFn (fun j => (i.2.1.get j, side j)) := by
    exact List.ext_getElem (by simp) (by intros; simp)
  simp only [consistent, hrows, List.all_eq_true, List.forall_mem_ofFn_iff, Bool.or_eq_true,
    bne_iff_ne]
  refine forall_congr' fun a => forall_congr' fun b => ?_
  rw [zip_entries mask (hw _ (List.get_mem _ _)).1 (hw _ (List.get_mem _ _)).1,
    List.forall_mem_ofFn_iff]
  by_cases h : side a = side b
  · simp only [h, ne_self_iff_false, false_or, true_implies]
    refine forall_congr' fun k => ?_
    cases mask k <;> simp [cellOK, ConflictAt, imp_iff_not_or]
  · simp [h]

private theorem sound (i : MinimumErrorCorrectionInstance) (mask side : List Bool)
    (h : check (i, mask, side) = true) : WellFormed i ∧ MinimumSnpRemovalFeasible i := by
  simp only [check, Bool.and_eq_true, validRows_iff, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h
  obtain ⟨hw, he | ⟨⟨⟨hm, hs⟩, hk⟩, hc⟩⟩ := h
  · refine ⟨hw, ∅, by simp, (@bipartite_iff i ∅).mpr ⟨fun _ => false, ?_⟩⟩
    intro a
    exact False.elim (by have ha := a.isLt; omega)
  · obtain ⟨m, rfl⟩ : ∃ m : Fin i.1 → Bool, List.ofFn m = mask := by
      rw [← hm]
      exact ⟨mask.get, List.ofFn_get mask⟩
    obtain ⟨s, rfl⟩ : ∃ s : Fin i.2.1.length → Bool, List.ofFn s = side := by
      rw [← hs]
      exact ⟨side.get, List.ofFn_get side⟩
    let C := Finset.univ.filter (fun k => m k = true)
    refine ⟨hw, C, (List.count_ofFn m true) ▸ hk, (@bipartite_iff i C).mpr ⟨s, ?_⟩⟩
    intro a b hab k hkeep
    exact (consistent_iff hw (mask := m) (side := s)).mp hc a b hab k (by simpa [C] using hkeep)

private theorem encode_cert_length (m s : List Bool) :
    (bitEncode (m, s)).length = 6 * m.length + 1 + 3 * s.length := by
  rw [PolyRaw.encode_pair, List.length_append, length_delimit, length_bitEncode_bits,
    length_bitEncode_bits]
  omega

private theorem complete {i : MinimumErrorCorrectionInstance} {x : List Bool}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : MinimumSnpRemovalFeasible i) :
    ∃ c : Cert, (bitEncode c).length ≤ 9 * x.length + 1 ∧ check (i, c) = true := by
  by_cases he : i.2.1 = []
  · exact ⟨([], []), by simp [encode_cert_length], by simp [check, validRows_iff.mpr hw, he]⟩
  obtain ⟨C, hk, hb⟩ := hf
  obtain ⟨side, hs⟩ := (@bipartite_iff i C).mp hb
  let mask := fun k => decide (k ∈ C)
  refine ⟨(List.ofFn mask, List.ofFn side), ?_, ?_⟩
  · obtain ⟨a, b, rfl, -, ht⟩ := decoded_pair_parts hx
    obtain ⟨u, v, rfl, hu, -⟩ := decoded_pair_parts ht
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ he
    have hsum := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hu
    have hwidth : i.1 ≤ u.length :=
      (hw r hr).1.symm.le.trans ((List.le_sum_of_mem (List.mem_map_of_mem hr)).trans hsum)
    have hn : i.2.1.length ≤ u.length := decoded_list_length_le hu
    calc
      _ = 6 * i.1 + 1 + 3 * i.2.1.length := by simp [encode_cert_length]
      _ ≤ 9 * u.length + 1 := by omega
      _ ≤ _ := by simp only [List.length_append, length_delimit]; omega
  · have hc : (List.ofFn mask).count true = C.card := by
      simp [List.count_ofFn, mask]
    have hcons := (consistent_iff hw (mask := mask) (side := side)).mpr (by simpa [mask] using hs)
    simp [check, validRows_iff.mpr hw, hc, hk, hcons]

private theorem polyFilter {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun x : α × β => p x.1 x.2)) : PolyRaw (fun a => (l a).filter (p a)) := by
  refine (PolyRaw.listFlatMap (f := fun a b => if p a b then [b] else []) hl
    (hp.ite (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons b bs ih => cases h : p a b <;> simp [h, ih]

private theorem polyAll {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun x : α × β => p x.1 x.2)) : PolyRaw (fun a => (l a).all (p a)) := by
  have hf := polyFilter (p := fun a b => !p a b) hl (PolyRaw.boolOp (fun b _ => !b) hp hp)
  refine (((hf.comp PolyRaw.length).pair (PolyRaw.const 0)).comp PolyRaw.natEq).congr fun a => ?_
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_true, List.filter_eq_nil_iff]

private theorem polyValidRows : PolyRaw validRows := by
  refine polyAll (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.boolOp Bool.and ?_ ?_)
  · exact ((PolyRaw.snd.comp PolyRaw.length).pair (PolyRaw.fst.comp PolyRaw.fst)).comp PolyRaw.natEq
  · exact polyAll PolyRaw.snd ((PolyRaw.snd.pair (PolyRaw.const 3)).comp PolyRaw.natLt)

private theorem polyCellOK : PolyRaw cellOK := by
  let eqAt {α : Type} [BitstringEncoding α] {f : α → ℕ} (hf : PolyRaw f) (n : ℕ) :=
    (hf.pair (PolyRaw.const n)).comp PolyRaw.natEq
  have hl : PolyRaw (fun p : Bool × ℕ × ℕ => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hr : PolyRaw (fun p : Bool × ℕ × ℕ => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have hab := PolyRaw.boolOp Bool.and (eqAt hl 0) (eqAt hr 1)
  have hba := PolyRaw.boolOp Bool.and (eqAt hl 1) (eqAt hr 0)
  exact PolyRaw.boolOp (fun d c => d || !c) PolyRaw.fst (PolyRaw.boolOp Bool.or hab hba)

private theorem polyConsistent :
    PolyRaw (fun p : List Bool × List (List ℕ × Bool) => consistent p.1 p.2) := by
  let Row := List ℕ × Bool
  let Ctx := ((List Bool × List Row) × Row) × Row
  -- Each nested `all` adds its current row to the context.
  have left : PolyRaw (fun p : Ctx => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have right : PolyRaw (fun p : Ctx => p.2) := PolyRaw.snd
  have mask : PolyRaw (fun p : Ctx => p.1.1.1) := (PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.fst
  have entries := ((left.comp PolyRaw.fst).pair (right.comp PolyRaw.fst)).comp PolyRaw.zip
  have cells := (mask.pair entries).comp PolyRaw.zip
  have different := PolyRaw.boolOp (fun a b => a != b)
    (left.comp PolyRaw.snd) (right.comp PolyRaw.snd)
  exact polyAll PolyRaw.snd (polyAll (PolyRaw.fst.comp PolyRaw.snd)
    (PolyRaw.boolOp Bool.or different (polyAll cells (PolyRaw.snd.comp polyCellOK))))

private theorem polyCount : PolyRaw (fun l : List Bool => l.count true) := by
  have hf := polyFilter (l := fun l : List Bool => l) (p := fun _ b => b) PolyRaw.id PolyRaw.snd
  exact (hf.comp PolyRaw.length).congr fun l => by simp [List.count_eq_length_filter]

private theorem polyCheck : PolyRaw check := by
  let Input := MinimumErrorCorrectionInstance × Cert
  have hm : PolyRaw (fun p : Input => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have hr : PolyRaw (fun p : Input => p.1.2.1) := (PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.fst
  have hk : PolyRaw (fun p : Input => p.1.2.2) := (PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.snd
  have hd : PolyRaw (fun p : Input => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hs : PolyRaw (fun p : Input => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have hn := hr.comp PolyRaw.length
  have he := (hn.pair (PolyRaw.const 0)).comp PolyRaw.natEq
  have hwidth := ((hd.comp PolyRaw.length).pair hm).comp PolyRaw.natEq
  have hheight := ((hs.comp PolyRaw.length).pair hn).comp PolyRaw.natEq
  have hover := (hk.pair (hd.comp polyCount)).comp PolyRaw.natLt
  have hpairs := (hd.pair ((hr.pair hs).comp PolyRaw.zip)).comp polyConsistent
  exact PolyRaw.boolOp Bool.and (PolyRaw.fst.comp polyValidRows) (PolyRaw.boolOp Bool.or he
    (PolyRaw.boolOp Bool.and (PolyRaw.boolOp (fun b over => b && !over)
      (PolyRaw.boolOp Bool.and hwidth hheight) hover) hpairs))

private def verify (z : List Bool × List Bool) : Bool :=
  match bitDecode (α := MinimumErrorCorrectionInstance) z.1, bitDecode (α := Cert) z.2 with
  | some i, some c => check (i, c)
  | _, _ => false

private theorem polyVerify : IsPolyTime verify := by
  have hcn := polyCanonical_nat
  have hcb := polyCanonical_list polyCanonical_bool
  have hci := polyCanonical_prod hcn (polyCanonical_prod (polyCanonical_list
    (polyCanonical_list hcn)) hcn)
  have hdn := polyDecodable_nat
  have hdb := polyDecodable_list polyDecodable_bool
  have hdi := polyDecodable_prod hdn (polyDecodable_prod (polyDecodable_list
    (polyDecodable_list hdn)) hdn)
  have h := PolyRaw.decodeElim (polyCanonical_prod hci (polyCanonical_prod hcb hcb))
    (polyDecodable_prod hdi (polyDecodable_prod hdb hdb)) polyCheck false
  have hpack : PolyRaw (fun z : List Bool × List Bool => delimit z.1 ++ z.2) :=
    PolyRaw.append (PolyRaw.fst.comp (PolyRaw.of_bits StreamScan.polyDelimit)) PolyRaw.snd
  convert hpack.isPolyTime.comp h using 1
  funext ⟨x, w⟩
  change verify (x, w) = (bitDecode (α := MinimumErrorCorrectionInstance × Cert)
    (delimit x ++ w)).elim false check
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  cases hx : bitDecode (α := MinimumErrorCorrectionInstance) x <;>
    cases hw : bitDecode (α := Cert) w <;> simp [verify, hx, hw]

/-- **MINIMUM SNP REMOVAL belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem minimumSnpRemoval_mem_NP :
    minimumSnpRemovalDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 9 * Polynomial.X + Polynomial.C 1, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumErrorCorrectionInstance) x with
  | none => simp [minimumSnpRemovalDec, verify, hx]
  | some i =>
    simp only [minimumSnpRemovalDec, hx, decide_eq_true_eq, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hlen, hc⟩ := complete hx hw hf
      exact ⟨bitEncode c, hlen, by simpa [verify, hx] using hc⟩
    · rintro ⟨w, -, hv⟩
      cases hc : bitDecode (α := Cert) w with
      | none => simp [verify, hx, hc] at hv
      | some c => exact sound i c.1 c.2 (by simpa [verify, hx, hc] using hv)

end MetaMathlibExt.Complexity.NPComplete.MinimumSnpRemoval
