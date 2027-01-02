/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KFacilityLocationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# K-FACILITY LOCATION belongs to NP

A certificate is a list `c` of natural numbers that names, for each vertex, a facility serving it.
The check `check i c` asks that the instance is well formed, that `c` has one entry per vertex and
at most `k` distinct entries, that `k ≤ |V|`, and that the profits `p(v, c_v)`, read as `0` when
`c_v ≥ |V|`, sum to at least `K`. The vertices listed in `c` form a set of at most `k` facilities,
and any set of `k` vertices containing it collects at least as much.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a set of
  `k` facilities of total profit at least `K`, and in a well-formed instance with such a set, naming
  a best facility of the set for each vertex gives a passing certificate with at most
  `n (2 n + 1)` bits, `n` the length of the encoding of the instance.
* `polyCheck`: the check is a raw polynomial-time map, as
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` asks.
* `size_decodeNat_le`, `size_entry_le`: the binary sizes of a decoded natural number and of the
  entries of a decoded matrix.
* `kFacilityLocation_mem_NP`: K-FACILITY LOCATION belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KFacilityLocation

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded instances -/

/-- The check of a certificate, a list with a facility for each vertex, against a decoded
instance. -/
private def check (i : KFacilityLocationInstance) (c : List ℕ) : Bool :=
  i.1.all (fun row => decide (row.length = i.1.length)) && decide (0 < i.2.2) &&
    decide (c.length = i.1.length) && decide (c.dedup.length ≤ i.2.1) &&
    decide (i.2.1 ≤ i.1.length) &&
    decide (i.2.2 ≤ ((i.1.zip c).map fun p => p.1.getD p.2 0).sum)

-- The total profit of a set of facilities, summed over the rows of the matrix.
private theorem sum_sup_profit (i : KFacilityLocationInstance) (F : Finset (Fin i.1.length)) :
    ∑ v : Fin i.1.length, F.sup (fun f => profit i v f) =
      (i.1.map fun row => F.sup fun f => row.getD f 0).sum := by
  rw [← Fin.sum_univ_fun_getElem]
  simp only [profit, List.getD_eq_getElem _ _ (Fin.isLt _)]

/-- **Soundness.** A certificate that passes the check gives a well-formed instance with a set of
`k` facilities whose total profit is at least `K`. -/
private theorem check_sound {i : KFacilityLocationInstance} {c : List ℕ} (h : check i c = true) :
    WellFormed i ∧ KFacilityLocationFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hw, hl⟩, hd⟩, hk⟩, hs⟩ := h
  -- The facilities that `c` names, grown to a set of exactly `k` facilities.
  have hS : (Finset.univ.filter fun f : Fin i.1.length => (f : ℕ) ∈ c).card ≤ i.2.1 := by
    refine (Finset.card_le_card_of_injOn Fin.val (fun f hf => ?_)
      Fin.val_injective.injOn).trans ((List.card_toFinset c).trans_le hd)
    exact List.mem_toFinset.2 (Finset.mem_filter.1 hf).2
  obtain ⟨F, hSF, hF⟩ := Finset.exists_superset_card_eq hS (by simpa using hk)
  refine ⟨hw, F, hF, ?_⟩
  rw [sum_sup_profit]
  refine (hs.trans (List.sum_le_sum (g := (fun row => F.sup fun f => row.getD f 0) ∘ Prod.fst)
    fun p hp => ?_)).trans_eq (by rw [← List.map_map, List.map_fst_zip hl.ge])
  obtain ⟨hr, hc⟩ := List.of_mem_zip (a := p.1) (b := p.2) hp
  by_cases h : p.2 < i.1.length
  · exact Finset.le_sup (f := fun f : Fin i.1.length => p.1.getD f 0)
      (hSF (Finset.mem_filter.2 ⟨Finset.mem_univ ⟨p.2, h⟩, hc⟩))
  · rw [List.getD_eq_default _ _ (by rw [hw.1 _ hr]; omega)]
    exact Nat.zero_le _

/-- **Completeness.** A well-formed instance with a set of `k` facilities whose total profit is
at least `K` has a certificate that passes the check, with at most `n (2 n + 1)` bits, `n` the
length of the encoding of the instance. -/
private theorem check_complete {i : KFacilityLocationInstance} (hw : WellFormed i)
    (hf : KFacilityLocationFeasible i) : ∃ c, check i c = true ∧
      (bitEncode c).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨F, hF, hs⟩ := hf
  rw [sum_sup_profit] at hs
  have hne : F.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact hw.2.ne' (by simpa using hs)
  -- A best facility of `F` for a vertex with profit row `row`.
  choose g hg hge using fun row : List ℕ => Finset.exists_mem_eq_sup F hne fun f => row.getD f 0
  refine ⟨i.1.map fun row => (g row : ℕ), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨hw, List.length_map _⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [← List.card_toFinset, ← hF, ← Finset.card_map Fin.valEmbedding]
      refine Finset.card_le_card fun f hf => ?_
      obtain ⟨row, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hf)
      exact Finset.mem_map_of_mem _ (hg row)
    · simpa [hF] using F.card_le_univ
    · simpa only [hge, ← List.map_prod_left_eq_zip, List.map_map, Function.comp_def] using hs
  · have hn : i.1.length ≤ (bitEncode i).length :=
      (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
    refine bounded_nat_list_encode_length_le _ _ (by simpa using hn) fun f hf => ?_
    obtain ⟨row, -, rfl⟩ := List.mem_map.1 hf
    exact (g row).isLt.trans_le hn

/-! ### Sizes of decoded numbers -/

-- The binary size of a decoded natural exceeds its payload by at most one bit. The membership
-- proof of CONJUNCTIVE BOOLEAN QUERY carries the same private glue.
theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-- Every entry of a decoded matrix has binary size at most one more than the matrix's raw
payload. -/
theorem size_entry_le {Rw : List Bool} {rows : List (List ℕ)}
    (hR : bitDecode Rw = some rows) {row : List ℕ} (hrow : row ∈ rows) {e : ℕ} (he : e ∈ row) :
    e.size ≤ Rw.length + 1 := by
  have hinner : ∀ (q : List Bool) (r : List ℕ), bitDecode q = some r →
      (r.map fun a => a.size - 1).sum ≤ q.length := fun q r hq =>
    sum_le_of_decode (fun a => a.size - 1) (fun p a hp => by
      have hs := size_decodeNat_le p
      rw [show decodeNat p = a from Option.some.inj hp] at hs
      omega) hq
  have houter := sum_le_of_decode (fun r : List ℕ => (r.map fun a => a.size - 1).sum) hinner hR
  have h₁ : e.size - 1 ≤ (row.map fun a => a.size - 1).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem he)
  have h₂ : (row.map fun a => a.size - 1).sum ≤
      (rows.map fun r : List ℕ => (r.map fun a => a.size - 1).sum).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hrow)
  omega

/-! ### Membership -/

attribute [local fun_prop] PolyRaw.le PolyRaw.zip PolyRaw.listSum in
private theorem polyCheck : PolyRaw fun z : KFacilityLocationInstance × List ℕ =>
    check z.1 z.2 := by
  unfold check
  fun_prop

/-- **K-FACILITY LOCATION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem kFacilityLocation_mem_NP :
    kFacilityLocationDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ KFacilityLocationFeasible i)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list cn)) (polyCanonical_prod cn cn))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list dn)) (polyDecodable_prod dn dn))
    (polyCanonical_list cn) (polyDecodable_list dn) (fun x => ?_) polyCheck
    (fun _ _ => check_sound) (Polynomial.X * (2 * Polynomial.X + 1)) fun i h => ?_
  · cases h : bitDecode (α := KFacilityLocationInstance) x <;> simp [kFacilityLocationDec, h]
  · simpa using check_complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.KFacilityLocation
