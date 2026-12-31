/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MaximumCompatibleBinaryCharactersDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MAXIMUM COMPATIBLE CHARACTER SET for binary characters belongs to NP

An instance is `(n, M, K)`: the number `n` of species, the columns `M₀, …, M_{m-1}` of the
character matrix, and the bound `K`. A certificate is a list `T` of column indices, the chosen
characters. The check `Check i T` asks that `n ≥ 2`, that every column has `n` entries, that `T`
has at least `K` distinct entries, that every entry of `T` is below `m`, and that for all
`t, u ∈ T` some pair of states occurs at no species in the columns `M_t` and `M_u`. The binary
numbers `n` and `K` are only compared, never enumerated.

* `sound`: an instance with a passing certificate is well formed, and the characters at the indices
  in `T` are at least `K` characters, no two of which show all four gametes.
* `complete`: a well-formed instance whose canonical encoding has `N` bits and which has such a set
  of characters has a passing certificate whose canonical encoding has at most `N (2 N + 1)` bits,
  the list of the indices of that set.
* `maximumCompatibleBinaryCharacters_mem_NP`: MAXIMUM COMPATIBLE CHARACTER SET for binary
  characters belongs to NP. The shared theorem `mem_NP_of_polyRaw` handles decoding.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumCompatibleBinaryCharacters

open MetaMathlibExt BitstringEncoding
open Cslib.Bioinformatics.Phylogenetics.Splits (FourGametes)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded instances -/

/-- Some pair of states occurs at no common position of the columns `u` and `v`. -/
private def Compatible (u v : List Bool) : Prop :=
  ∃ p ∈ [(false, false), (false, true), (true, false), (true, true)], p ∉ u.zip v

/-- The check of a list `T` of column indices against a decoded instance: the instance is well
formed, and `T` has at least as many distinct entries as the bound asks for, all of them indices of
columns that are pairwise compatible. -/
private def Check (i : MaximumCompatibleBinaryCharactersInstance) (T : List ℕ) : Prop :=
  WellFormed i ∧ i.2.2 ≤ T.dedup.length ∧ (∀ t ∈ T, t < i.2.1.length) ∧
    ∀ t ∈ T, ∀ u ∈ T, Compatible (i.2.1.getD t []) (i.2.1.getD u [])

private instance instDecidableCheck (i : MaximumCompatibleBinaryCharactersInstance) (T : List ℕ) :
    Decidable (Check i T) := by
  unfold Check WellFormed Compatible
  infer_instance

private theorem compatible_iff {n : ℕ} {u v : List Bool} (hu : u.length = n) (hv : v.length = n) :
    Compatible u v ↔ ¬ FourGametes (fun x : Fin n => u.getD x false) fun x => v.getD x false := by
  have h (b c : Bool) :
      (b, c) ∈ u.zip v ↔ ∃ x : Fin n, u.getD x false = b ∧ v.getD x false = c := by
    subst hu
    simp [List.mem_iff_getElem, Fin.exists_iff, hv]
  simp only [Compatible, FourGametes, ← h, Bool.forall_bool, not_and_or]
  simp [or_assoc]

/-- **Soundness.** An instance with a passing list of column indices is well formed and feasible. -/
private theorem sound {i : MaximumCompatibleBinaryCharactersInstance} {T : List ℕ}
    (h : Check i T) : WellFormed i ∧ MaximumCompatibleBinaryCharactersFeasible i := by
  obtain ⟨hw, hK, hT, hp⟩ := h
  refine ⟨hw, Finset.univ.filter fun j : Character i => (j : ℕ) ∈ T, ?_, fun j hj k hk => ?_⟩
  · rw [← List.card_toFinset] at hK
    exact hK.trans (Finset.card_le_card_of_surjOn Fin.val fun t ht =>
      have ht := List.mem_toFinset.mp ht
      ⟨⟨t, hT t ht⟩, by simpa using ht, rfl⟩)
  · have h := hp j (Finset.mem_filter.mp hj).2 k (Finset.mem_filter.mp hk).2
    rw [List.getD_eq_getElem _ _ j.isLt, List.getD_eq_getElem _ _ k.isLt] at h
    exact (compatible_iff (hw.2 _ (List.getElem_mem _)) (hw.2 _ (List.getElem_mem _))).mp h

/-- **Completeness.** A well-formed feasible instance whose canonical encoding has `N` bits has a
passing list of column indices whose canonical encoding has at most `N (2 N + 1)` bits. -/
private theorem complete {i : MaximumCompatibleBinaryCharactersInstance} (hw : WellFormed i)
    (hf : MaximumCompatibleBinaryCharactersFeasible i) :
    ∃ T, Check i T ∧ (bitEncode T).length ≤
      (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨S, hK, hS⟩ := hf
  have hm : i.2.1.length ≤ (bitEncode i).length :=
    (PolyRaw.length_le_encode_list _).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
  have hT {t : ℕ} (ht : t ∈ S.toList.map Fin.val) : ∃ j ∈ S, (j : ℕ) = t := by simpa using ht
  refine ⟨S.toList.map Fin.val, ⟨hw, ?_, fun t ht => ?_, fun t ht u hu => ?_⟩, ?_⟩
  · rwa [(S.nodup_toList.map Fin.val_injective).dedup, List.length_map, Finset.length_toList]
  · obtain ⟨j, -, rfl⟩ := hT ht
    exact j.isLt
  · obtain ⟨j, hj, rfl⟩ := hT ht
    obtain ⟨k, hk, rfl⟩ := hT hu
    rw [List.getD_eq_getElem _ _ j.isLt, List.getD_eq_getElem _ _ k.isLt]
    exact (compatible_iff (hw.2 _ (List.getElem_mem _)) (hw.2 _ (List.getElem_mem _))).mpr
      (hS j hj k hk)
  · refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun t ht => ?_).trans
      (Nat.mul_le_mul_right _ ?_)
    · obtain ⟨j, -, rfl⟩ := hT ht
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (j.isLt.le.trans hm)
    · simpa using (S.card_le_univ.trans_eq (Fintype.card_fin _)).trans hm

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le PolyRaw.zip in
private theorem polyCheck : PolyRaw fun q : MaximumCompatibleBinaryCharactersInstance × List ℕ =>
    decide (Check q.1 q.2) := by
  simp only [Check, WellFormed, Compatible, Bool.decide_and, decide_not, List.decide_forall_mem,
    List.decide_exists_mem]
  fun_prop

/-- **MAXIMUM COMPATIBLE CHARACTER SET for binary characters belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem maximumCompatibleBinaryCharacters_mem_NP :
    maximumCompatibleBinaryCharactersDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := MaximumCompatibleBinaryCharactersInstance)
    (polyCanonical_prod cn
      (polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_bool)) cn))
    (polyDecodable_prod dn
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool)) dn))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ MaximumCompatibleBinaryCharactersFeasible i) (fun x => ?_)
    polyCheck (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.X * (2 * Polynomial.X + 1)) fun i h => ?_
  · cases h : bitDecode (α := MaximumCompatibleBinaryCharactersInstance) x <;>
      simp [maximumCompatibleBinaryCharactersDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.MaximumCompatibleBinaryCharacters
