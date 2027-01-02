/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MatrixCoverDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MATRIX COVER belongs to NP

The decision problem `matrixCoverDec` belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MatrixCover

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check -/

-- A certificate `t` gives one sign per index, `0` for `+1` and `1` for `-1`. This is the sum of
-- the matrix entries whose two indices carry equal signs (`b = true`) or different signs
-- (`b = false`).
private abbrev entrySum (i : MatrixCoverInstance) (t : List ℕ) (b : Bool) : ℕ :=
  ∑ r ∈ Finset.range i.2.1.length, ∑ c ∈ Finset.range i.2.1.length,
    if decide (t.getD r 0 = t.getD c 0) = b then (i.2.1.getD r []).getD c 0 else 0

-- Check that the matrix has `n` rows of length `n` and that the certificate lists one sign `0` or
-- `1` per index. Two signs multiply to `+1` exactly when they are equal, so the quadratic form is
-- the difference of the two sums; compare it with `K.1 - K.2` in natural numbers.
private def check (i : MatrixCoverInstance) (t : List ℕ) : Bool :=
  decide ((i.2.1.length = i.1 ∧ ∀ row ∈ i.2.1, row.length = i.1) ∧
    t.length = i.1 ∧ (∀ s ∈ t, s < 2) ∧
    entrySum i t true + i.2.2.2 ≤ i.2.2.1 + entrySum i t false)

-- If the matrix has `n` rows and each entry of `t` at an index `j < n` is `0` with `f j = 1` or `1`
-- with `f j = -1`, then the two sums compare as the quadratic form of `f` and the bound do.
private theorem entrySum_le_iff {i : MatrixCoverInstance} {t : List ℕ} {f : ℕ → ℤ}
    (hA : i.2.1.length = i.1)
    (h : ∀ j < i.1, t.getD j 0 = 0 ∧ f j = 1 ∨ t.getD j 0 = 1 ∧ f j = -1) :
    entrySum i t true + i.2.2.2 ≤ i.2.2.1 + entrySum i t false ↔
      ∑ r ∈ Finset.range i.1, ∑ c ∈ Finset.range i.1,
        ((i.2.1.getD r []).getD c 0 : ℤ) * f r * f c ≤ (i.2.2.1 : ℤ) - i.2.2.2 := by
  have e : ∑ r ∈ Finset.range i.1, ∑ c ∈ Finset.range i.1,
      ((i.2.1.getD r []).getD c 0 : ℤ) * f r * f c = entrySum i t true - entrySum i t false := by
    simp only [entrySum, hA, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun c hc => ?_
    rcases h r (Finset.mem_range.mp hr) with ⟨hr, fr⟩ | ⟨hr, fr⟩ <;>
      rcases h c (Finset.mem_range.mp hc) with ⟨hc, fc⟩ | ⟨hc, fc⟩ <;>
      simp [-List.getD_eq_getElem?_getD, hr, hc, fr, fc]
  omega

-- An accepted certificate gives a well-formed instance with a sign function within the bound.
private theorem sound {i : MatrixCoverInstance} {t : List ℕ} (h : check i t = true) :
    WellFormed i ∧ MatrixCoverFeasible i := by
  obtain ⟨hw, ht, hs, hc⟩ := of_decide_eq_true h
  refine ⟨hw, fun j => if t.getD j 0 = 0 then 1 else -1, fun j _ => ite_eq_or_eq _ _ _,
    (entrySum_le_iff hw.1 fun j hj => ?_).mp hc⟩
  have := hs _ (List.getElem_mem (ht ▸ hj))
  rw [← List.getD_eq_getElem _ 0] at this
  split <;> omega

-- A well-formed instance with a sign function within the bound has an accepted certificate whose
-- encoding is at most three times as long as that of the instance.
private theorem complete {i : MatrixCoverInstance} (hw : WellFormed i)
    (hf : MatrixCoverFeasible i) :
    ∃ t : List ℕ, check i t = true ∧ (bitEncode t).length ≤ 3 * (bitEncode i).length := by
  obtain ⟨f, hf, hsum⟩ := hf
  let t := (List.range i.1).map fun j => if f j = 1 then 0 else 1
  have hs : ∀ s ∈ t, s < 2 := by
    intro s hs
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
    split <;> omega
  refine ⟨t, decide_eq_true ⟨hw, by simp [t], hs,
    (entrySum_le_iff hw.1 fun j hj => ?_).mpr hsum⟩, ?_⟩
  · rcases hf j hj with h | h <;> simp [t, hj, h]
  · have hn := PolyRaw.length_le_encode_list i.2.1
    have h₁ := PolyRaw.length_encode_fst_le i.2
    have h₂ := PolyRaw.length_encode_snd_le i
    have hb := PolyRaw.length_encode_list_le t 1 fun s h => by
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le.mpr (hs s h)
    rw [show t.length = i.2.1.length by simp [t, hw.1]] at hb
    omega

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

/-- **MATRIX COVER (with `≤ K`) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem matrixCover_mem_NP :
    matrixCoverDec ∈ Cslib.Complexity.NP := by
  have sum (n : ℕ) (f : ℕ → ℕ) : ∑ r ∈ Finset.range n, f r = ((List.range n).map f).sum := rfl
  have test : PolyRaw fun p : MatrixCoverInstance × List ℕ => check p.1 p.2 := by
    simp only [check, entrySum, sum, ↓List.decide_forall_mem, Bool.decide_and]
    fun_prop
  have hn := polyCanonical_nat
  have hn' := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MatrixCoverFeasible i)
    (polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list (polyCanonical_list hn))
      (polyCanonical_prod hn hn)))
    (polyDecodable_prod hn' (polyDecodable_prod (polyDecodable_list (polyDecodable_list hn'))
      (polyDecodable_prod hn' hn')))
    (polyCanonical_list hn) (polyDecodable_list hn') (fun x => ?_) test (fun _ _ => sound)
    (3 * Polynomial.X) ?_
  · unfold matrixCoverDec
    cases bitDecode (α := MatrixCoverInstance) x <;> simp
  · rintro i ⟨hw, hf⟩
    simpa using complete hw hf

end MetaMathlibExt.Complexity.NPComplete.MatrixCover
