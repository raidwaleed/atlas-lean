/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeDimensionalStableMatchingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Fintype.EquivFin

/-!
# Three-dimensional stable matching belongs to NP

Two lists give the second and third partners of each first agent. The verifier checks
well-formedness, checks that both lists describe bijections and rules out blocking triples.
It enumerates agents using the number of rows in the first preference table, not the binary
agent count. These numbers agree on well-formed instances.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalStableMatching

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod)

private abbrev Row := List (ℕ × ℕ)
private abbrev Instance := ThreeDimensionalStableMatchingInstance
private abbrev Certificate := List ℕ × List ℕ

-- Test a ranking without constructing the product of two potentially large ranges.
private theorem isRanking_iff {n : ℕ} {r : Row} :
    IsRanking n r ↔ r.length = n * n ∧ r.Nodup ∧ ∀ p ∈ r, p.1 < n ∧ p.2 < n := by
  change r.Perm (List.range n ×ˢ List.range n) ↔ _
  constructor
  · intro hp
    refine ⟨by simpa [List.length_product] using hp.length_eq,
      hp.nodup_iff.mpr (List.nodup_range.product List.nodup_range), ?_⟩
    rintro ⟨a, b⟩ h
    simpa using hp.mem_iff.mp h
  · rintro ⟨hl, hd, hb⟩
    refine (List.subperm_of_subset hd ?_).perm_of_length_le (by simp [List.length_product, hl])
    rintro ⟨a, b⟩ hp
    simpa using hb _ hp

/-! ### Matching and stability -/

private def partnerOk (n : ℕ) (u f : List ℕ) : Prop :=
  f.length = n ∧ (∀ a ∈ u, f.getD a 0 < n) ∧
    ∀ a ∈ u, ∀ b ∈ u, f.getD a 0 = f.getD b 0 → a = b

private theorem partner_equiv {n : ℕ} {f : List ℕ} (h : partnerOk n (List.range n) f) :
    ∃ e : Fin n ≃ Fin n, ∀ a : Fin n, f.getD a 0 = e a := by
  simp only [partnerOk, List.mem_range] at h
  let g : Fin n → Fin n := fun a => ⟨f.getD a 0, h.2.1 _ a.isLt⟩
  have hi : Function.Injective g := fun a b he =>
    Fin.ext (h.2.2 a a.isLt b b.isLt (congrArg Fin.val he))
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi), fun _ => rfl⟩

private def partners {n : ℕ} (e : Fin n ≃ Fin n) : List ℕ := List.ofFn fun i => (e i).val

private theorem partners_get {n : ℕ} (e : Fin n ≃ Fin n) (a : Fin n) :
    (partners e).getD a 0 = e a := by
  simp [partners, List.getD_eq_getElem?_getD]

private theorem partners_ok {n : ℕ} (e : Fin n ≃ Fin n) :
    partnerOk n (List.range n) (partners e) := by
  simp only [partnerOk, List.mem_range]
  refine ⟨by simp [partners], fun a ha => ?_, fun a ha b hb he => ?_⟩
  · rw [partners_get e ⟨a, ha⟩]
    exact (e _).isLt
  · rw [partners_get e ⟨a, ha⟩, partners_get e ⟨b, hb⟩] at he
    exact congrArg Fin.val (e.injective (Fin.ext he))

-- Enumerating the families of the second and third agents avoids inverse lookups:
-- the candidate triple is (a, f[b], g[d]), not (a, b, d).
private def blocks (i : Instance) (f g : List ℕ) (a b d : ℕ) : Prop :=
  Prefers (i.2.1.getD a []) (f.getD b 0, g.getD d 0) (f.getD a 0, g.getD a 0) ∧
  Prefers (i.2.2.1.getD (f.getD b 0) []) (a, g.getD d 0) (b, g.getD b 0) ∧
  Prefers (i.2.2.2.getD (g.getD d 0) []) (a, f.getD b 0) (d, f.getD d 0)

private theorem blocks_iff {i : Instance} {f g : List ℕ} {μ ν : Fin i.1 ≃ Fin i.1}
    (hf : ∀ a : Fin i.1, f.getD a 0 = μ a) (hg : ∀ a : Fin i.1, g.getD a 0 = ν a)
    (a b d : Fin i.1) : blocks i f g a b d ↔ IsUnstableTriple i μ ν a (μ b) (ν d) := by
  simp only [blocks, hf, hg, IsUnstableTriple, Equiv.symm_apply_apply]

private def accepts (i : Instance) (w : Certificate) : Prop :=
  let u := List.range i.2.1.length
  WellFormed i ∧ partnerOk i.1 u w.1 ∧ partnerOk i.1 u w.2 ∧
    ∀ a ∈ u, ∀ b ∈ u, ∀ d ∈ u, ¬ blocks i w.1 w.2 a b d

private theorem sound {i : Instance} {w : Certificate} (h : accepts i w) :
    WellFormed i ∧ ThreeDimensionalStableMatchingFeasible i := by
  obtain ⟨hw, hf, hg, hs⟩ := h
  rw [hw.1] at hf hg hs
  obtain ⟨μ, hμ⟩ := partner_equiv hf
  obtain ⟨ν, hν⟩ := partner_equiv hg
  refine ⟨hw, μ, ν, fun a b d => ?_⟩
  obtain ⟨b, rfl⟩ := μ.surjective b
  obtain ⟨d, rfl⟩ := ν.surjective d
  exact fun ht => hs a (List.mem_range.mpr a.isLt) b (List.mem_range.mpr b.isLt)
    d (List.mem_range.mpr d.isLt) ((blocks_iff hμ hν a b d).mpr ht)

private theorem complete {i : Instance} (hw : WellFormed i) {μ ν : Fin i.1 ≃ Fin i.1}
    (hs : ∀ a b d : Fin i.1, ¬ IsUnstableTriple i μ ν a b d) :
    accepts i (partners μ, partners ν) := by
  simp only [accepts, hw.1]
  refine ⟨hw, partners_ok μ, partners_ok ν, fun a ha b hb d hd ht => ?_⟩
  exact hs _ _ _ ((blocks_iff (partners_get μ) (partners_get ν) ⟨a, List.mem_range.mp ha⟩
    ⟨b, List.mem_range.mp hb⟩ ⟨d, List.mem_range.mp hd⟩).mp ht)

/-! ### The polynomial-time verifier -/

open Classical in
private theorem polyAccepts :
    PolyRaw (fun q : Instance × Certificate => decide (accepts q.1 q.2)) := by
  simp only [accepts, WellFormed, isRanking_iff, ← List.dedup_eq_self, partnerOk, blocks, Prefers]
  simp only [Bool.decide_and, List.decide_forall_mem, decide_implies, dite_eq_ite, decide_not]
  fun_prop

private theorem short {i : Instance} (hw : WellFormed i) (μ ν : Fin i.1 ≃ Fin i.1) :
    (bitEncode (partners μ, partners ν)).length ≤
      3 * ((bitEncode i).length * (2 * (bitEncode i).length + 1)) + 1 := by
  have hn : i.1 ≤ (bitEncode i).length :=
    hw.1 ▸ decoded_middle_list_length_le (bitDecode_bitEncode i)
  have arrayBound (e : Fin i.1 ≃ Fin i.1) :=
    bounded_nat_list_encode_length_le (partners e) (bitEncode i).length
      (by simpa [partners] using hn) (fun a ha => by
        obtain ⟨j, -, rfl⟩ := List.mem_iff_getElem.mp ha
        simp only [partners, List.getElem_ofFn]
        exact (e _).isLt.trans_le hn)
  have hμ := arrayBound μ
  have hν := arrayBound ν
  simp only [length_bitEncode_prod (partners μ, partners ν)]
  omega

/-- **THREE-DIMENSIONAL STABLE MATCHING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem threeDimensionalStableMatching_mem_NP :
    threeDimensionalStableMatchingDec ∈ Cslib.Complexity.NP := by
  classical
  let z : Polynomial ℕ := Polynomial.X
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ct := polyCanonical_list (polyCanonical_list (polyCanonical_prod cn cn))
  have dt := polyDecodable_list (polyDecodable_list (polyDecodable_prod dn dn))
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ ThreeDimensionalStableMatchingFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod ct (polyCanonical_prod ct ct)))
    (polyDecodable_prod dn (polyDecodable_prod dt (polyDecodable_prod dt dt)))
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list cn))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list dn))
    (fun x => ?_) polyAccepts (fun _ _ h => sound (of_decide_eq_true h))
    (3 * (z * (2 * z + 1)) + 1) ?_
  · cases hx : bitDecode (α := Instance) x <;> simp [threeDimensionalStableMatchingDec, hx]
  · rintro i ⟨hw, μ, ν, hs⟩
    exact ⟨(partners μ, partners ν), decide_eq_true (complete hw hs),
      by simpa [z] using short hw μ ν⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalStableMatching
