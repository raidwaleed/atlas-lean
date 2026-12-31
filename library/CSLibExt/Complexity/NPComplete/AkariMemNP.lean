/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.Akari.Frames
public import CSLibExt.Complexity.NPComplete.AkariDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.ProdSigma

/-!
# Akari belongs to NP

A certificate gives a list of indices and a list of bulb positions. The verifier checks that
the indices include zero and the successor of each listed index below either board dimension.
This lets it scan the board and each line of sight using only the listed indices. It counts
distinct neighbouring bulbs at numbered walls, even if the list repeats positions.

The language accepts precisely the strings that decode to well-formed feasible boards.
We apply `mem_NP_of_polyRaw` with polynomial-time decodability tests and canonicalization for
boards and certificates. The decoded check is raw polynomial-time, accepts only well-formed
feasible boards, and has a polynomially short accepted witness for every such board.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Akari

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The certificate and its check -/

private abbrev Bulbs := List (ℕ × ℕ)

private def neighbours (l : Bulbs) (r c : ℕ) : ℕ :=
  (l.dedup.filter fun b => (b.1 == r + 1 && b.2 == c) || (b.1 + 1 == r && b.2 == c) ||
    (b.1 == r && b.2 == c + 1) || (b.1 == r && b.2 + 1 == c)).length

private abbrev Certificate := List ℕ × Bulbs

private abbrev firstRow (i : AkariInstance) := i.getD 0 []

private abbrev cell (i : AkariInstance) (r c : ℕ) := (i.getD r []).getD c 1

private def Covers (i : AkariInstance) (js : List ℕ) : Prop :=
  (∃ z ∈ js, z = 0) ∧ ∀ j ∈ js, j < i.length ∨ j < (firstRow i).length → ∃ k ∈ js, j + 1 = k

private def Sees (i : AkariInstance) (js : List ℕ) (b : ℕ × ℕ) (r c : ℕ) : Prop :=
  (b.1 = r ∧ ∀ k ∈ js, (min b.2 c < k ∧ k < max b.2 c) → cell i r k = 0) ∨
  (b.2 = c ∧ ∀ k ∈ js, (min b.1 r < k ∧ k < max b.1 r) → cell i k c = 0)

private def Placed (i : AkariInstance) (l : Bulbs) : Prop :=
  ∀ b ∈ l, b.1 < i.length ∧ b.2 < (firstRow i).length ∧ cell i b.1 b.2 = 0

private def Passes (i : AkariInstance) (js : List ℕ) (l : Bulbs) : Prop :=
  WellFormed i ∧ Covers i js ∧ Placed i l ∧
  (∀ b ∈ l, ∀ d ∈ l, b ≠ d → ¬Sees i js b d.1 d.2) ∧
  ∀ r ∈ js, ∀ c ∈ js, r < i.length → c < (firstRow i).length →
    (cell i r c = 0 → ∃ b ∈ l, Sees i js b r c) ∧
    (2 ≤ cell i r c → 2 + neighbours l r c = cell i r c)

attribute [local fun_prop] PolyRaw.le

open Classical in
private theorem poly_passes :
    PolyRaw (fun z : AkariInstance × Certificate => decide (Passes z.1 z.2.1 z.2.2)) := by
  -- Rewrite implications only under `decide`, keeping bounded quantifiers intact.
  have impl (p q : Prop) [Decidable (p → q)] [Decidable p] [Decidable q] :
      decide (p → q) = (!decide p || decide q) := by simp [imp_iff_not_or]
  simp only [Passes, WellFormed, Covers, Placed, Sees, firstRow, cell, neighbours,
    min_lt_iff, lt_max_iff, ne_eq, Bool.beq_eq_decide_eq]
  simp only [List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, Bool.decide_or, impl]
  fun_prop

/-! ### Soundness and completeness -/

variable {i : AkariInstance} {js : List ℕ} {l : Bulbs}

private theorem Covers.mem (h : Covers i js) {j : ℕ}
    (hj : j < i.length ∨ j < (firstRow i).length) : j ∈ js := by
  induction j with
  | zero => simpa using h.1
  | succ n ih =>
    have hn : n < i.length ∨ n < (firstRow i).length := by omega
    obtain ⟨k, hk, he⟩ := h.2 n (ih hn) hn
    exact he.symm ▸ hk

-- Between two legal endpoints every possible blocker has an index in the certificate.
private theorem sees_iff (h : Covers i js) {b : ℕ × ℕ} {r c : ℕ}
    (hb : b.1 < i.length) (hb' : b.2 < (firstRow i).length)
    (hr : r < i.length) (hc : c < (firstRow i).length) :
    Sees i js b r c ↔ Illuminates i b.1 b.2 r c := by
  unfold Sees Illuminates
  refine or_congr (and_congr_right fun _ => ?_) (and_congr_right fun _ => ?_)
  · exact ⟨fun H k hk => H k (h.mem (.inr (by omega))) hk, fun H k _ => H k⟩
  · exact ⟨fun H k hk => H k (h.mem (.inl (by omega))) hk, fun H k _ => H k⟩

private theorem sound (hp : Passes i js l) : WellFormed i ∧ AkariFeasible i := by
  obtain ⟨hw, h, placed, separate, cells⟩ := hp
  refine ⟨hw, l.dedup, List.nodup_dedup _, ?_, ?_, ?_, ?_⟩
  · exact fun b hb => placed b (List.mem_dedup.mp hb)
  · intro r hr c hc he
    obtain ⟨b, hb, hl⟩ := (cells r (h.mem (.inl hr)) c (h.mem (.inr hc)) hr hc).1 he
    obtain ⟨hr', hc', -⟩ := placed b hb
    exact ⟨b, List.mem_dedup.mpr hb, (sees_iff h hr' hc' hr hc).mp hl⟩
  · intro b hb d hd hne hl
    rw [List.mem_dedup] at hb hd
    obtain ⟨hr, hc, -⟩ := placed b hb
    obtain ⟨hr', hc', -⟩ := placed d hd
    exact separate b hb d hd hne ((sees_iff h hr hc hr' hc').mpr hl)
  · intro r hr c hc he
    change neighbours l r c = cell i r c - 2
    rw [← (cells r (h.mem (.inl hr)) c (h.mem (.inr hc)) hr hc).2 he, Nat.add_sub_cancel_left]

private theorem complete (hw : WellFormed i) (hf : AkariFeasible i)
    {n : ℕ} (hm : i.length ≤ n) (hw' : (firstRow i).length ≤ n) :
    ∃ l, l.Nodup ∧ Passes i (List.range (n + 1)) l := by
  obtain ⟨l, hn, hp, lit, sep, walls⟩ := hf
  have h : Covers i (List.range (n + 1)) := by
    refine ⟨⟨0, by simp, rfl⟩, fun j _ hj => ⟨j + 1, List.mem_range.mpr (by omega), rfl⟩⟩
  refine ⟨l, hn, hw, h, hp, ?_, ?_⟩
  · intro b hb d hd hne hs
    obtain ⟨hr, hc, -⟩ := hp b hb
    obtain ⟨hr', hc', -⟩ := hp d hd
    exact sep b hb d hd hne ((sees_iff h hr hc hr' hc').mp hs)
  · intro r _ c _ hr hc
    constructor
    · intro he
      obtain ⟨b, hb, hl⟩ := lit r hr c hc he
      obtain ⟨hr', hc', -⟩ := hp b hb
      exact ⟨b, hb, (sees_iff h hr' hc' hr hc).mpr hl⟩
    · intro he
      rw [neighbours, hn.dedup, walls r hr c hc he]
      exact Nat.add_sub_of_le he

/-! ### Size of the witness constructed for completeness -/

private theorem short {n : ℕ} (hm : i.length ≤ n) (hw : (firstRow i).length ≤ n)
    (hn : l.Nodup) (hp : Placed i l) :
    (bitEncode (List.range (n + 1), l)).length ≤ 12 * (n + 1) ^ 3 := by
  have bounds (b) (hb : b ∈ l) : b.1 < n ∧ b.2 < n :=
    ⟨(hp b hb).1.trans_le hm, (hp b hb).2.1.trans_le hw⟩
  have sub : l ⊆ List.range n ×ˢ List.range n := by
    rintro ⟨r, c⟩ hb
    simpa using bounds (r, c) hb
  have hl : l.length ≤ n * n := by
    simpa [List.length_product] using (hn.subperm sub).length_le
  have code (b) (hb : b ∈ l) : (bitEncode b).length ≤ 3 * n + 1 := by
    obtain ⟨hr, hc⟩ := bounds b hb
    have h₁ := Nat.size_le.mpr (hr.trans Nat.lt_two_pow_self)
    have h₂ := Nat.size_le.mpr (hc.trans Nat.lt_two_pow_self)
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hb := (PolyRaw.length_encode_list_le l _ code).trans (Nat.mul_le_mul_right _ hl)
  have hj := bounded_nat_list_encode_length_le (List.range (n + 1)) (n + 1) (by simp)
    (fun _ h => List.mem_range.mp h)
  rw [PolyRaw.length_encode_prod]
  nlinarith

/-- **AKARI (LIGHT UP) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem akari_mem_NP :
    akariDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ AkariFeasible i)
    (polyCanonical_list (polyCanonical_list polyCanonical_nat))
    (polyDecodable_list (polyDecodable_list polyDecodable_nat))
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    ?_ poly_passes (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.C 12 * (Polynomial.X + 1) ^ 3) ?_
  · intro x
    cases hx : bitDecode (α := AkariInstance) x <;> simp [akariDec, hx]
  · rintro i ⟨hw, hf⟩
    have hm := PolyRaw.length_le_encode_list i
    have hc : (firstRow i).length ≤ (bitEncode i).length :=
      (PolyRaw.length_le_encode_list _).trans (PolyRaw.length_encode_getD_le i 0 [])
    obtain ⟨l, hn, hp⟩ := complete hw hf hm hc
    refine ⟨(List.range ((bitEncode i).length + 1), l), decide_eq_true hp, ?_⟩
    simpa using short hm hc hn hp.2.2.1

end MetaMathlibExt.Complexity.NPComplete.Akari
