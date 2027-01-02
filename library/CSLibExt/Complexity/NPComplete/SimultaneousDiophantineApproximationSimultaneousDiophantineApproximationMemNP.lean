/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SimultaneousDiophantineApproximationDefs

import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Good Simultaneous Diophantine Approximation belongs to NP

This module proves `simultaneousDiophantineApproximation_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimultaneousDiophantineApproximation

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Certificate := ℕ × List (ℕ × ℕ)

-- The two naturals in `z` represent their difference. Clear the denominators and
-- move negative terms across each inequality to check the error using only naturals.
private def coordinate (Q s₁ s₂ : ℕ) (a : RatCode) (z : ℕ × ℕ) : Bool :=
  let A := (z.1 * a.2 + Q * a.1.2) * s₂
  let B := (z.2 * a.2 + Q * a.1.1) * s₂
  let E := a.2 * s₁
  decide (0 < a.2 ∧ A ≤ B + E ∧ B ≤ A + E)

private def verify (p : SimultaneousDiophantineApproximationInstance × Certificate) : Bool :=
  let i := p.1
  let c := p.2
  decide (0 < i.1.length ∧ 0 < i.2.2.1 ∧ 0 < i.2.2.2 ∧ 1 ≤ c.1 ∧ c.1 ≤ i.2.1 ∧
    i.1.length = c.2.length) &&
    (i.1.zip c.2).all fun r => coordinate c.1 i.2.2.1 i.2.2.2 r.1 r.2

attribute [local fun_prop] PolyRaw.le PolyRaw.zip

private theorem polyVerify : PolyRaw verify := by
  unfold verify coordinate
  fun_prop

private def close (Q s₁ s₂ : ℕ) (a : RatCode) (z : ℕ × ℕ) : Prop :=
  |(((z.1 : ℤ) - z.2 : ℤ) : ℚ) - (Q : ℚ) * a.val| ≤ (s₁ : ℚ) / s₂

private theorem close_iff (Q s₁ s₂ : ℕ) (a : RatCode) (z : ℕ × ℕ)
    (hd : 0 < a.2) (hs : 0 < s₂) :
    close Q s₁ s₂ a z ↔
      (z.1 * a.2 + Q * a.1.2) * s₂ ≤ (z.2 * a.2 + Q * a.1.1) * s₂ + a.2 * s₁ ∧
      (z.2 * a.2 + Q * a.1.1) * s₂ ≤ (z.1 * a.2 + Q * a.1.2) * s₂ + a.2 * s₁ := by
  have hd' : (0 : ℚ) < a.2 := by exact_mod_cast hd
  have hs' : (0 : ℚ) < s₂ := by exact_mod_cast hs
  have hds : (0 : ℚ) < a.2 * s₂ := mul_pos hd' hs'
  have habs (q : ℚ) : |q * ((a.2 : ℚ) * s₂)| = |q| * ((a.2 : ℚ) * s₂) := by
    rw [abs_mul, abs_of_pos hds]
  have he : (((↑((z.1 : ℤ) - z.2) : ℚ) - (Q : ℚ) * a.val) * ((a.2 : ℚ) * s₂)) =
      ((z.1 : ℚ) * a.2 + (Q : ℚ) * a.1.2) * s₂ -
        ((z.2 : ℚ) * a.2 + (Q : ℚ) * a.1.1) * s₂ := by
    simp only [RatCode.val, Int.cast_sub, Int.cast_natCast]
    field_simp
    ring
  have he' : (s₁ : ℚ) / s₂ * ((a.2 : ℚ) * s₂) = (a.2 : ℚ) * s₁ := by
    field_simp
  rw [close, ← mul_le_mul_iff_left₀ hds, ← habs, he, he', abs_le]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · exact_mod_cast (show ((z.1 : ℚ) * a.2 + (Q : ℚ) * a.1.2) * s₂ ≤
        ((z.2 : ℚ) * a.2 + (Q : ℚ) * a.1.1) * s₂ + (a.2 : ℚ) * s₁ by linarith)
    · exact_mod_cast (show ((z.2 : ℚ) * a.2 + (Q : ℚ) * a.1.1) * s₂ ≤
        ((z.1 : ℚ) * a.2 + (Q : ℚ) * a.1.2) * s₂ + (a.2 : ℚ) * s₁ by linarith)
  · rintro ⟨h₁, h₂⟩
    have h₁' : ((z.1 : ℚ) * a.2 + (Q : ℚ) * a.1.2) * s₂ ≤
        ((z.2 : ℚ) * a.2 + (Q : ℚ) * a.1.1) * s₂ + (a.2 : ℚ) * s₁ := by exact_mod_cast h₁
    have h₂' : ((z.2 : ℚ) * a.2 + (Q : ℚ) * a.1.1) * s₂ ≤
        ((z.1 : ℚ) * a.2 + (Q : ℚ) * a.1.2) * s₂ + (a.2 : ℚ) * s₁ := by exact_mod_cast h₂
    constructor <;> linarith

private theorem coordinate_spec {Q s₁ s₂ : ℕ} (a : RatCode) (z : ℕ × ℕ) (hs : 0 < s₂) :
    coordinate Q s₁ s₂ a z = true ↔ 0 < a.2 ∧ close Q s₁ s₂ a z := by
  simp only [coordinate, decide_eq_true_eq]
  exact and_congr_right fun hd => (close_iff Q s₁ s₂ a z hd hs).symm

private theorem verify_spec (i : SimultaneousDiophantineApproximationInstance) (c : Certificate) :
    verify (i, c) = true ↔
      i.1 ≠ [] ∧ 0 < i.2.2.1 ∧ 0 < i.2.2.2 ∧ 1 ≤ c.1 ∧ c.1 ≤ i.2.1 ∧
      i.1.length = c.2.length ∧
      ∀ p ∈ i.1.zip c.2, 0 < p.1.2 ∧ close c.1 i.2.2.1 i.2.2.2 p.1 p.2 := by
  by_cases hs : 0 < i.2.2.2
  · simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.length_pos_iff,
      List.all_eq_true, coordinate_spec _ _ hs, and_assoc]
  · simp [verify, hs]

private def nearest (Q : ℕ) (a : RatCode) : ℕ × ℕ :=
  let z := round ((Q : ℚ) * a.val)
  (z.toNat, (-z).toNat)

private theorem close_nearest {Q s₁ s₂ : ℕ} {a : RatCode}
    (h : |(round ((Q : ℚ) * a.val) : ℚ) - (Q : ℚ) * a.val| ≤ (s₁ : ℚ) / s₂) :
    close Q s₁ s₂ a (nearest Q a) := by
  simpa only [nearest, close, Int.toNat_sub_toNat_neg] using h

private theorem close_round {Q s₁ s₂ : ℕ} {a : RatCode} {z : ℕ × ℕ}
    (h : close Q s₁ s₂ a z) :
    |(round ((Q : ℚ) * a.val) : ℚ) - (Q : ℚ) * a.val| ≤ (s₁ : ℚ) / s₂ := by
  unfold close at h
  rw [abs_sub_comm] at h ⊢
  exact (round_le _ _).trans h

private theorem sound (i : SimultaneousDiophantineApproximationInstance) (c : Certificate)
    (h : verify (i, c) = true) : WellFormed i ∧ SimultaneousDiophantineApproximationFeasible i := by
  obtain ⟨hne, h₁, h₂, hq, hN, hlen, hall⟩ := (verify_spec i c).mp h
  have hmem (a : RatCode) (ha : a ∈ i.1) : ∃ z, (a, z) ∈ i.1.zip c.2 := by
    rw [← List.map_fst_zip hlen.le] at ha
    obtain ⟨⟨a', z⟩, hp, he⟩ := List.mem_map.mp ha
    exact ⟨z, he ▸ hp⟩
  refine ⟨⟨hne, ?_, h₁, h₂⟩, c.1, hq, hN, ?_⟩
  · intro a ha
    obtain ⟨z, hz⟩ := hmem a ha
    exact (hall (a, z) hz).1
  · intro a ha
    obtain ⟨z, hz⟩ := hmem a ha
    exact close_round (hall (a, z) hz).2

private theorem nearest_size {n Q : ℕ} {a : RatCode} (hd : 0 < a.2)
    (hQ : Q.size ≤ n) (hp : a.1.1.size ≤ n) (hm : a.1.2.size ≤ n) :
    (nearest Q a).1.size ≤ 2 * n + 1 ∧ (nearest Q a).2.size ≤ 2 * n + 1 := by
  let B : ℕ := 2 ^ n
  have hB : 0 < B := by positivity
  have hq : (Q : ℚ) ≤ B := by exact_mod_cast (Nat.size_le.mp hQ).le
  have hp' : (a.1.1 : ℚ) ≤ B := by exact_mod_cast (Nat.size_le.mp hp).le
  have hm' : (a.1.2 : ℚ) ≤ B := by exact_mod_cast (Nat.size_le.mp hm).le
  have hd' : (1 : ℚ) ≤ a.2 := by exact_mod_cast hd
  have ha : |a.val| ≤ (B : ℚ) := by
    simp only [RatCode.val, Int.cast_sub, Int.cast_natCast]
    rw [abs_div, abs_of_nonneg (show (0 : ℚ) ≤ a.2 by positivity)]
    apply (div_le_iff₀ (show (0 : ℚ) < a.2 by positivity)).2
    have hnum : |(a.1.1 : ℚ) - (a.1.2 : ℚ)| ≤ B := by
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℚ) a.1.1,
        Nat.cast_nonneg (α := ℚ) a.1.2]
    exact hnum.trans (le_mul_of_one_le_right (by positivity) hd')
  let y := (Q : ℚ) * a.val
  let z := round y
  have hy : |y| ≤ (B : ℚ) * B := by
    rw [show y = (Q : ℚ) * a.val from rfl, abs_mul, abs_of_nonneg (Nat.cast_nonneg Q)]
    exact mul_le_mul hq ha (abs_nonneg _) (by positivity)
  have hz : |(z : ℚ)| ≤ (B : ℚ) * B + 1 / 2 := by
    have ht := abs_add_le ((z : ℚ) - y) y
    rw [sub_add_cancel] at ht
    have he := abs_sub_round y
    rw [abs_sub_comm] at he
    linarith
  have hz' : |(z : ℚ)| < ((2 ^ (2 * n + 1) : ℕ) : ℚ) := by
    push_cast
    rw [pow_add, pow_one, two_mul, pow_add]
    have hcast : (B : ℚ) = (2 : ℚ) ^ n := by simp [B]
    rw [← hcast]
    have hb : (1 : ℚ) ≤ B := by exact_mod_cast hB
    nlinarith
  obtain ⟨hl, hu⟩ := abs_lt.mp hz'
  have hl' : -(↑(2 ^ (2 * n + 1) : ℕ) : ℤ) < z := by exact_mod_cast hl
  have hu' : z < (↑(2 ^ (2 * n + 1) : ℕ) : ℤ) := by exact_mod_cast hu
  have hpow : 0 < (2 : ℕ) ^ (2 * n + 1) := by positivity
  change z.toNat.size ≤ _ ∧ (-z).toNat.size ≤ _
  exact ⟨Nat.size_le.mpr (by omega), Nat.size_le.mpr (by omega)⟩

open PolyRaw in
private theorem certificate_length {i : SimultaneousDiophantineApproximationInstance}
    (hf : WellFormed i) {Q : ℕ} (hQ : Q ≤ i.2.1) :
    (bitEncode (Q, i.1.map (nearest Q))).length ≤ 12 * ((bitEncode i).length + 1) ^ 2 := by
  let n := (bitEncode i).length
  have hQs : Q.size ≤ n := by
    rw [← BinaryNatEncoding.length_bitEncode]
    exact (length_encode_nat_mono hQ).trans ((length_encode_fst_le i.2).trans
      (length_encode_snd_le i))
  have hlen := length_encode_list_le (i.1.map (nearest Q)) (6 * n + 4) (by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    have hnum := (length_encode_fst_le a).trans ((length_encode_mem_le ha).trans
      (length_encode_fst_le i))
    rw [BinaryNatEncoding.bitEncode_pair_nat_length] at hnum ⊢
    obtain ⟨hp, hm⟩ := nearest_size (hf.2.1 _ ha) hQs (by omega) (by omega)
    omega)
  rw [List.length_map] at hlen
  have hcount : i.1.length ≤ n := (length_le_encode_list i.1).trans (length_encode_fst_le i)
  have ht := hlen.trans (Nat.mul_le_mul_right _ hcount)
  rw [length_encode_prod, BinaryNatEncoding.length_bitEncode]
  nlinarith

private theorem complete (i : SimultaneousDiophantineApproximationInstance)
    (h : WellFormed i ∧ SimultaneousDiophantineApproximationFeasible i) :
    ∃ c : Certificate, verify (i, c) = true ∧
      (bitEncode c).length ≤ 12 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨hf, Q, hpos, hQ, hclose⟩ := h
  refine ⟨(Q, i.1.map (nearest Q)), (verify_spec _ _).2 ?_, certificate_length hf hQ⟩
  refine ⟨hf.1, hf.2.2.1, hf.2.2.2, hpos, hQ, by simp, ?_⟩
  intro p hp
  have hz := List.zip_map' (f := id) (g := nearest Q) (l := i.1)
  rw [List.map_id] at hz
  rw [hz] at hp
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  exact ⟨hf.2.1 _ ha, close_nearest (hclose _ ha)⟩

/-- **GOOD SIMULTANEOUS DIOPHANTINE APPROXIMATION belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem simultaneousDiophantineApproximation_mem_NP :
    simultaneousDiophantineApproximationDec ∈ Cslib.Complexity.NP
    := by
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hc polyCanonical_nat))
      (polyCanonical_prod polyCanonical_nat hc))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hd polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat hd))
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list hc))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list hd))
    (P := fun i => WellFormed i ∧ SimultaneousDiophantineApproximationFeasible i)
    ?_ polyVerify sound (Polynomial.C 12 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := SimultaneousDiophantineApproximationInstance) x <;>
      simp [simultaneousDiophantineApproximationDec, hx]
  · intro i hi
    simpa using complete i hi

end MetaMathlibExt.Complexity.NPComplete.SimultaneousDiophantineApproximation
