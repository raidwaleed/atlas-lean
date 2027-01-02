/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallPhase
public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallSplitNorm
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset NumberField
namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Small

-- The near phases are counted twice, once for each embedding of a complex place.
private theorem count_near {r X l : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r) (hx : 256 ≤ X)
    (hl : 5 ≤ l) (L : Type*) [Field L] [NumberField L] [IsCyclotomicExtension {r} ℚ L]
    {ζ U : L} (hz : IsPrimitiveRoot ζ r) (hu : U ^ l = ((X : L) - ζ) / ((X : L) - ζ⁻¹)) :
    ∃ k m : ℕ, k + m = r - 1 ∧ Even k ∧
      (5 / ((r : ℝ) * l * X)) ^ k * (11 / (2 * (l : ℝ))) ^ m ≤
        (↑|Algebra.norm ℚ (1 - U)| : ℝ) ∧
      (↑|Algebra.norm ℚ (1 - U)| : ℝ) ≤ (21 / (10 * (l : ℝ) * X)) ^ k * 2 ^ m := by
  classical
  let : Fact (Nat.Prime r) := ⟨hr⟩
  let : IsCMField L := IsCyclotomicExtension.Rat.isCMField L (S := {r}) ⟨r, rfl, by omega⟩
  let near (w : InfinitePlace L) := w (1 - U) ≤ 21 / (10 * (l : ℝ) * X)
  have hh (w : InfinitePlace L) :
      (5 / ((r : ℝ) * l * X) ≤ w (1 - U) ∧ near w) ∨
        (11 / (2 * (l : ℝ)) ≤ w (1 - U) ∧ w (1 - U) ≤ 2) := by
    have eq := congrArg w.embedding hu
    simp only [map_pow, map_div₀, map_sub, map_natCast, map_inv₀] at eq
    have H := phase_bounds hr hr5 hx hl (hz.map_of_injective w.embedding.injective) eq
    simpa only [near, ← InfinitePlace.norm_embedding_eq, map_sub, map_one] using H
  have hx' : 256 ≤ (X : ℝ) := by exact_mod_cast hx
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr.pos
  have hl' : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hx0 : 0 < (X : ℝ) := by linarith
  have hsep : 21 / (10 * (l : ℝ) * X) < 11 / (2 * (l : ℝ)) := by field_simp; linarith
  let S := Finset.univ.filter near
  let T := Finset.univ.filter (fun w => ¬near w)
  have hST : S.card + T.card = Fintype.card (InfinitePlace L) :=
    (card_filter_add_card_filter_not near).trans card_univ
  have hn := InfinitePlace.prod_eq_abs_norm (1 - U)
  simp only [IsTotallyComplex.mult_eq] at hn
  rw [← prod_filter_mul_prod_filter_not _ near] at hn
  change (∏ w ∈ S, w (1 - U) ^ 2) * (∏ w ∈ T, w (1 - U) ^ 2) = _ at hn
  refine ⟨2 * S.card, 2 * T.card, ?_, even_two_mul _, ?_⟩
  · have hcard := InfinitePlace.sum_mult_eq (K := L)
    simp only [IsTotallyComplex.mult_eq, sum_const, card_univ, smul_eq_mul,
      IsCyclotomicExtension.Rat.finrank r L, Nat.totient_prime hr] at hcard
    omega
  have hs (w) (hw : w ∈ S) :=
    (hh w).resolve_right (fun h => hsep.not_ge (h.1.trans (mem_filter.mp hw).2))
  have ht (w) (hw : w ∈ T) := (hh w).resolve_left (fun h => (mem_filter.mp hw).2 h.2)
  have bound (s : Finset (InfinitePlace L)) (a b : ℝ) (ha : 0 ≤ a)
      (h : ∀ w ∈ s, a ≤ w (1 - U) ∧ w (1 - U) ≤ b) :
      a ^ (2 * s.card) ≤ ∏ w ∈ s, w (1 - U) ^ 2 ∧ ∏ w ∈ s, w (1 - U) ^ 2 ≤ b ^ (2 * s.card) := by
    rw [pow_mul, pow_mul, ← prod_const, ← prod_const]
    constructor
    · exact prod_le_prod₀ (fun _ _ => sq_nonneg _) fun w hw => pow_le_pow_left₀ ha (h w hw).1 _
    · exact prod_le_prod₀ (fun _ _ => sq_nonneg _) fun w hw =>
        pow_le_pow_left₀ (apply_nonneg w _) (h w hw).2 _
  obtain ⟨h₁, h₂⟩ := bound S _ (21 / (10 * (l : ℝ) * X)) (by positivity) hs
  obtain ⟨h₃, h₄⟩ := bound T _ _ (by positivity) ht
  rw [← hn]
  exact ⟨mul_le_mul h₁ h₃ (by positivity) (prod_nonneg fun _ _ => sq_nonneg _),
    mul_le_mul h₂ h₄ (prod_nonneg fun _ _ => sq_nonneg _) (by positivity)⟩

@[expose] public def countTest (r l T : ℕ) : Bool :=
  (List.range r).all fun k => decide (Even k) == false ||
    let m := r - 1 - k
    if k * l < r - 1 then
      decide ((r * (r * l) ^ k * (2 * l) ^ m) ^ l <
        (5 ^ k * 11 ^ m) ^ l * T ^ (r - 1 - k * l))
    else
      decide (2 * (21 ^ k * 2 ^ m) ^ l < (10 * l) ^ (k * l) * T ^ (k * l - (r - 1)))

private theorem count_excludes {r X W c l T k m : ℕ} (hr : 5 ≤ r) (hl : 5 ≤ l)
    (hx : 256 ≤ X) (hX : T ≤ X) (h0 : 0 < c)
    (hlo : X ^ (r - 1) ≤ c * W ^ l) (hhi : c * W ^ l ≤ 2 * X ^ (r - 1))
    (hc : c ≤ r) (hsum : k + m = r - 1) (heven : Even k) (ht : countTest r l T = true)
    {Z : ℝ} (hN : (c : ℝ) * W * Z = r)
    (h₁ : (5 / ((r : ℝ) * l * X)) ^ k * (11 / (2 * (l : ℝ))) ^ m ≤ Z)
    (h₂ : Z ≤ (21 / (10 * (l : ℝ) * X)) ^ k * 2 ^ m) : False := by
  have hx0 : 0 < X := by omega
  have hr0 : 0 < r := by omega
  have hl0 : 0 < l := by omega
  have hck := List.all_eq_true.mp ht k (List.mem_range.mpr (by omega))
  have hkm : r - 1 - k = m := by omega
  simp only [heven, decide_true, show (true == false) = false from rfl, Bool.false_or, hkm] at hck
  split at hck
  · rename_i hk
    have hcW : X ^ (r - 1) ≤ (c * W) ^ l := hlo.trans (by
      rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.le_pow hl0))
    have hbase : c * W * (5 ^ k * 11 ^ m) ≤ r * (r * l) ^ k * (2 * l) ^ m * X ^ k := by
      have hh := (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (c : ℝ) * W)).trans_eq hN
      rw [div_pow, div_pow, mul_pow ((r : ℝ) * l)] at hh
      field_simp at hh
      rw [mul_comm (l : ℝ) 2] at hh
      exact_mod_cast (show (c : ℝ) * W * (5 ^ k * 11 ^ m) ≤
        r * ((r : ℝ) * l) ^ k * (2 * (l : ℝ)) ^ m * (X : ℝ) ^ k by linarith only [hh])
    have hh := Nat.pow_le_pow_left hbase l
    rw [mul_pow (c * W), mul_pow _ (X ^ k), ← pow_mul] at hh
    have hh' := (Nat.mul_le_mul_right _ hcW).trans hh
    have hcon := (of_decide_eq_true hck).trans_le (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hX (r - 1 - k * l)))
    rw [show X ^ (r - 1) = X ^ (r - 1 - k * l) * X ^ (k * l) by
      rw [← pow_add, Nat.sub_add_cancel hk.le]] at hh'
    exact (Nat.mul_lt_mul_of_pos_right hcon (Nat.pow_pos hx0)).not_ge (by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hh')
  · rename_i hk
    have hcW : (c * W) ^ l ≤ r ^ l * (2 * X ^ (r - 1)) := by
      rw [mul_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hc l)
        ((Nat.le_mul_of_pos_left _ h0).trans hhi)
    have hbase : r * ((10 * l) ^ k * X ^ k) ≤ c * W * (21 ^ k * 2 ^ m) := by
      have hh := (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (c : ℝ) * W))
      rw [hN, div_pow, mul_pow (10 * (l : ℝ))] at hh
      field_simp at hh
      exact_mod_cast (show (r : ℝ) * ((10 * (l : ℝ)) ^ k * (X : ℝ) ^ k) ≤
        (c : ℝ) * W * (21 ^ k * 2 ^ m) by linarith only [hh])
    have hh := Nat.pow_le_pow_left hbase l
    rw [mul_pow (c * W), mul_pow r, mul_pow _ (X ^ k), ← pow_mul, ← pow_mul X] at hh
    have hh' := hh.trans (Nat.mul_le_mul_right _ hcW)
    have hcon := (of_decide_eq_true hck).trans_le (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hX (k * l - (r - 1))))
    rw [show X ^ (k * l) = X ^ (k * l - (r - 1)) * X ^ (r - 1) by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]] at hh'
    exact (Nat.mul_lt_mul_of_pos_right hcon (show 0 < r ^ l * X ^ (r - 1) by positivity)).not_ge
      (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hh')

public theorem count_forbidden {r X W c l T : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r)
    (hx : 256 ≤ X) (hX : T ≤ X) (hc : c = 1 ∨ c = r) (hl : l.Prime) (hl5 : 5 ≤ l)
    (he : (X ^ r - 1) / (X - 1) = c * W ^ l)
    (hlo : X ^ (r - 1) ≤ c * W ^ l) (hhi : c * W ^ l ≤ 2 * X ^ (r - 1))
    (ht : countTest r l T = true)
    (L : Type*) [Field L] [NumberField L] [IsCyclotomicExtension {r} ℚ L]
    {ζ U : L} (hz : IsPrimitiveRoot ζ r) (hu : U ^ l = ((X : L) - ζ) / ((X : L) - ζ⁻¹)) :
    False := by
  obtain ⟨k, m, hsum, heven, h₁, h₂⟩ := count_near hr hr5 hx hl5 L hz hu
  have hN := split_norm_identity hr hr5 (by omega : 2 ≤ X) hc hl (by omega) he L hz hu
  have hNr := congrArg (fun q : ℚ => (q : ℝ)) hN
  simp only [Rat.cast_mul, Rat.cast_natCast] at hNr
  exact count_excludes hr5 hl5 hx hX (by omega) hlo hhi (by omega) hsum heven ht
    hNr h₁ h₂

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Small
