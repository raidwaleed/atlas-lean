/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The coefficient, degree, primitivity, and reduction-lifting arguments are adapted from
facebookresearch/atlas-lean, revision 2dad48fadfabacf414c749be4d6471acb16a9770,
MathlibExt/Algebra/Polynomial/ArithmeticProgressionPrimitiveRoot.lean.
Copyright (c) Meta Platforms, Inc. and affiliates; licensed under that repository's LICENSE
(Apache License, Version 2.0). The source file names no individual authors.
-/

module

public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Linarith
import MathlibExt.Algebra.Polynomial.ArithmeticProgressionAuxiliaryRoot
import MathlibExt.Algebra.Polynomial.ArithmeticProgressionRootNorm
import MathlibExt.Algebra.Polynomial.ArithmeticProgressionAuxiliaryFloorUpper


/-!
# Irreducibility of polynomials with coefficients in an arithmetic progression

For coprime natural numbers `a`, `d` with `0 < d`, and `m ≥ 1` with `m ^ 2 * d ^ 2 < 8 * a`,
the arithmetic-progression polynomial is irreducible over the integers.
The auxiliary-root upper bound controls the constant coefficients of hypothetical factors.
Three small cases are checked by reduction to finite fields, and the linear case `m = 1` by
primitivity. The cited theorem (`m ≥ 2`, `a`, `d` coprime and positive) is the special case.

Source: Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive
Arithmetic Progression*, INTEGERS 26 (2026), Article A92, Theorem 2.
-/

open Polynomial

namespace MetaMathlibExt

private theorem progression_coeff (m a d k : ℕ) (hk : k ≤ m) :
    (∑ i ∈ Finset.range (m + 1), C ((a : ℤ) + i * d) * X ^ (m - i)).coeff k =
      (a : ℤ) + (m - k : ℕ) * (d : ℤ) := by
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (m - k)]
  · rw [ite_eq_left (by omega : k = m - (m - k))]
  · intro i hi hne
    have hi' : i ≤ m := Finset.mem_range_succ_iff.mp hi
    exact ite_eq_right (by omega)
  · intro hnot
    exact (hnot (Finset.mem_range_succ_iff.mpr (Nat.sub_le ..))).elim

private theorem progression_degree (m a d : ℕ) (ha : 0 < a) :
    (∑ i ∈ Finset.range (m + 1), C ((a : ℤ) + i * d) * X ^ (m - i)).natDegree = m := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le m i)
  · rw [progression_coeff m a d m le_rfl]
    simpa using (by exact_mod_cast ha.ne' : (a : ℤ) ≠ 0)

private theorem progression_primitive (m a d : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime a d) :
    (∑ i ∈ Finset.range (m + 1), C ((a : ℤ) + i * d) * X ^ (m - i)).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro c hc
  have hdiv (k : ℕ) (hk : k ≤ m) : c ∣ (a : ℤ) + (m - k : ℕ) * (d : ℤ) :=
    progression_coeff m a d k hk ▸ (C_dvd_iff_dvd_coeff c _).mp hc k
  have hca : c ∣ (a : ℤ) := by simpa using hdiv m le_rfl
  have hcad : c ∣ (a : ℤ) + (d : ℤ) := by
    simpa [Nat.sub_sub_self hm] using hdiv (m - 1) (Nat.sub_le ..)
  exact hcop.isCoprime.isUnit_of_dvd' hca (by simpa using dvd_sub hcad hca)

/-- If `f` is a primitive integer polynomial, then every divisor `g` of `f` that is not a unit
has positive degree. -/
private theorem natDegree_pos_of_dvd_primitive {f g : ℤ[X]} (hprim : f.IsPrimitive)
    (hg : g ∣ f) (hu : ¬ IsUnit g) : 0 < g.natDegree := by
  contrapose! hu
  rw [eq_C_of_natDegree_le_zero hu] at hg ⊢
  exact isUnit_C.mpr (isPrimitive_iff_isUnit_of_C_dvd.mp hprim _ hg)

private theorem irreducible_of_reduction {K : Type*} [CommRing K] [IsDomain K] (ρ : ℤ →+* K)
    (f : ℤ[X])
    (hprim : f.IsPrimitive) (hlead : ρ f.leadingCoeff ≠ 0)
    (hirr : Irreducible (f.map ρ)) : Irreducible f := by
  refine ⟨hirr.not_isUnit ∘ IsUnit.map (mapRingHom ρ), fun g h hgh ↦ ?_⟩
  have hnonzero : ρ g.leadingCoeff * ρ h.leadingCoeff ≠ 0 := by
    simpa only [hgh, leadingCoeff_mul, map_mul] using hlead
  have liftUnit (q : ℤ[X]) (hq : q ∣ f) (hql : ρ q.leadingCoeff ≠ 0)
      (hu : IsUnit (q.map ρ)) : IsUnit q := by
    by_contra hnu
    have hpos := natDegree_pos_of_dvd_primitive hprim hq hnu
    rw [← natDegree_map_eq_iff.mpr (Or.inl hql), natDegree_eq_zero_of_isUnit hu] at hpos
    exact hpos.false
  have hfactor : f.map ρ = g.map ρ * h.map ρ := by rw [hgh, Polynomial.map_mul]
  exact (hirr.isUnit_or_isUnit hfactor).imp
    (liftUnit g (hgh ▸ dvd_mul_right _ _) (left_ne_zero_of_mul hnonzero))
    (liftUnit h (hgh ▸ dvd_mul_left _ _) (right_ne_zero_of_mul hnonzero))

private theorem factor_constant_bound (g : ℤ[X]) (lam : ℝ)
    (hroot : ∀ z : ℂ, (g.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ≤ lam) :
    ((|g.coeff 0| : ℤ) : ℝ) ≤ ((|g.leadingCoeff| : ℤ) : ℝ) * lam ^ g.natDegree := by
  let G := g.map (Int.castRingHom ℂ)
  have hs : G.Splits := IsAlgClosed.splits _
  have hp : ‖G.roots.prod‖ ≤ lam ^ g.natDegree := by
    rw [← natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int g,
      hs.natDegree_eq_card_roots]
    change (normHom : ℂ →*₀ ℝ) G.roots.prod ≤ _
    rw [map_multiset_prod]
    exact Multiset.prod_map_le_pow_card (fun z _ ↦ norm_nonneg z)
      (fun z hz ↦ hroot z (isRoot_of_mem_roots hz))
  have hb := mul_le_mul_of_nonneg_left hp (norm_nonneg G.leadingCoeff)
  have hn := congrArg norm hs.coeff_zero_eq_leadingCoeff_mul_prod_roots
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hn
  rw [← hn] at hb
  simpa [G, leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int,
    ← Int.cast_abs] using hb

private theorem exceptional_parameters {m a d : ℕ} (hm : 2 ≤ m)
    (hbig : m ^ 2 * d ^ 2 < 8 * a) (hbad : ¬ (m + 1) * d < 2 * a) :
    (m = 2 ∧ a = 1 ∧ d = 1) ∨ (m = 2 ∧ a = 3 ∧ d = 2) ∨
      (m = 3 ∧ a = 2 ∧ d = 1) := by
  have hprod : m ^ 2 * d ^ 2 < (4 * (m + 1)) * d := by linarith
  have hsmall : m ^ 2 * d < 4 * (m + 1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := d)
    simpa [pow_two, mul_assoc] using hprod
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hprod)
  have hm4 : m ≤ 4 := by nlinarith
  have hd2 : d ≤ 2 := by nlinarith
  interval_cases m <;> interval_cases d <;> omega

private theorem factor_arithmetic {m a d p q : ℕ} (hm : p + q ≤ m)
    (hbig : m ^ 2 * d ^ 2 < 8 * a)
    (b c e f : ℤ) (hb0 : 0 ≤ b) (hc : 0 ≤ c)
    (hbe : b * e = a) (hcf : c * f = (a : ℤ) + m * d)
    (hpc : e * c < (a : ℤ) + p * d) (hqf : b * f < (a : ℤ) + q * d) : False := by
  have hbig' : (m : ℤ) ^ 2 * (d : ℤ) ^ 2 < 8 * (a : ℤ) := by exact_mod_cast hbig
  have ha : (0 : ℤ) < a := by linarith [show 0 ≤ (m : ℤ) ^ 2 * (d : ℤ) ^ 2 by positivity]
  have he : 0 < e := pos_of_mul_pos_right (hbe ▸ ha) hb0
  have hm' : (p : ℤ) + q ≤ (m : ℤ) := by exact_mod_cast hm
  have hmd := mul_le_mul_of_nonneg_right hm' (Int.natCast_nonneg d)
  have hkl : 2 ≤ (c - b) * (f - e) := by linarith
  have hpu : e * (c - b) < (p : ℤ) * d := by linarith
  have hqv : b * (f - e) < (q : ℤ) * d := by linarith
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos (by linarith : 0 < (c - b) * (f - e)) with
    ⟨hcb, hfe⟩ | ⟨hcb, hfe⟩
  · have hmul := mul_lt_mul'' hpu hqv (by positivity) (by positivity)
    have heq : (e * (c - b)) * (b * (f - e)) = (a : ℤ) * ((c - b) * (f - e)) := by
      rw [← hbe]
      ring
    have hle : ((p : ℤ) + q) ^ 2 * (d : ℤ) ^ 2 ≤ (m : ℤ) ^ 2 * (d : ℤ) ^ 2 := by gcongr
    linarith [mul_le_mul_of_nonneg_left hkl ha.le, sq_nonneg (((p : ℤ) - q) * d)]
  · nlinarith [Int.natCast_nonneg p, Int.natCast_nonneg d]

private theorem general_irreducible {m a d : ℕ} (hm : 2 ≤ m)
    (hd : 0 < d) (hcop : Nat.Coprime a d) (hbig : m ^ 2 * d ^ 2 < 8 * a)
    (hgood : (m + 1) * d < 2 * a) :
    Irreducible (∑ i ∈ Finset.range (m + 1), C ((a : ℤ) + i * d) * X ^ (m - i)) := by
  have ha : 0 < a := by omega
  let f : ℤ[X] := ∑ i ∈ Finset.range (m + 1), C ((a : ℤ) + i * d) * X ^ (m - i)
  change Irreducible f
  have hdeg : f.natDegree = m := progression_degree m a d ha
  have hlead : f.leadingCoeff = a := by
    rw [leadingCoeff, hdeg, progression_coeff m a d m le_rfl]
    simp
  have hprim : f.IsPrimitive := progression_primitive m a d (by omega) hcop
  have hda : d ≤ a := by nlinarith
  obtain ⟨lam, ⟨hlam, hG⟩, _⟩ := (arithProgPoly_eq3_existsUnique_pos hm hd hda).1
  have hlc (g h : ℤ[X]) (hgh : f = g * h) : |g.leadingCoeff| * |h.leadingCoeff| = (a : ℤ) := by
    rw [← abs_mul, ← leadingCoeff_mul, ← hgh, hlead, abs_of_nonneg (Int.natCast_nonneg a)]
  have hsum (g h : ℤ[X]) (hgh : f = g * h) : g.natDegree + h.natDegree = m := by
    have hne : g * h ≠ 0 := hgh ▸ hprim.ne_zero
    rw [← natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), ← hgh, hdeg]
  have hbound (g h : ℤ[X]) (hgh : f = g * h) (hg : 0 < g.natDegree) (hh : 0 < h.natDegree) :
      |h.leadingCoeff| * |g.coeff 0| < (a : ℤ) + g.natDegree * d := by
    have hb := factor_constant_bound g lam fun z hz ↦
      (arithProgPoly_root_norm_le hd lam hlam hG z (by
        rw [IsRoot, eval_map] at hz
        change aeval z g = 0 at hz
        change aeval z f = 0
        rw [hgh, map_mul, hz, zero_mul])).1
    have hpow := Int.floor_lt.mp (arithProgPoly_floor_lam_pow_lt hm hd hgood lam hlam hG
      g.natDegree hg (by have := hsum g h hgh; omega))
    have hle := mul_le_mul_of_nonneg_left hb (Int.cast_nonneg (abs_nonneg h.leadingCoeff))
    rw [← mul_assoc, ← Int.cast_mul, ← Int.cast_mul,
      hlc h g (hgh.trans (mul_comm g h))] at hle
    exact_mod_cast hle.trans_lt hpow
  refine ⟨not_isUnit_of_natDegree_pos f (by omega : 0 < f.natDegree), fun g h hgh ↦ ?_⟩
  by_contra! hnu
  have hp := natDegree_pos_of_dvd_primitive hprim ⟨h, hgh⟩ hnu.1
  have hhg : f = h * g := hgh.trans (mul_comm g h)
  have hq := natDegree_pos_of_dvd_primitive hprim ⟨g, hhg⟩ hnu.2
  have hcv : |g.coeff 0| * |h.coeff 0| = (a : ℤ) + m * d := by
    rw [← abs_mul, ← mul_coeff_zero, ← hgh, progression_coeff m a d 0 (by omega), Nat.sub_zero,
      abs_of_nonneg (by positivity)]
  exact factor_arithmetic (hsum g h hgh).le hbig _ _ _ _ (abs_nonneg _) (abs_nonneg _)
    (hlc g h hgh) hcv (hbound g h hgh hp hq) (hbound h g hhg hq hp)

private theorem small_irreducible (m a d p : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    (hcop : Nat.Coprime a d) (hm3 : m ≤ 3) (haP : (a : ZMod p) ≠ 0)
    (hnot : ∀ z : ZMod p,
      ∑ i ∈ Finset.range (m + 1), ((a : ZMod p) + i * d) * z ^ (m - i) ≠ 0) :
    Irreducible (∑ i ∈ Finset.range (m + 1), C ((a : ℤ) + i * d) * X ^ (m - i)) := by
  have ha : 0 < a := Nat.pos_of_ne_zero fun h ↦ haP (by simp [h])
  let f : ℤ[X] := ∑ i ∈ Finset.range (m + 1), C ((a : ℤ) + i * d) * X ^ (m - i)
  let ρ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hlead : ρ f.leadingCoeff ≠ 0 := by
    rw [leadingCoeff, progression_degree m a d ha, progression_coeff m a d m le_rfl]
    simpa [ρ] using haP
  refine irreducible_of_reduction (K := ZMod p) ρ f
    (progression_primitive m a d hm hcop) hlead ?_
  have hdeg : (f.map ρ).natDegree = m :=
    ((natDegree_map_eq_iff (f := ρ)).mpr (Or.inl hlead)).trans (progression_degree m a d ha)
  apply irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hdeg]; exact Finset.mem_Icc.mpr ⟨hm, hm3⟩)
  intro z
  simpa [IsRoot, eval_map, f, ρ, eval₂_finsetSum] using hnot z

@[expose] public section

/-- **Irreducibility of polynomials with coefficients in an arithmetic progression.** Let
$m \ge 1$ and let $a \ge 0$, $d > 0$ be coprime integers with $m^2 d^2 < 8a$. Then the polynomial
$a x^m + (a + d) x^{m-1} + \cdots + (a + (m - 1)d) x + (a + md)$ is irreducible in
$\mathbb{Z}[x]$.

The cited result, with $m \ge 2$ and $a$, $d$ coprime positive integers, is the special case.
The condition $a > 0$ already follows from $m^2 d^2 < 8a$, and for $m = 1$ the polynomial
$a x + (a + d)$ is linear and primitive.

Source: Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive
Arithmetic Progression*, INTEGERS 26 (2026), Article A92, Theorem 2
(`integers-2026-A92-thm-2`). -/
public theorem arithProgPoly_irreducible {m a d : ℕ} (hm : 1 ≤ m)
    (hd : 0 < d) (hcop : Nat.Coprime a d) (hbig : m ^ 2 * d ^ 2 < 8 * a) :
    Irreducible (∑ i ∈ Finset.range (m + 1), C ((a : ℤ) + i * d) * X ^ (m - i)) := by
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm
  · have ha : (a : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at hbig)
    simpa [Finset.sum_range_succ] using irreducible_C_mul_X_add_C ha
      (b := (a : ℤ) + d) fun c hc h ↦ hcop.isCoprime.isUnit_of_dvd' hc ((dvd_add_right hc).mp h)
  by_cases hgood : (m + 1) * d < 2 * a
  · exact general_irreducible hm hd hcop hbig hgood
  · rcases exceptional_parameters hm hbig hgood with ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · let : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact small_irreducible 2 1 1 5 (by decide) hcop (by decide)
        (by decide) (by decide)
    · let : Fact (Nat.Prime 2) := ⟨by decide⟩
      exact small_irreducible 2 3 2 2 (by decide) hcop (by decide)
        (by decide) (by decide)
    · let : Fact (Nat.Prime 3) := ⟨by decide⟩
      exact small_irreducible 3 2 1 3 (by decide) hcop (by decide)
        (by decide) (by decide)

end

end MetaMathlibExt
