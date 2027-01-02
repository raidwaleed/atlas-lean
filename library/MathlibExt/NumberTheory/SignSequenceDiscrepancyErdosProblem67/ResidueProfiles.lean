/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# From sums against characters to sums over residue classes

`classSum_limit`: let `χ` be a primitive Dirichlet character modulo `q`, let `k ≥ 1`, and let `u i`
be functions, indexed along a filter, that are eventually absolutely summable and satisfy
`u i (d n) = v i d * u i n` for all `d` and `n`, where `v i d → c d / d` for each `d > 0`. Suppose
that the sum of `u i` against the conjugate of each character whose modulus divides `q ^ k` tends to
`A` if this character and `χ` induce the same character modulo `q ^ k`, and to `0` if not. Then the
sum of `u i` over each residue class `a` modulo `q ^ k` tends to
`A / φ(q ^ k) * ∑_{d ∣ q ^ (k - 1)} c d * F_d(a)`, where `F_d(n) = χ(n / d)` if `d ∣ n` and
`F_d(n) = 0` otherwise.

Dividing by the gcd of the class and `q ^ k` leads to a class of units, which the characters
separate. If the remaining modulus is not a multiple of `q`, the limit is `0`, since no character of
that modulus induces the same character as `χ`.
-/

module

public import MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.CharacterLike
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal

open Finset Filter DirichletCharacter
open scoped Topology ComplexConjugate

noncomputable section

variable {q r M : ℕ} [NeZero q] [NeZero r] [NeZero M]

/- The sum of `u` over the residue class `a` modulo `r`. -/
def classSum (u : ℕ → ℂ) (a : ZMod r) := ∑' n : ℕ, if a = (n : ZMod r) then u n else 0

/- The sum of `u` against the conjugate of a character `χ`. -/
def charSum (u : ℕ → ℂ) (χ : DirichletCharacter ℂ q) :=
  ∑' n : ℕ, u n * conj (χ (n : ZMod q))

omit [NeZero q] [NeZero M] in
lemma induced_at_unit (χ : DirichletCharacter ℂ q) (h : q ∣ M) {n : ℕ}
    (hn : IsUnit (n : ZMod M)) : changeLevel h χ (n : ZMod M) = χ (n : ZMod q) := by
  calc changeLevel h χ (n : ZMod M) = changeLevel h χ (hn.unit : ZMod M) := rfl
    _ = χ (n : ZMod q) := by
      rw [changeLevel_eq_cast_of_dvd, IsUnit.unit_spec, ZMod.cast_natCast h]

-- A class of units, expanded in characters.
private lemma unit_expansion {u : ℕ → ℂ} (hu : Summable (fun n => ‖u n‖))
    (a : ZMod M) (ha : IsUnit a) :
    classSum u a = (∑ ψ : DirichletCharacter ℂ M, ψ a * charSum u ψ) / M.totient := by
  have hnorm (ψ : DirichletCharacter ℂ M) : ‖ψ a‖ = 1 := ψ.unit_norm_eq_one ha.unit
  have hinv (ψ : DirichletCharacter ℂ M) : conj (ψ a⁻¹) = ψ a := by
    have h₁ : ψ a * ψ a⁻¹ = 1 := by rw [← map_mul, ZMod.mul_inv_of_unit a ha, map_one]
    have h₂ : ψ a * conj (ψ a) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
    have hne : ψ a ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
    rw [mul_left_cancel₀ hne (h₁.trans h₂.symm), starRingEnd_self_apply]
  have ho (n : ℕ) : (∑ ψ : DirichletCharacter ℂ M, ψ a * conj (ψ (n : ZMod M))) =
      if a = (n : ZMod M) then (M.totient : ℂ) else 0 := by
    have h := congrArg (conj : ℂ → ℂ) (sum_char_inv_mul_char_eq ℂ ha (n : ZMod M))
    simpa only [map_sum, map_mul, hinv, apply_ite (conj : ℂ → ℂ), map_natCast, map_zero] using h
  have hs (ψ : DirichletCharacter ℂ M) : Summable fun n : ℕ =>
      ψ a * (u n * conj (ψ (n : ZMod M))) := by
    apply Summable.mul_left
    refine Summable.of_norm_bounded hu fun n => ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)
  have hφ : (M.totient : ℂ) ≠ 0 := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos M) |>.ne'
  rw [eq_div_iff hφ, classSum, ← tsum_mul_right]
  simp only [charSum, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun ψ _ => hs ψ)]
  refine tsum_congr fun n => ?_
  simp_rw [mul_left_comm _ (u n), ← mul_sum, ho]
  split <;> simp

-- A common divisor `d` of the residue and the modulus can be divided out.
omit [NeZero r] [NeZero M] in
private lemma extract_gcd {a d : ℕ} (hd : 0 < d) (hd₁ : d ∣ a) (hd₂ : r = d * M)
    {u : ℕ → ℂ} {z : ℂ} (hm : ∀ n, u (d * n) = z * u n) :
    classSum u (a : ZMod r) = z * classSum u ((a / d : ℕ) : ZMod M) := by
  have hinj : Function.Injective (fun n => d * n) := mul_right_injective₀ hd.ne'
  have hs : Function.support (fun n : ℕ => if (a : ZMod r) = n then u n else 0) ⊆
      Set.range (fun n : ℕ => d * n) := by
    intro n hn
    by_cases heq : (a : ZMod r) = n
    · have h := (ZMod.natCast_eq_natCast_iff ..).mp heq
      obtain ⟨b, hb⟩ := (h.dvd_iff (show d ∣ r by rw [hd₂]; exact dvd_mul_right ..)).mp hd₁
      exact ⟨b, hb.symm⟩
    · exact False.elim (hn (ite_eq_right heq))
  rw [classSum, ← hinj.tsum_eq hs, classSum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have heq : ((a : ZMod r) = ↑(d * n)) ↔ ((↑(a / d) : ZMod M) = n) := by
    rw [ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff, hd₂]
    constructor
    · intro h
      exact Nat.ModEq.mul_left_cancel' hd.ne' (by rw [Nat.mul_div_cancel' hd₁]; exact h)
    · intro h
      simpa only [Nat.mul_div_cancel' hd₁] using h.mul_left' d
  simp only [heq, hm, mul_ite, mul_zero]

-- The piece `n ↦ χ(n / e)` lives on the classes whose gcd with `q ^ k` is `e`.
omit [NeZero r] in
private lemma piece_supported {k e a : ℕ} (hk : 1 ≤ k) (hr : r = q ^ k)
    (χ : DirichletCharacter ℂ q) (he : e ∈ (q ^ (k - 1)).divisors)
    (h : charPiece χ e a ≠ 0) : e = a.gcd r := by
  unfold charPiece at h
  split at h
  · rename_i hea
    have hc : (a / e).Coprime q := (ZMod.isUnit_iff_coprime ..).mp <| by
      by_contra hn; exact h (MulChar.map_nonunit _ hn)
    have her : e ∣ r := hr ▸ (Nat.dvd_of_mem_divisors he).trans
      (pow_dvd_pow q (Nat.sub_le k 1))
    have hc' : (a / e).Coprime (r / e) :=
      ((Nat.coprime_pow_right_iff hk ..).mpr hc).of_dvd_right (hr ▸ Nat.div_dvd_of_dvd her)
    have hh := Nat.gcd_mul_left e (a / e) (r / e)
    rw [Nat.mul_div_cancel' hea, Nat.mul_div_cancel' her, hc', mul_one] at hh
    exact hh.symm
  · exact False.elim (h rfl)

omit [NeZero q] in
private lemma phi_eq {d k : ℕ} (hk : 1 ≤ k) (hr : r = q ^ k) (hd : r = d * M)
    (hq : q ∣ M) : r.totient = d * M.totient := by
  have hm : M ∣ r := by rw [hd]; exact dvd_mul_left ..
  have hp : r.primeFactors = M.primeFactors := by
    refine Subset.antisymm ?_ (Nat.primeFactors_mono hm (NeZero.ne r))
    rw [hr, Nat.primeFactors_pow q (Nat.ne_of_gt hk)]
    exact Nat.primeFactors_mono hq (NeZero.ne M)
  suffices (r.totient : ℚ) = d * (M.totient : ℚ) by exact_mod_cast this
  rw [Nat.totient_eq_mul_prod_factors, Nat.totient_eq_mul_prod_factors, hp, hd, Nat.cast_mul,
    mul_assoc]

variable {ι : Type*} {l : Filter ι} {u v : ι → ℕ → ℂ} {c : ℕ → ℂ} {A : ℂ}

/- The limiting sums over all residue classes modulo `q ^ k`, from the limiting sums against the
characters whose modulus divides `q ^ k`: `A` for those that induce the same character modulo
`q ^ k` as `χ`, and `0` for the others. The functions are eventually absolutely summable and satisfy
`u i (d n) = v i d * u i n`, where `v i d` tends to `c d / d` for `d > 0`. -/
open Classical in
lemma classSum_limit {k : ℕ} (hk : 1 ≤ k) (hr : r = q ^ k)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hu : ∀ᶠ i in l, Summable (fun n => ‖u i n‖))
    (hm : ∀ i d n, u i (d * n) = v i d * u i n)
    (hv : ∀ d : ℕ, 0 < d → Tendsto (fun i => v i d) l (𝓝 (c d / d)))
    (hs : ∀ M : ℕ, ∀ [NeZero M], ∀ hM : M ∣ r, ∀ ψ : DirichletCharacter ℂ M,
      Tendsto (fun i => charSum (u i) ψ) l
        (𝓝 (if changeLevel hM ψ =
            changeLevel (by rw [hr]; exact dvd_pow_self q (Nat.ne_of_gt hk) : q ∣ r) χ
          then A else 0))) (a : ZMod r) :
    Tendsto (fun i => classSum (u i) a) l
      (𝓝 (A / r.totient * ∑ d ∈ (q ^ (k - 1)).divisors, c d * pieceOn χ d a)) := by
  let d := a.val.gcd r
  let m := r / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ (NeZero.pos r)
  have hd₁ : d ∣ a.val := Nat.gcd_dvd_left _ _
  have hd₂ : r = d * m := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a.val r)).symm
  have hm₀ : m ≠ 0 := fun hz => NeZero.ne r (by rw [hd₂, hz, mul_zero])
  let : NeZero m := ⟨hm₀⟩
  have hmr : m ∣ r := by rw [hd₂]; exact dvd_mul_left _ _
  have hqr : q ∣ r := by rw [hr]; exact dvd_pow_self q (Nat.ne_of_gt hk)
  have hb : IsUnit ((a.val / d : ℕ) : ZMod m) :=
    (ZMod.isUnit_iff_coprime ..).mpr (Nat.coprime_div_gcd_div_gcd hd)
  let b : ZMod m := (a.val / d : ℕ)
  let L (ψ : DirichletCharacter ℂ m) :=
    if changeLevel hmr ψ = changeLevel hqr χ then A else 0
  have ht : Tendsto (fun i => classSum (u i) a) l
      (𝓝 (c d / d * ((∑ ψ, ψ b * L ψ) / m.totient))) := by
    have hh := tendsto_finsetSum (f := fun (ψ : DirichletCharacter ℂ m) i =>
      ψ b * charSum (u i) ψ) (a := fun ψ => ψ b * L ψ) univ
      (fun ψ _ => (hs m hmr ψ).const_mul (ψ b))
    refine ((hv d hd).mul (hh.div_const (m.totient : ℂ))).congr' ?_
    filter_upwards [hu] with i hi
    have h := extract_gcd hd hd₁ hd₂ (hm i d)
    rw [ZMod.natCast_zmod_val, unit_expansion hi _ hb] at h
    exact h.symm
  have hdq : d ∣ q ^ (k - 1) ↔ q ∣ m := by
    have hpow : r = q ^ (k - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hk, hr]
    rw [← mul_dvd_mul_iff_right (NeZero.ne q), ← hpow, hd₂, mul_dvd_mul_iff_left hd.ne']
  have hoff : ∀ e ∈ (q ^ (k - 1)).divisors, e ≠ d → c e * pieceOn χ e a = 0 := by
    intro e he hne
    rw [pieceOn, show charPiece χ e a.val = 0 from by
      by_contra h; exact hne (piece_supported hk hr χ he h), mul_zero]
  by_cases hqm : q ∣ m
  · have hmem : d ∈ (q ^ (k - 1)).divisors :=
      Nat.mem_divisors.mpr ⟨hdq.mpr hqm, pow_ne_zero _ (NeZero.ne q)⟩
    have hL : (∑ ψ, ψ b * L ψ) = χ ((a.val / d : ℕ) : ZMod q) * A := by
      have heq (ψ : DirichletCharacter ℂ m) : L ψ = if ψ = changeLevel hqm χ then A else 0 := by
        unfold L
        rw [χ.changeLevel_trans hqm hmr, (changeLevel_injective hmr).eq_iff]
      simp only [heq, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, b,
        induced_at_unit χ hqm hb]
    rw [hL] at ht
    rw [sum_eq_single_of_mem d hmem hoff, pieceOn, charPiece, ite_eq_left hd₁,
      phi_eq hk hr hd₂ hqm, Nat.cast_mul]
    convert ht using 2
    ring
  · have hL (ψ : DirichletCharacter ℂ m) : L ψ = 0 := by
      apply ite_eq_right
      intro heq
      have hh := (changeLevel hqr χ).conductor_dvd_of_mem_conductorSet
        (d := m) ⟨hmr, ψ, heq.symm⟩
      rw [conductor_changeLevel, hχ] at hh
      exact hqm hh
    have hz := sum_eq_zero (s := (q ^ (k - 1)).divisors) (f := fun e => c e * pieceOn χ e a)
      (fun e he => hoff e he fun h => hqm (hdq.mp (h ▸ Nat.dvd_of_mem_divisors he)))
    rw [hz, mul_zero]
    simpa only [hL, mul_zero, sum_const_zero, zero_div] using ht

end

end MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal
