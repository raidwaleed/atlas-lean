/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/OEIS/1818.lean` (google-deepmind/formal-conjectures, commit
1bb238f2be65a7d796fb29a15f1c89f764062515):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.NumberTheory.OeisA001818RootPermanent
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The permanent modulo the square of a prime for OEIS A001818

For an odd prime `p`, the matrix indexed by `1, ..., p - 1` with diagonal `1` and off-diagonal
entries `(i + j) / (i - j)` has permanent `((p - 2)!!) ^ 2` modulo `p ^ 2`.

The proof has two steps.

* The complex identity `conjecture1_holds` at primitive roots of unity of order `p - 1` becomes,
  after clearing denominators, an identity between integral polynomials modulo a cyclotomic
  polynomial. It therefore also holds at the Teichmüller representatives `ω u = u ^ p` in
  `ZMod (p ^ 2)`.
* Each `u` in `1, ..., p - 1` equals `ω u * (1 + p * c u)`, so each entry changes by `p` times
  `c u - c v` times a function of `u / v`. Averaging over translations of the unit group shows that
  these first-order changes contribute nothing to the permanent.

## References

* Y. Yang and Y. Zhang, *Sun-type determinant and permanent congruences*,
  [Proposition 18](https://arxiv.org/abs/2605.19502v3).
* [OEIS A001818](https://oeis.org/A001818), Conjecture 2.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA001818Wanted

open Finset Matrix Polynomial

variable {S : Type*} [CommRing S]

-- First-order expansion of a product when `ε ^ 2 = 0`.
private lemma prod_add_mul_of_sq_zero {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → S)
    {ε : S} (hε : ε * ε = 0) :
    ∏ i ∈ s, (f i + ε * g i) =
      ∏ i ∈ s, f i + ε * ∑ i ∈ s, g i * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have he : ∑ i ∈ s, g i * ∏ j ∈ (insert a s).erase i, f j =
        f a * ∑ i ∈ s, g i * ∏ j ∈ s.erase i, f j := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hai : a ≠ i := fun h => ha (h ▸ hi)
      rw [erase_insert_of_ne hai, prod_insert (by simp [ha])]
      ring
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha, ih, he]
    linear_combination (g a * ∑ i ∈ s, g i * ∏ j ∈ s.erase i, f j) * hε

-- For a matrix depending only on `u / v`, a first-order change by a function of `u / v` times
-- `c u - c v` does not affect the permanent: averaging over translations cancels it.
private lemma permanent_perturb {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hG : IsUnit (Fintype.card G : S)) {ε : S} (hε : ε * ε = 0) (k h c : G → S) :
    permanent (fun u v : G => k (u / v) + ε * ((c u - c v) * h (u / v))) =
      permanent (fun u v : G => k (u / v)) := by
  simp only [permanent, prod_add_mul_of_sq_zero _ _ _ hε, sum_add_distrib, ← mul_sum]
  let W (σ : Equiv.Perm G) (i : G) : S := h (σ i / i) * ∏ j ∈ univ.erase i, k (σ j / j)
  have hW (σ : Equiv.Perm G) (i : G) : (c (σ i) - c i) * h (σ i / i) *
      ∏ j ∈ univ.erase i, k (σ j / j) = (c (σ i) - c i) * W σ i := mul_assoc ..
  simp only [hW]
  -- Conjugating by a translation leaves the weight unchanged.
  have hinv (t : G) : ∑ σ : Equiv.Perm G, ∑ i, (c (σ i) - c i) * W σ i =
      ∑ σ : Equiv.Perm G, ∑ i, (c (σ i * t) - c (i * t)) * W σ i := by
    symm
    apply Fintype.sum_equiv (Equiv.mulRight t).permCongr
    intro σ
    apply Fintype.sum_equiv (Equiv.mulRight t)
    intro i
    let τ : Equiv.Perm G := (Equiv.mulRight t).permCongr σ
    have hτ (j : G) : τ (j * t) = σ j * t := by simp [τ]
    have hp : ∏ j ∈ univ.erase i, k (σ j / j) = ∏ j ∈ univ.erase (i * t), k (τ j / j) := by
      apply prod_equiv (Equiv.mulRight t)
      · simp
      · intro j _
        simp only [Equiv.coe_mulRight, hτ, mul_div_mul_right_eq_div]
    change (c (σ i * t) - c (i * t)) * (h (σ i / i) * _) =
      (c (τ (i * t)) - c (i * t)) * (h (τ (i * t) / (i * t)) * _)
    rw [hτ, mul_div_mul_right_eq_div, hp]
    rfl
  have hz : (Fintype.card G : S) * ∑ σ : Equiv.Perm G, ∑ i, (c (σ i) - c i) * W σ i = 0 := by
    calc
      _ = ∑ t : G, ∑ σ : Equiv.Perm G, ∑ i, (c (σ i * t) - c (i * t)) * W σ i := by
        rw [← sum_congr rfl fun t _ => hinv t, sum_const, card_univ, nsmul_eq_mul]
      _ = ∑ σ : Equiv.Perm G, ∑ i, (∑ t, (c (σ i * t) - c (i * t))) * W σ i := by
        rw [sum_comm]
        refine sum_congr rfl fun σ _ => ?_
        rw [sum_comm]
        simp only [sum_mul]
      _ = 0 := by
        refine sum_eq_zero fun σ _ => sum_eq_zero fun i _ => ?_
        have ht (u : G) : ∑ t, c (u * t) = ∑ t, c t := Equiv.sum_comp (Equiv.mulLeft u) c
        rw [sum_sub_distrib, ht, ht, sub_self, zero_mul]
  rw [(hG.mul_right_eq_zero).mp hz, mul_zero, add_zero]

private lemma one_sub_mul_sum (m : ℕ) (r : S) :
    (1 - r) * ∑ k ∈ range m, (k : S) * r ^ k =
      ∑ k ∈ range m, r ^ k - 1 - ((m : S) - 1) * r ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, ih]
    push_cast
    ring

-- An integral polynomial representing `m * (1 + X ^ e) / (1 - X ^ e)` at `m`-th roots of unity.
private noncomputable def entryPoly (m e : ℕ) : ℤ[X] :=
  (1 + X ^ e) * -∑ k ∈ range m, (k : ℤ[X]) * (X ^ e) ^ k

private lemma aeval_entryPoly {m e : ℕ} {ω x : S} (hω : ω ^ m = 1) (hu : IsUnit (1 - ω ^ e))
    (hx : (1 - ω ^ e) * x = 1 + ω ^ e) : aeval ω (entryPoly m e) = m * x := by
  have h1 : (ω ^ e) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω, one_pow]
  have h0 : ∑ k ∈ range m, (ω ^ e) ^ k = 0 := by
    apply hu.mul_right_eq_zero.mp
    linear_combination -(geom_sum_mul (ω ^ e) m) - h1
  have h2 := one_sub_mul_sum m (ω ^ e)
  rw [h0, h1] at h2
  apply hu.mul_left_cancel
  simp only [entryPoly, map_mul, map_add, map_one, map_pow, aeval_X, map_neg, map_sum, map_natCast]
  linear_combination -(1 + ω ^ e) * h2 - m * hx

private lemma aeval_cyclotomic_eq_zero {m : ℕ} (hm : 0 < m) {ω : S} (hω : ω ^ m = 1)
    (hu : ∀ d, 0 < d → d < m → IsUnit (1 - ω ^ d)) : aeval ω (cyclotomic m ℤ) = 0 := by
  have h := congrArg (aeval ω) (prod_cyclotomic_eq_X_pow_sub_one hm ℤ)
  rw [← Nat.insert_self_properDivisors hm.ne', prod_insert Nat.self_notMem_properDivisors,
    map_mul, map_prod] at h
  simp only [map_sub, map_pow, aeval_X, map_one, hω, sub_self] at h
  refine (IsUnit.mul_left_eq_zero ?_).mp h
  rw [IsUnit.prod_iff]
  intro d hd
  rw [Nat.mem_properDivisors] at hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.1 hm
  have hdvd := map_dvd (aeval ω) (cyclotomic.dvd_X_pow_sub_one d ℤ)
  simp only [map_sub, map_pow, aeval_X, map_one] at hdvd
  exact isUnit_of_dvd_unit hdvd (by simpa using (hu d hd0 hd.2).neg)

-- The complex identity `conjecture1_holds`, transferred to a root of unity in a commutative ring.
private lemma permanent_of_root {S : Type} [CommRing S] {n : ℕ} (hn : 1 ≤ n) {ω : S}
    (hω : ω ^ (2 * n) = 1)
    (hu : ∀ d, 0 < d → d < 2 * n → IsUnit (1 - ω ^ d)) (hm : IsUnit ((2 * n : ℕ) : S))
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) S) (hdiag : ∀ i, A i i = 1)
    (hA : ∀ i j : Fin (2 * n), i ≠ j → (1 - ω ^ (i.val + (2 * n - j.val))) * A i j =
      1 + ω ^ (i.val + (2 * n - j.val))) : A.permanent = (a n : S) := by
  have hm0 : 0 < 2 * n := by omega
  let P : Matrix (Fin (2 * n)) (Fin (2 * n)) ℤ[X] := fun i j =>
    if i = j then ((2 * n : ℕ) : ℤ[X]) else entryPoly (2 * n) (i.val + (2 * n - j.val))
  -- Any specialisation of `P` is `2 * n` times the corresponding matrix of quotients.
  have hP {T : Type} [CommRing T] {ρ : T} (hρ : ρ ^ (2 * n) = 1)
      (hv : ∀ d, 0 < d → d < 2 * n → IsUnit (1 - ρ ^ d))
      (B : Matrix (Fin (2 * n)) (Fin (2 * n)) T) (hB1 : ∀ i, B i i = 1)
      (hB : ∀ i j : Fin (2 * n), i ≠ j → (1 - ρ ^ (i.val + (2 * n - j.val))) * B i j =
        1 + ρ ^ (i.val + (2 * n - j.val))) :
      aeval ρ P.permanent = ((2 * n : ℕ) : T) ^ (2 * n) * B.permanent := by
    have he (i j) : aeval ρ (P i j) = ((2 * n : ℕ) : T) * B i j := by
      by_cases h : i = j
      · subst j
        simp only [P, ↓reduceIte, map_natCast, hB1, mul_one]
      · simp only [P, h, ↓reduceIte]
        refine aeval_entryPoly hρ ?_ (hB i j h)
        have hne : i.val ≠ j.val := Fin.val_ne_of_ne h
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hv _ (by omega) (by omega)
        · rw [show i.val + (2 * n - j.val) = (i.val - j.val) + 2 * n by omega,
            pow_add, hρ, mul_one]
          exact hv _ (by omega) (by omega)
    calc
      _ = (((2 * n : ℕ) : T) • B).permanent := by
        simp only [permanent, map_sum, map_prod, he, Matrix.smul_apply, smul_eq_mul]
      _ = _ := by rw [permanent_smul, Fintype.card_fin]
  -- The identity holds at a complex primitive root, hence modulo the cyclotomic polynomial.
  have hζ := Complex.isPrimitiveRoot_exp (2 * n) hm0.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * n : ℕ))
  have hC : aeval ζ P.permanent = ((2 * n : ℕ) : ℂ) ^ (2 * n) * (a n : ℂ) := by
    have hv (d) (hd : 0 < d) (hd' : d < 2 * n) : IsUnit (1 - ζ ^ d) :=
      (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt hd.ne' hd').symm).isUnit
    rw [← conjecture1_holds n hn ζ hζ]
    refine hP hζ.pow_eq_one hv _ (fun i => ite_eq_left rfl) fun i j hij => ?_
    have he : ζ ^ (i.val - j.val : ℤ) = ζ ^ (i.val + (2 * n - j.val)) := by
      rw [← zpow_natCast, Nat.cast_add, Nat.cast_sub j.isLt.le,
        show (i.val : ℤ) + ((2 * n : ℕ) - j.val) = (i.val - j.val) + (2 * n : ℕ) by ring,
        zpow_add₀ (hζ.ne_zero hm0.ne'), zpow_natCast, hζ.pow_eq_one, mul_one]
    have hu0 : 1 - ζ ^ (i.val + (2 * n - j.val)) ≠ 0 := by
      rw [← he]
      refine sub_ne_zero.mpr fun h => hij (Fin.ext ?_)
      have h2 := (hζ.zpow_eq_one_iff_dvd _).mp h.symm
      have := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; omega)
      omega
    simp only [hij, ↓reduceIte, he]
    field_simp
  have hdvd : cyclotomic (2 * n) ℤ ∣ P.permanent - (((2 * n) ^ (2 * n) * a n : ℕ) : ℤ[X]) := by
    rw [cyclotomic_eq_minpoly hζ hm0]
    apply minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hm0)
    rw [map_sub, hC, map_natCast]
    push_cast
    ring
  have h0 := map_dvd (aeval ω) hdvd
  rw [aeval_cyclotomic_eq_zero hm0 hω hu, zero_dvd_iff, map_sub, hP hω hu A hdiag hA,
    map_natCast, Nat.cast_mul (_ ^ _), Nat.cast_pow, ← mul_sub] at h0
  exact sub_eq_zero.mp ((hm.pow _).mul_right_eq_zero.mp h0)

private lemma permanent_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) (M : Matrix β β S) :
    permanent (fun i j => M (e i) (e j)) = M.permanent := by
  apply Fintype.sum_equiv e.permCongr
  intro σ
  apply Fintype.prod_equiv e
  simp

/-- Characteristic matrix entries over `ZMod (p^2)`. -/
noncomputable def fEntry {p : ℕ} (i j : ℕ) : ZMod (p ^ 2) :=
  let R := ZMod (p ^ 2)
  if i = j then
    1
  else
    let iInt : ℤ := i
    let jInt : ℤ := j
    let num : R := (iInt + jInt : ℤ)
    let den : R := (iInt - jInt : ℤ)
    num * den⁻¹

/-- The permanent over `ZMod (p^2)` matches the sequence. -/
def conjecture2 : Prop :=
  ∀ (p : ℕ) (_hp : p.Prime) (_h_odd : p ≠ 2),
    let N : ℕ := p - 1
    let R := ZMod (p ^ 2)
    let Idx := Fin N
    let M : Matrix Idx Idx R := fun i j => fEntry (i.val + 1) (j.val + 1)
    (M.permanent : R) = (a ((p - 1) / 2) : R)

set_option linter.style.longLine false in
/--
Claimed to hold (unrefereed): conjecture1 = She-Sun-Xia (arXiv:2208.12167v2) application: for zeta a primitive
2n-th root of unity, sum_tau prod_{tau(j)!=j} (1+zeta^{j-tau(j)})/(1-zeta^{j-tau(j)}) =
((2n-1)!!)^2, i.e. the permanent with diagonal 1; Lean uses 0-based indices
(difference-invariant) and integer exponent i-j. conjecture2 = Yang-Zhang arXiv:2605.19502v3
Proposition 18: per(I_{p-1}+R_p) = ((p-2)!!)^2 mod p^2, R_p off-diagonal (i+j)/(i-j), i.e.
diagonal 1, indices 1..p-1; a((p-1)/2) = ((p-2)!!)^2. OEIS A001818 (edited Jul 2026) records
both conjectures proved. Both hold. This records external mathematics; no external Lean proof
was replayed or imported by this migration. This target is claimed to hold (unrefereed): Target conjecture2 is claimed to hold.
conjecture1 = She-Sun-Xia (arXiv:2208.12167v2) application: for zeta a primitive 2n-th root of
unity, sum_tau prod_{tau(j)!=j} (1+zeta^{j-tau(j)})/(1-zeta^{j-tau(j)}) = ((2n-1)!!)^2, i.e. the
permanent with diagonal 1; Lean uses 0-based indices (difference-invariant) and integer exponent
i-j. conjecture2 = Yang-Zhang arXiv:2605.19502v3 Proposition 18: per(I_{p-1}+R_p) = ((p-2)!!)^2
mod p^2, R_p off-diagonal (i+j)/(i-j), i.e. diagonal 1, indices 1..p-1; a((p-1)/2) =
((p-2)!!)^2. OEIS A001818 (edited Jul 2026) records both conjectures proved. Both hold. Source:
Y.-F. She, Z.-W. Sun, W. Xia, A novel permanent identity with applications, arXiv:2208.12167v2,
https://arxiv.org/abs/2208.12167; Y. Yang and Y. Zhang, Sun-type determinant and permanent
congruences, arXiv:2605.19502v3, Proposition 18, https://arxiv.org/abs/2605.19502v3; OEIS
A001818, https://oeis.org/A001818. Moved from `OpenConjectures/NumberTheory/OeisA001818`.
-/
public theorem conjecture2_holds : conjecture2 := by
  intro p hp hodd
  dsimp only
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain ⟨n, hn⟩ : ∃ n, p - 1 = 2 * n := (hp.even_sub_one hodd).exists_two_nsmul _ |>.imp (by simp)
  have hp2 := hp.two_le
  have hn1 : 1 ≤ n := by omega
  rw [show (p - 1) / 2 = n by omega]
  let π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  have hunit (y : ZMod (p ^ 2)) (hy : π y ≠ 0) : IsUnit y := by
    rw [← ZMod.natCast_zmod_val y, map_natCast, Ne, ZMod.natCast_eq_zero_iff] at hy
    rw [← ZMod.natCast_zmod_val y]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp two_pos).mpr hy
  have hker (y : ZMod (p ^ 2)) (hy : π y = 0) : (p : ZMod (p ^ 2)) ∣ y := by
    rw [← ZMod.natCast_zmod_val y, map_natCast, ZMod.natCast_eq_zero_iff] at hy
    rw [← ZMod.natCast_zmod_val y]
    exact Nat.cast_dvd_cast hy
  have hpp : (p : ZMod (p ^ 2)) * p = 0 := by
    rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]
  -- `x u` is the least positive representative, and `ω u` the Teichmüller representative.
  let x (u : (ZMod p)ˣ) : ZMod (p ^ 2) := ((u : ZMod p).val : ZMod (p ^ 2))
  have hx (u) : π (x u) = u := by simp only [x, map_natCast, ZMod.natCast_zmod_val]
  have hpow {y z : ZMod (p ^ 2)} (h : π y = π z) : y ^ p = z ^ p := by
    have h1 := dvd_sub_pow_of_dvd_sub (hker (y - z) (by rw [map_sub, h, sub_self])) 1
    rwa [one_add_one_eq_two, ← Nat.cast_pow, ZMod.natCast_self, zero_dvd_iff, pow_one,
      sub_eq_zero] at h1
  let ω : (ZMod p)ˣ →* ZMod (p ^ 2) :=
    { toFun u := x u ^ p
      map_one' := by rw [hpow (z := 1) (by rw [hx, map_one, Units.val_one]), one_pow]
      map_mul' u v := by
        rw [← mul_pow]
        exact hpow (by rw [map_mul, hx, hx, hx, Units.val_mul]) }
  have hω (u) : π (ω u) = u := by
    change π (x u ^ p) = u
    rw [map_pow, hx, ZMod.pow_card]
  have hω1 {u} (hu : u ≠ 1) : IsUnit (ω u - 1) := by
    apply hunit
    rw [map_sub, hω, map_one, sub_ne_zero]
    exact fun h => hu (Units.ext h)
  have hcard : Fintype.card (ZMod p)ˣ = 2 * n := by rw [ZMod.card_units, hn]
  have hcardU : IsUnit ((2 * n : ℕ) : ZMod (p ^ 2)) := by
    refine (ZMod.isUnit_natCast_iff_not_dvd_pow hp two_pos).mpr fun h => ?_
    have := Nat.le_of_dvd (by omega) h
    omega
  let K (t : (ZMod p)ˣ) : ZMod (p ^ 2) := if t = 1 then 1 else (ω t + 1) * (ω t - 1)⁻¹
  let H (t : (ZMod p)ˣ) : ZMod (p ^ 2) := if t = 1 then 0 else -2 * ω t * (ω t - 1)⁻¹ ^ 2
  -- Each representative is a first-order perturbation of its Teichmüller representative.
  have hc (u) : ∃ c, x u = ω u * (1 + p * c) := by
    obtain ⟨z, hz⟩ := hker (x u - ω u) (by rw [map_sub, hx, hω, sub_self])
    have hi : ω u * ω u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    exact ⟨ω u⁻¹ * z, by linear_combination hz - p * z * hi⟩
  choose c hc using hc
  have hentry (u v : (ZMod p)ˣ) (huv : u ≠ v) : (x u + x v) * (x u - x v)⁻¹ =
      K (u / v) + p * ((c u - c v) * H (u / v)) := by
    have ht : u / v ≠ 1 := div_ne_one.mpr huv
    have hs := ZMod.mul_inv_of_unit _ (hω1 ht)
    have hu : ω u = ω (u / v) * ω v := by rw [← map_mul, div_mul_cancel]
    have hd : IsUnit (x u - x v) := by
      apply hunit
      rw [map_sub, hx, hx, sub_ne_zero]
      exact fun h => huv (Units.ext h)
    have hd' := ZMod.mul_inv_of_unit _ hd
    apply hd.mul_left_cancel
    rw [mul_left_comm, hd', mul_one]
    simp only [K, H, ht, ↓reduceIte]
    rw [hc u, hc v, hu]
    linear_combination
      -ω v * ((ω (u / v) + 1) - 2 * p * (c u - c v) * ω (u / v) * (ω (u / v) - 1)⁻¹ +
        p * (ω (u / v) * c u + c v)) * hs +
      2 * ω v * (c u - c v) * (ω (u / v) * c u - c v) * ω (u / v) * (ω (u / v) - 1)⁻¹ ^ 2 * hpp
  -- Move from the integers `1, ..., p - 1` to the unit group and discard the perturbation.
  have hcop (i : Fin (p - 1)) : (i.val + 1).Coprime p :=
    (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm
  let f₁ (i : Fin (p - 1)) : (ZMod p)ˣ := ZMod.unitOfCoprime (i.val + 1) (hcop i)
  have hf₁ (i) : (f₁ i : ZMod p).val = i.val + 1 := by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (by omega)]
  have hb₁ : Function.Bijective f₁ := by
    refine (Fintype.bijective_iff_injective_and_card f₁).mpr ⟨fun i j h => Fin.ext ?_, ?_⟩
    · have := hf₁ i
      rw [h, hf₁] at this
      omega
    · rw [Fintype.card_fin, ZMod.card_units]
  let e₁ := Equiv.ofBijective f₁ hb₁
  have hM : (fun i j : Fin (p - 1) => (fEntry (i.val + 1) (j.val + 1) : ZMod (p ^ 2))) =
      fun i j => K (e₁ i / e₁ j) + p * ((c (e₁ i) - c (e₁ j)) * H (e₁ i / e₁ j)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [fEntry, K]
    · have hij : i.val + 1 ≠ j.val + 1 := by simpa [Fin.ext_iff] using h
      rw [← hentry _ _ (e₁.injective.ne h)]
      simp only [fEntry, hij, ↓reduceIte, x, e₁, Equiv.ofBijective_apply, hf₁]
      push_cast
      rfl
  rw [hM, permanent_reindex e₁ (fun u v => K (u / v) + p * ((c u - c v) * H (u / v))),
    permanent_perturb (hcard ▸ hcardU) hpp]
  have hT : permanent (fun u v => K (u / v)) = permanent (fun u v => K (v / u)) :=
    (permanent_transpose _).symm
  rw [hT]
  -- Enumerate the unit group by powers of a generator.
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = 2 * n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  have hg1 : g ^ (2 * n) = 1 := hord ▸ pow_orderOf_eq_one g
  have hb₂ : Function.Bijective fun i : Fin (2 * n) => g ^ i.val := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h => Fin.ext ?_, ?_⟩
    · exact pow_injOn_Iio_orderOf (by simp [hord]) (by simp [hord]) h
    · rw [Fintype.card_fin, hcard]
  rw [← permanent_reindex (Equiv.ofBijective _ hb₂) (fun u v => K (v / u))]
  apply permanent_of_root hn1 (ω := ω g) (by rw [← map_pow, hg1, map_one])
  · intro d hd hd'
    rw [← neg_sub, ← map_pow]
    exact (hω1 (pow_ne_one_of_lt_orderOf hd.ne' (hord ▸ hd'))).neg
  · exact hcardU
  · intro i
    simp [K]
  · intro i j hij
    have ht : g ^ j.val / g ^ i.val ≠ 1 :=
      div_ne_one.mpr fun h => hij (hb₂.injective h.symm)
    have hr : ω (g ^ j.val / g ^ i.val) * ω g ^ (i.val + (2 * n - j.val)) = 1 := by
      rw [← map_pow, ← map_mul, div_mul_eq_mul_div, ← pow_add,
        show j.val + (i.val + (2 * n - j.val)) = 2 * n + i.val by omega, pow_add, hg1, one_mul,
        div_self', map_one]
    have hs := ZMod.mul_inv_of_unit _ (hω1 ht)
    simp only [Equiv.ofBijective_apply, K, ht, ↓reduceIte]
    linear_combination (1 + ω g ^ (i.val + (2 * n - j.val))) * hs -
      2 * (ω (g ^ j.val / g ^ i.val) - 1)⁻¹ * hr

end MathlibExt.NumberTheory.OeisA001818Wanted
