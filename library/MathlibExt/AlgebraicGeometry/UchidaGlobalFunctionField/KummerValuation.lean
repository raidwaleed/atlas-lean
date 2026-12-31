/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Valuation subrings in a Kummer extension

Let `ℓ` be a prime and `A` a valuation subring of a field `E` such that `1 + x` is an `ℓ`-th power
for every nonzero `x` of the maximal ideal of `A`, and let `α ^ ℓ` be an element of `E` that is not
an `ℓ`-th power in `E`. Then any two valuation subrings of a field containing `E` and `α` that lie
over `A` agree on the elements `∑ i < ℓ, a i * α ^ i` with `a i ∈ E`.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

variable {E L : Type*} [Field E] [Field L] [Algebra E L]

/-- If the valuation subring `B` of `L` restricts to the valuation subring `A` of `E`, then the
valuation of `A` is equivalent to the restriction to `E` of the valuation of `B`. -/
private theorem isEquiv_comap (B : ValuationSubring L) {A : ValuationSubring E}
    (hB : B.comap (algebraMap E L) = A) :
    A.valuation.IsEquiv (B.valuation.comap (algebraMap E L)) :=
  Valuation.isEquiv_iff_val_le_one.mpr fun {x} => by
    rw [A.valuation_le_one_iff, Valuation.comap_apply, B.valuation_le_one_iff, ← hB]
    rfl

/-- Let `ℓ` be a prime, `v` a valuation on `E`, and `x` a nonzero element of `E` whose value is not
the `ℓ`-th power of the value of an element of `E`. For nonzero `a` and `b` in `E` and distinct
`i, j < ℓ`, the elements `a ^ ℓ * x ^ i` and `b ^ ℓ * x ^ j` have different values. -/
private theorem valuation_ne_of_ramified {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (v : Valuation E Γ) {x : E} (hx0 : x ≠ 0) (hram : ∀ y : E, v x ≠ v y ^ ℓ)
    {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) {i j : ℕ} (hij : i ≠ j) (hi : i < ℓ) (hj : j < ℓ) :
    v (a ^ ℓ * x ^ i) ≠ v (b ^ ℓ * x ^ j) := by
  wlog hlt : i < j generalizing i j a b
  · exact (this hb ha hij.symm hj hi (by omega)).symm
  intro heq
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  -- `k + 1` is invertible modulo `ℓ`
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (Nat.coprime_of_lt_prime (n := k + 1) (by omega) (by omega) hℓ).symm hℓ.one_lt
  have hkm := Nat.div_add_mod ((k + 1) * m) ℓ
  rw [hm] at hkm
  generalize (k + 1) * m / ℓ = n at hkm
  have hvx := v.ne_zero_iff.mpr hx0
  have hk : v x ^ (k + 1) = (v a / v b) ^ ℓ := by
    rw [div_pow, eq_div_iff (pow_ne_zero _ (v.ne_zero_iff.mpr hb))]
    refine mul_right_cancel₀ (pow_ne_zero i hvx) ?_
    simp only [map_mul, map_pow] at heq
    rw [heq, add_assoc, add_comm i, pow_add _ (k + 1), mul_left_comm, mul_assoc]
  apply hram ((a / b) ^ m / x ^ n)
  rw [map_div₀, map_pow, map_div₀, map_pow, div_pow, pow_right_comm, ← hk, ← pow_mul, ← pow_mul,
    ← hkm, eq_div_iff (pow_ne_zero _ hvx), pow_succ', mul_comm ℓ]

/-- Let `ℓ` be a prime, `B` a valuation subring of `L` that restricts to the valuation subring `A`
of `E`, and `α` an element of `L` whose `ℓ`-th power is the image of a nonzero `x` in `E`. If the
`A`-value of `x` is not the `ℓ`-th power of the `A`-value of an element of `E`, then
`∑ i < ℓ, a i * α ^ i` lies in `B` exactly when `a i ^ ℓ * x ^ i` lies in `A` for all `i < ℓ`. -/
private theorem mem_iff_of_ramified {ℓ : ℕ} (hℓ : ℓ.Prime) (B : ValuationSubring L)
    {A : ValuationSubring E} (hB : B.comap (algebraMap E L) = A) {α : L} {x : E}
    (hx : α ^ ℓ = algebraMap E L x) (hx0 : x ≠ 0)
    (hram : ∀ y : E, A.valuation x ≠ A.valuation y ^ ℓ) (a : ℕ → E) :
    (∑ i ∈ Finset.range ℓ, algebraMap E L (a i) * α ^ i) ∈ B ↔
      ∀ i < ℓ, a i ^ ℓ * x ^ i ∈ A := by
  have hAB := isEquiv_comap B hB
  set t : ℕ → L := fun i => algebraMap E L (a i) * α ^ i with ht
  have htpow : ∀ i, B.valuation (t i) ^ ℓ =
      B.valuation.comap (algebraMap E L) (a i ^ ℓ * x ^ i) := fun i => by
    rw [Valuation.comap_apply, map_mul (algebraMap E L), map_pow (algebraMap E L),
      map_pow (algebraMap E L), ← hx, pow_right_comm, ← mul_pow, map_pow]
  have hterm : ∀ i, B.valuation (t i) ≤ 1 ↔ a i ^ ℓ * x ^ i ∈ A := fun i => by
    rw [← A.valuation_le_one_iff, hAB.le_one_iff_le_one, ← htpow, pow_le_one_iff hℓ.ne_zero]
  refine ⟨fun hz i hi => (hterm i).mp ?_, fun h => sum_mem fun i hi =>
    (B.valuation_le_one_iff _).mp ((hterm i).mpr (h i (Finset.mem_range.mp hi)))⟩
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.range ℓ)
    (fun i => B.valuation (t i)) ⟨0, Finset.mem_range.mpr hℓ.pos⟩
  have hij := hjmax i (Finset.mem_range.mpr hi)
  by_cases h0 : t j = 0
  · rw [h0, map_zero] at hij
    exact hij.trans zero_le
  have ha : ∀ i, t i ≠ 0 → a i ≠ 0 := fun i hi h => hi (by simp [ht, h])
  refine hij.trans ?_
  rw [← Valuation.map_sum_eq_of_lt _ hj fun i' hi' => ?_]
  · exact (B.valuation_le_one_iff _).mpr hz
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hi'
  refine (hjmax i' hi'.1).lt_of_ne fun h => ?_
  have hi0 : t i' ≠ 0 := by rwa [← B.valuation.ne_zero_iff, h, B.valuation.ne_zero_iff]
  exact valuation_ne_of_ramified hℓ A.valuation hx0 hram (ha _ hi0) (ha _ h0) hi'.2
    (Finset.mem_range.mp hi'.1) (Finset.mem_range.mp hj)
    (hAB.eq_iff.mpr (by rw [← htpow, ← htpow, h]))

open Polynomial in
/-- Let `ℓ` be a prime, `B` a valuation subring of `L` that restricts to the valuation subring `A`
of `E`, and `β` an element of `B` whose `ℓ`-th power is the image of an element `u` of `A`. Suppose
`u - c ^ ℓ` has `A`-value less than one for no `c` in `A`. If the `c i` lie in `A` and
`∑ i < ℓ, c i * β ^ i` has `B`-value less than one, then `c i` has `A`-value less than one for all
`i < ℓ`. -/
private theorem valuation_lt_one_of_residue {ℓ : ℕ} (hℓ : ℓ.Prime) (B : ValuationSubring L)
    {A : ValuationSubring E} (hB : B.comap (algebraMap E L) = A) {β : B} {u : A}
    (hu : (β : L) ^ ℓ = algebraMap E L u) (hres : ∀ c : A, ¬ A.valuation (u - c ^ ℓ : E) < 1)
    (c : ℕ → A) (hsum : B.valuation (∑ i ∈ Finset.range ℓ, algebraMap E L (c i) * β ^ i) < 1) :
    ∀ i < ℓ, A.valuation (c i) < 1 := by
  have hAB := isEquiv_comap B hB
  let ι : A →+* B := (algebraMap E L).restrict A B fun a ha => by rwa [← hB] at ha
  have hιloc : IsLocalHom ι := ⟨fun a ha => (A.valuation_eq_one_iff a).mpr
    (hAB.eq_one_iff_eq_one.mpr ((B.valuation_eq_one_iff _).mp ha))⟩
  let : Algebra (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B) :=
    (IsLocalRing.ResidueField.map ι).toAlgebra
  set γ := IsLocalRing.residue B β
  set ū := IsLocalRing.residue A u
  have hγ : γ ^ ℓ = algebraMap _ _ ū := by
    change γ ^ ℓ = IsLocalRing.residue B (ι u)
    rw [← map_pow]
    exact congrArg _ (Subtype.ext hu)
  have hirr : Irreducible (X ^ ℓ - C ū) := by
    refine irreducible_X_pow_sub_C_of_prime hℓ fun b hb => ?_
    obtain ⟨c', rfl⟩ := IsLocalRing.residue_surjective b
    refine hres c' ((A.valuation_lt_one_iff (u - c' ^ ℓ)).mp ?_)
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, hb, sub_self]
  have hmin : X ^ ℓ - C ū = minpoly (IsLocalRing.ResidueField A) γ :=
    minpoly.eq_of_irreducible_of_monic hirr (by simp [hγ]) (monic_X_pow_sub_C ū hℓ.ne_zero)
  -- the polynomial `P = ∑ c̄ i X ^ i`
  set P : (IsLocalRing.ResidueField A)[X] :=
    ∑ i ∈ Finset.range ℓ, C (IsLocalRing.residue A (c i)) * X ^ i
  have hPcoeff : ∀ m, P.coeff m = if m < ℓ then IsLocalRing.residue A (c m) else 0 := fun m => by
    simp [P, coeff_X_pow]
  have hPdeg : P.degree < (X ^ ℓ - C ū).degree := by
    rw [degree_X_pow_sub_C hℓ.pos, degree_lt_iff_coeff_zero]
    intro m hm
    rw [hPcoeff, ite_eq_right (not_lt.mpr hm)]
  have hPeval : aeval γ P = 0 := by
    have hsumB : (∑ i ∈ Finset.range ℓ, ι (c i) * β ^ i : B) ∈ IsLocalRing.maximalIdeal B := by
      rw [B.valuation_lt_one_iff]
      push_cast
      exact hsum
    rw [← (IsLocalRing.residue_eq_zero_iff _).mpr hsumB]
    simp only [P, map_sum, map_mul, aeval_C, aeval_X, map_pow]
    rfl
  have hP0 := eq_zero_of_dvd_of_degree_lt (hmin ▸ minpoly.dvd _ γ hPeval) hPdeg
  intro i hi
  rw [← A.valuation_lt_one_iff, ← IsLocalRing.residue_eq_zero_iff]
  simpa [hP0, hi] using (hPcoeff i).symm

/-- Let `ℓ` be a prime, `B` a valuation subring of `L` that restricts to the valuation subring `A`
of `E`, and `β` an element of `L` whose `ℓ`-th power is the image of an element `u` of `A`. Suppose
`u - c ^ ℓ` has `A`-value less than one for no `c` in `A`. Then `∑ i < ℓ, b i * β ^ i`, with `b i`
in `E`, lies in `B` exactly when `b i` lies in `A` for all `i < ℓ`. -/
private theorem mem_iff_of_unramified {ℓ : ℕ} (hℓ : ℓ.Prime) (B : ValuationSubring L)
    {A : ValuationSubring E} (hB : B.comap (algebraMap E L) = A) {β : L} {u : A}
    (hu : β ^ ℓ = algebraMap E L u) (hres : ∀ c : A, ¬ A.valuation (u - c ^ ℓ : E) < 1)
    (b : ℕ → E) :
    (∑ i ∈ Finset.range ℓ, algebraMap E L (b i) * β ^ i) ∈ B ↔ ∀ i < ℓ, b i ∈ A := by
  have hAB := isEquiv_comap B hB
  have hmemA : ∀ e ∈ A, algebraMap E L e ∈ B := fun e he => by rwa [← hB] at he
  have hβB : β ∈ B := by
    rw [← B.valuation_le_one_iff, ← pow_le_one_iff hℓ.ne_zero, ← map_pow, hu,
      B.valuation_le_one_iff]
    exact hmemA u u.2
  refine ⟨fun hz i hi => ?_, fun h => sum_mem fun i hi =>
    mul_mem (hmemA _ (h i (Finset.mem_range.mp hi))) (pow_mem hβB _)⟩
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.range ℓ)
    (fun i => A.valuation (b i)) ⟨0, Finset.mem_range.mpr hℓ.pos⟩
  rw [← A.valuation_le_one_iff]
  refine (hjmax i (Finset.mem_range.mpr hi)).trans (not_lt.mp fun hj1 => ?_)
  have hbj0 : b j ≠ 0 := A.valuation.ne_zero_iff.mp (zero_lt_one.trans hj1).ne'
  choose! c hc using fun i (hi : i ∈ Finset.range ℓ) => show ∃ c : A, (c : E) = b i / b j from
    ⟨⟨_, (A.valuation_le_one_iff _).mp
      ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ (hjmax i hi) zero_le))⟩, rfl⟩
  have hsum : ∑ i ∈ Finset.range ℓ, algebraMap E L (c i) * β ^ i =
      (∑ i ∈ Finset.range ℓ, algebraMap E L (b i) * β ^ i) * algebraMap E L (b j)⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hc i hi, div_eq_mul_inv, map_mul]
    ring
  have hlt := valuation_lt_one_of_residue hℓ B hB (β := ⟨β, hβB⟩) hu hres c (by
    rw [hsum, map_mul]
    refine (mul_le_of_le_one_left' ((B.valuation_le_one_iff _).mpr hz)).trans_lt
      (hAB.lt_one_iff_lt_one.mp ?_)
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hj1) j (Finset.mem_range.mp hj)
  rw [hc j hj, div_self hbj0, map_one] at hlt
  exact lt_irrefl _ hlt

-- Let `ℓ` be a prime such that `1 + x` is an `ℓ`-th power in `E` for every nonzero `x` of the
-- maximal ideal of `A`, and let `α ^ ℓ` be an element of `E` that is not an `ℓ`-th power in `E`.
-- Then valuation subrings lying over `A` agree on the sums `∑ i < ℓ, a i * α ^ i` with `a i ∈ E`.
theorem mem_iff_mem_of_kummer {ℓ : ℕ} (hℓ : ℓ.Prime) {A : ValuationSubring E}
    (hA : ∀ x : E, x⁻¹ ∉ A → ∃ y : E, y ^ ℓ = 1 + x) {α : L} {x : E}
    (hx : α ^ ℓ = algebraMap E L x) (hxn : ∀ y : E, y ^ ℓ ≠ x) (B₁ B₂ : ValuationSubring L)
    (h₁ : B₁.comap (algebraMap E L) = A) (h₂ : B₂.comap (algebraMap E L) = A) (a : ℕ → E) :
    (∑ i ∈ Finset.range ℓ, algebraMap E L (a i) * α ^ i) ∈ B₁ ↔
      (∑ i ∈ Finset.range ℓ, algebraMap E L (a i) * α ^ i) ∈ B₂ := by
  have hx0 : x ≠ 0 := fun h => hxn 0 (by rw [h, zero_pow hℓ.ne_zero])
  by_cases hram : ∀ y : E, A.valuation x ≠ A.valuation y ^ ℓ
  · rw [mem_iff_of_ramified hℓ B₁ h₁ hx hx0 hram, mem_iff_of_ramified hℓ B₂ h₂ hx hx0 hram]
  push Not at hram
  obtain ⟨y, hy⟩ := hram
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow hℓ.ne_zero, map_eq_zero] at hy
    exact hx0 hy
  have hvu : A.valuation (x / y ^ ℓ) = 1 := by
    rw [map_div₀, map_pow, hy, div_self (pow_ne_zero _ (A.valuation.ne_zero_iff.mpr hy0))]
  lift x / y ^ ℓ to A using (A.valuation_le_one_iff _).mp hvu.le with u hudef
  have hxy : x = u * y ^ ℓ := by rw [hudef, div_mul_cancel₀ _ (pow_ne_zero _ hy0)]
  have hfy : algebraMap E L y ≠ 0 := (map_ne_zero _).mpr hy0
  have hu : (α / algebraMap E L y) ^ ℓ = algebraMap E L u := by
    rw [hudef, div_pow, hx, map_div₀, map_pow]
  have hres : ∀ c : A, ¬ A.valuation (u - c ^ ℓ : E) < 1 := fun c hlt => by
    have hwc : A.valuation ((c : E) ^ ℓ) = 1 := by
      rw [← hvu]
      exact Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, hvu])
    have hc0 : (c : E) ^ ℓ ≠ 0 := A.valuation.ne_zero_iff.mp (hwc ▸ one_ne_zero)
    have hcu : (u : E) - c ^ ℓ ≠ 0 := fun h =>
      hxn (c * y) (by rw [mul_pow, ← sub_eq_zero.mp h, hxy])
    obtain ⟨z, hz⟩ := hA ((u - c ^ ℓ) / c ^ ℓ) (by
      rw [← A.valuation_le_one_iff, map_inv₀, map_div₀, hwc, div_one, not_le]
      exact one_lt_inv_iff₀.mpr ⟨(Valuation.pos_iff _).mpr hcu, hlt⟩)
    apply hxn (z * c * y)
    rw [mul_pow, mul_pow, hz, hxy]
    field_simp
    ring
  have hsum : ∑ i ∈ Finset.range ℓ, algebraMap E L (a i) * α ^ i =
      ∑ i ∈ Finset.range ℓ, algebraMap E L (a i * y ^ i) * (α / algebraMap E L y) ^ i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, div_pow]
    field_simp
  rw [hsum, mem_iff_of_unramified hℓ B₁ h₁ hu hres, mem_iff_of_unramified hℓ B₂ h₂ hu hres]

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
