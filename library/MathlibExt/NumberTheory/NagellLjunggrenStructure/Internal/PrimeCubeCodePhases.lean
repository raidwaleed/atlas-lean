/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeCubeLift
public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PureValue
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.Tactic.Choose

noncomputable section
open scoped NumberField ComplexConjugate
open NumberField IsCyclotomicExtension Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

variable {p l X W : ℕ} [Fact p.Prime] [Fact l.Prime] {K : Type*} [Field K] [NumberField K]
  {ζ : K} {U : code p l → K}

private lemma enumerate [IsCyclotomicExtension {p} ℚ K] (hz : IsPrimitiveRoot ζ p) :
    ∃ σ : Idx p ≃ (K →+* ℂ), ∀ i x, σ (-i) x = conj (σ i x) := by
  let ψ := (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom
  have hi := Polynomial.cyclotomic.irreducible_rat (n := p) (NeZero.pos p)
  let τ (i : Idx p) := (autEquivPow K hi).symm i
  let f (i : Idx p) := ψ.comp (τ i).toAlgHom.toRingHom
  have hf (i : Idx p) : f i ζ = ψ (ζ ^ (i : ZMod p).val) := by
    change ψ (τ i ζ) = _
    rw [autEquivPow_apply_of_pow_eq_one K hi (τ i) hz.pow_eq_one]
    simp [τ]
  have hinj : Function.Injective f := by
    intro i j h
    have hζ := congrArg (fun σ : K →+* ℂ => σ ζ) h
    simp only [hf, ψ.injective.eq_iff] at hζ
    exact idx_inj (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hζ)
  have hcard : Fintype.card (Idx p) = Fintype.card (K →+* ℂ) := by
    rw [NumberField.Embeddings.card, Rat.finrank p K, Nat.totient_prime Fact.out, ZMod.card_units]
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩), ?_⟩
  intro i x
  have he : (f (-i)).toRatAlgHom = ((starRingEnd ℂ).comp (f i)).toRatAlgHom := by
    apply (hz.powerBasis ℚ).algHom_ext
    rw [hz.powerBasis_gen ℚ]
    change f (-i) ζ = conj (f i ζ)
    rw [hf, hf, idx_pow_neg hz, map_inv₀]
    apply Complex.inv_eq_conj
    rw [map_pow, norm_pow, (hz.map_of_injective ψ.injective).norm'_eq_one (NeZero.ne p), one_pow]
  exact DFunLike.congr_fun he x

private lemma exp_inj {ω : ℂ} (hw : IsPrimitiveRoot ω l) :
    Function.Injective (fun a : ZMod l => ω ^ a.val) :=
  fun _ _ h => ZMod.val_injective l (hw.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)

private lemma exp_add {ω : ℂ} (hw : IsPrimitiveRoot ω l) (a b : ZMod l) :
    ω ^ (a + b).val = ω ^ a.val * ω ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  exact pow_eq_pow_of_modEq (by unfold Nat.ModEq; rw [Nat.mod_mod]) hw.pow_eq_one

-- Record an l-th root of unity by its discrete exponent modulo l.
omit [Fact p.Prime] in
private lemma linear_phase {ω : ℂ} (hw : IsPrimitiveRoot ω l)
    (F : code p l → ℂ) (hpow : ∀ x, F x ^ l = 1)
    (hadd : ∀ x y, F (x + y) = F x * F y) :
    ∃ f : code p l →ₗ[ZMod l] ZMod l, ∀ e, F e = ω ^ (f e).val := by
  have h (x : code p l) : ∃ a : ZMod l, F x = ω ^ a.val := by
    obtain ⟨n, hn, hne⟩ := hw.eq_pow_of_pow_eq_one (hpow x)
    exact ⟨n, by rw [ZMod.val_natCast_of_lt hn, hne]⟩
  choose f hf using h
  have hlin (x y : code p l) : f (x + y) = f x + f y := by
    apply exp_inj hw
    dsimp only
    rw [exp_add hw, ← hf, ← hf, ← hf, hadd]
  exact ⟨(AddMonoidHom.mk' f hlin).toZModLinearMap l, hf⟩

private def branch (ψ : K →+* ℂ) (X : ℕ) (ζ : K) (e : code p l) : ℂ :=
  value l (fun i : Idx p => ψ (ζ ^ (i : ZMod p).val)) (digit e) (X : ℂ)⁻¹

omit [NumberField K] in
private lemma inside (ψ : K →+* ℂ) (hx : 2 ≤ X) (hz : IsPrimitiveRoot ζ p) (i : Idx p) :
    ‖ψ (ζ ^ (i : ZMod p).val) * (X : ℂ)⁻¹‖ < 1 := by
  rw [norm_mul, map_pow, norm_pow, (hz.map_of_injective ψ.injective).norm'_eq_one (NeZero.ne p),
    one_pow, one_mul, norm_inv, Complex.norm_natCast]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < X by omega))

omit [NumberField K] [Fact l.Prime] in
private lemma branch_ne (ψ : K →+* ℂ) (hx : 2 ≤ X) (hz : IsPrimitiveRoot ζ p) (e : code p l) :
    branch ψ X ζ e ≠ 0 := value_ne_zero l _ (inside ψ hx hz)

-- Total degree zero removes all copies of X in the scaled product.
omit [NumberField K] in
private lemma scaled (ψ : K →+* ℂ) (hx : 2 ≤ X) (ζ : K) (f : Idx p → ℤ)
    (hf : ∑ i, f i = 0) :
    (∏ i : Idx p, (1 - ψ (ζ ^ (i : ZMod p).val) * (X : ℂ)⁻¹) ^ f i) = ψ (rad X ζ f) := by
  have hx0 : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h (a : K) : 1 - ψ a * (X : ℂ)⁻¹ = ψ ((X : K) - a) * (X : ℂ)⁻¹ := by
    rw [map_sub, map_natCast, sub_mul, mul_inv_cancel₀ hx0]
  simp only [h, mul_zpow, prod_mul_distrib, degree_zero_prod (inv_ne_zero hx0) _ hf,
    mul_one, rad, map_prod, map_zpow₀]

private def residual (ψ : K →+* ℂ) (X : ℕ) (ζ : K) (U : code p l → K) (e : code p l) :=
  ψ (U e) / branch ψ X ζ e

omit [NumberField K] in
private lemma residual_pow (hl : Odd l) (hx : 2 ≤ X) (hz : IsPrimitiveRoot ζ p)
    (hu : ∀ e, U e ^ l = rad X ζ (digit e)) (ψ : K →+* ℂ) (e : code p l) :
    residual ψ X ζ U e ^ l = 1 := by
  rw [residual, div_pow, div_eq_one_iff_eq (pow_ne_zero _ (branch_ne ψ hx hz e)),
    ← map_pow, hu, branch, value_pow (NeZero.ne l), scaled ψ hx ζ _ (digit_sum hl e)]

-- The two choices of roots have the same integer carry; it cancels in their ratio.
private lemma residual_add [IsCyclotomicExtension {p} ℚ K]
    (hl : Odd l) (hlc : l.Coprime (2 * p)) (hx : 2 ≤ X) (hz : IsPrimitiveRoot ζ p)
    (hu : ∀ e, U e ^ l = rad X ζ (digit e)) (ψ : K →+* ℂ) (e e' : code p l) :
    residual ψ X ζ U (e + e') = residual ψ X ζ U e * residual ψ X ζ U e' := by
  obtain ⟨c, hc⟩ := digit_carry (l := l) (digit e + digit e') (digit (e + e'))
    (by simp [digit_cast])
  have hcsum : ∑ i, c i = 0 := by
    have heq := sum_congr (s₁ := univ) rfl fun i _ => hc i
    simp only [Pi.add_apply, sum_add_distrib, digit_sum hl, ← mul_sum,
      zero_add, eq_comm (a := (0 : ℤ)), mul_eq_zero, Nat.cast_eq_zero, NeZero.ne l,
      false_or] at heq
    exact heq
  have hprod : U e * U e' = U (e + e') * rad X ζ c := by
    apply radical_unique hlc (Fact.out : l.Prime).pos
    have hh : digit e + digit e' = digit (e + e') + (fun i => (l : ℤ) * c i) := funext hc
    rw [mul_pow, mul_pow, hu, hu, hu, ← rad_add hx hz, hh, rad_add hx hz, rad_scale]
  have hv : branch ψ X ζ e * branch ψ X ζ e' = branch ψ X ζ (e + e') * ψ (rad X ζ c) := by
    unfold branch
    rw [value_carry (NeZero.ne l) (inside ψ hx hz) (a := digit e) (b := digit e')
      (e := digit (e + e')) (c := c) hc, scaled ψ hx ζ _ hcsum]
  rw [residual, residual, residual, div_mul_div_comm, ← map_mul, hprod, map_mul, hv,
    mul_div_mul_right _ _ ((map_ne_zero_iff ψ ψ.injective).mpr (rad_ne hx hz c))]

omit [NumberField K] [Fact l.Prime] in
private lemma residual_conj (hx : 2 ≤ X) (hz : IsPrimitiveRoot ζ p)
    {ψ ψ' : K →+* ℂ} (hψ : ∀ x, ψ' x = conj (ψ x)) (U : code p l → K) (e : code p l) :
    residual ψ' X ζ U e = conj (residual ψ X ζ U e) := by
  rw [residual, residual, map_div₀, hψ]
  congr 1
  simpa only [branch, hψ, map_inv₀, map_natCast] using
    value_conj l (digit e) (inside ψ hx hz)

public theorem code_phases [IsCyclotomicExtension {p} ℚ K] (hp29 : 29 ≤ p)
    (hl : l = 3 ∨ l = 5) (hx : 2 ≤ X) (he : (X ^ p - 1) / (X - 1) = p * W ^ l)
    (hz : IsPrimitiveRoot ζ p) :
    ∃ (U : code p l → K) (σ : Idx p ≃ (K →+* ℂ)) (Λ : Idx p → code p l →ₗ[ZMod l] ZMod l),
      (∀ e, IsIntegral ℤ ((W : K) ^ (l / 2) * U e)) ∧ (∀ (ψ : K →+* ℂ) e, ‖ψ (U e)‖ = 1) ∧
      (∀ i e, Λ (-i) e = -Λ i e) ∧
      (∀ i e, Λ i e = 0 → σ i (U e) =
        value l (fun j : Idx p => σ i (ζ ^ (j : ZMod p).val)) (digit e) (X : ℂ)⁻¹) := by
  have hlp : l.Prime := Fact.out
  have hodd := hlp.odd_of_ne_two (by omega)
  have hlc := ((Nat.coprime_primes hlp Nat.prime_two).mpr (by omega)).mul_right
    ((Nat.coprime_primes hlp (Fact.out : p.Prime)).mpr (by omega))
  rw [← Nat.geomSum_eq hx] at he
  obtain ⟨U, hu, hint, hnorm⟩ := code_radicals (by omega) hodd hlc hx he hz
  obtain ⟨σ, hσ⟩ := enumerate hz
  let ω := Complex.exp (2 * Real.pi * Complex.I / l)
  have hw : IsPrimitiveRoot ω l := Complex.isPrimitiveRoot_exp l hlp.ne_zero
  choose Λ hΛ using fun i : Idx p => linear_phase hw (residual (σ i) X ζ U)
    (residual_pow hodd hx hz hu (σ i)) (residual_add hodd hlc hx hz hu (σ i))
  refine ⟨U, σ, Λ, hint, hnorm, ?_, ?_⟩
  · intro i e
    apply eq_neg_of_add_eq_zero_left
    apply exp_inj hw
    dsimp only
    rw [exp_add hw, ZMod.val_zero, pow_zero, ← hΛ, ← hΛ, residual_conj hx hz (hσ i), hΛ]
    have hunit : ‖ω ^ (Λ i e).val‖ = 1 := by
      rw [norm_pow, hw.norm'_eq_one hlp.ne_zero, one_pow]
    rw [← Complex.inv_eq_conj hunit, inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hunit]; simp))]
  · intro i e hzero
    have h := hΛ i e
    rw [hzero, ZMod.val_zero, pow_zero, residual,
      div_eq_one_iff_eq (branch_ne (σ i) hx hz e)] at h
    exact h

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
