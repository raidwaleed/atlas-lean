/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.ThetaForms
import MathlibExt.NumberTheory.DirichletCharacter.Jacobi
import Mathlib.NumberTheory.ModularForms.QExpansion
import MathlibExt.NumberTheory.ModularForms.QParamProduct

/-!
# Signed theta products of any positive index

For a positive index `L` and a level `N` divisible by `4L`, the Jacobi character `jacobiChar L`
of level `4L`, read at level `N`, is even and gives the quadratic symbol of `L` at every odd prime
coprime to `N`. So for `16L ∣ N` it is the multiplier of the signed theta product of index `L`:
the product with `4m` factors is a modular form of weight `2m` on `Γ₁(N)`, as
`signedProduct_form` gives for the indices `3 * 2^α`.
-/

namespace MetaMathlibExt.RegularOverpartitionDyadicDensity

open UpperHalfPlane ModularForm CongruenceSubgroup Internal
open scoped MatrixGroups

/- For positive `L` and `4L ∣ N`, the Jacobi character of `L` at level `N` is even and gives the
quadratic symbol of `L` at every odd prime coprime to `N`. -/
private theorem jacobi_character {L N : ℕ} (hL : 0 < L) (hN : 4 * L ∣ N) :
    ∃ ε : DirichletCharacter ℤ N, ε (-1) = 1 ∧
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p.Coprime N → ε p = quadraticChar (ZMod p) L := by
  have h : 4 * (L : ℤ).natAbs ∣ N := by rwa [Int.natAbs_natCast]
  refine ⟨DirichletCharacter.changeLevel h (jacobiChar L), ?_, fun p _ hp hc => ?_⟩
  · have he := DirichletCharacter.changeLevel_eq_cast_of_dvd' (jacobiChar L) h
      (a := -1) ⟨-1, 0, by ring⟩
    push_cast at he
    rw [he]
    exact jacobiChar_even_of_pos (by exact_mod_cast hL)
  · have he := DirichletCharacter.changeLevel_eq_cast_of_dvd' (jacobiChar L) h
      (a := p) (Nat.isCoprime_iff_coprime.mpr hc)
    push_cast at he
    rw [he, jacobiChar_odd_prime _ hp]
    simp [legendreSym]

/- The transformation law of the theta product of index `L` under `Γ₀(N)` for `16L ∣ N`, with
the character of `jacobi_character`. -/
private theorem transform_of_dvd {L N m : ℕ} (hL : 0 < L) (hN : 16 * L ∣ N) (hm : 0 < m) :
    ∃ ε : DirichletCharacter ℤ N, ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → ∀ z : ℍ,
      thetaProduct L m ↑(γ • z) = (ε (γ 1 1 : ℤ) : ℂ) *
        (((γ 1 0 : ℤ) * (z : ℂ) + (γ 1 1 : ℤ)) ^ (2 * m) * thetaProduct L m z) := by
  obtain ⟨ε, he, hε⟩ := jacobi_character hL (dvd_trans ⟨4, by ring⟩ hN)
  refine ⟨ε, fun γ hγ z => ?_⟩
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hn := denom_ne_zero γ z
  rw [ModularGroup.denom_apply] at hn
  refine product_transform hN hL hm ε he (fun p _ hp hc => hε p hp hc) hdet (Gamma0_mem.mp hγ) z
    ↑(γ • z : ℍ) z.im_pos (γ • z).im_pos hn ?_
  rw [ModularGroup.sl_moeb, coe_smul_of_det_pos (by simp)]
  rfl

/- For `16L ∣ N`, the theta product of index `L` with `4m` factors is a modular form of weight
`2m` on `Γ₁(N)` whose character is induced by an integer character. -/
private theorem form_of_dvd {L N m : ℕ} [NeZero N] (hL : 0 < L) (hN : 16 * L ∣ N)
    (hm : 0 < m) :
    ∃ (ε : DirichletCharacter ℤ N) (f : ModularForm (Gamma1 N) (↑(2 * m : ℕ) : ℤ)),
      HasNebentypus (ε.ringHomComp (Int.castRingHom ℂ)) f ∧
        ∀ z : ℍ, f z = thetaProduct L m z := by
  obtain ⟨ε, hε⟩ := transform_of_dvd hL hN hm
  let F : ℍ → ℂ := fun z => thetaProduct L m z
  let k : ℤ := ↑(2 * m : ℕ)
  have inv (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 N) : F ∣[k] γ = F := by
    funext z
    have hd := ((Gamma1_mem N γ).mp hγ).2.1
    have hn := denom_ne_zero γ z
    rw [ModularGroup.denom_apply] at hn
    rw [SL_slash_apply, ModularGroup.denom_apply, zpow_neg, show k = _ from rfl, zpow_natCast]
    dsimp only [F]
    rw [hε γ (Gamma1_in_Gamma0 N hγ), hd, map_one, Int.cast_one, one_mul]
    field_simp
  have hb (γ : SL(2, ℤ)) : IsBoundedAtImInfty (F ∣[k] γ) := by
    refine bounded_slash (N := N) (L := L) hL hm γ F (fun z => rfl)
      (periodic_slash_T γ (inv _ ?_))
    have hT : ModularGroup.T ^ (N : ℤ) ∈ CongruenceSubgroup.Gamma N := by
      simpa using ModularGroup_T_pow_mem_Gamma (N : ℤ) (N : ℤ) dvd_rfl
    obtain ⟨ha, _, hc, hd⟩ := Gamma_mem.mp ((Gamma_normal N).conj_mem _ hT γ)
    exact (Gamma1_mem _ _).mpr ⟨ha, hd, hc⟩
  let f : ModularForm (Gamma1 N) k := {
    toFun := F
    slash_action_eq' := by
      rintro _ ⟨γ, hγ, rfl⟩
      exact inv γ hγ
    holo' := product_holo hL m
    bdd_at_cusps' := fun hc =>
      (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range ..))).mpr
        (fun γ _ => hb γ) }
  refine ⟨ε, f, fun γ hγ z => ?_, fun _ => rfl⟩
  change F (γ • z) = (ε (γ 1 1 : ℤ) : ℂ) * (_ ^ (↑(2 * m : ℕ) : ℤ) * F z)
  rw [zpow_natCast]
  exact hε γ hγ z

open PowerSeries
local notation "𝕢" => Function.Periodic.qParam
local notation "S" => rescale (-1 : ℤ) squareThetaSeries
local notation "liftQ" => PowerSeries.map (Int.castRingHom ℂ)

/-- **Signed theta products of any positive index are modular forms.** Let `L` and `m` be
positive natural numbers, let `N` be a nonzero natural number divisible by `16 * L`, and let
`4m = 2^s`. Then the signed series with index `L` and `2^s` factors, `signedProduct L _ s`, is the
width-one expansion of a modular form of weight `2m` on `Γ₁(N)` whose character is induced by an
integer character of level `N`. -/
public theorem signedProduct_form_of_dvd {L N m s : ℕ} [NeZero N] (hL : 0 < L)
    (hN : 16 * L ∣ N) (hm : 0 < m) (hs : 4 * m = 2 ^ s) :
    ∃ (ε : DirichletCharacter ℤ N) (f : ModularForm (Gamma1 N) (↑(2 * m : ℕ) : ℤ)),
      HasNebentypus (ε.ringHomComp (Int.castRingHom ℂ)) f ∧
        qExpansion 1 f = liftQ (signedProduct L hL.ne' s) := by
  obtain ⟨ε, f, hε, hf⟩ := form_of_dvd hL hN hm
  refine ⟨ε, f, hε, ?_⟩
  have h1 (z : ℍ) : HasSum (fun n => coeff n (liftQ S) * 𝕢 1 z ^ n) (signedTheta 1 z) := by
    simpa only [pow_one, coeff_map, Int.coe_castRingHom] using sum_signed z 1 one_pos
  have h2 (z : ℍ) : HasSum (fun n => coeff n (expand L hL.ne' (liftQ S)) * 𝕢 1 z ^ n)
      (signedTheta L z) := by
    apply sum_expand
    simpa only [coeff_map, Int.coe_castRingHom] using sum_signed z L hL
  rw [signedProduct, map_mul, map_pow, map_expand]
  ext n
  symm
  refine ModularFormClass.qExpansion_coeff_unique (f := f)
    (c := fun i => coeff i (expand L hL.ne' (liftQ S) * liftQ S ^ (2 ^ s - 1)))
    one_pos (by simp) (fun z => ?_) n
  rw [hf, thetaProduct, hs]
  simpa only [smul_eq_mul] using ModularCurve.hasSum_qParam_mul 1 one_pos _ _
    (fun w => signedTheta L w) (fun w => signedTheta 1 w ^ (2 ^ s - 1)) h2
    (sum_power one_pos _ (fun w => signedTheta 1 w) h1 (2 ^ s - 1)) z

end MetaMathlibExt.RegularOverpartitionDyadicDensity
