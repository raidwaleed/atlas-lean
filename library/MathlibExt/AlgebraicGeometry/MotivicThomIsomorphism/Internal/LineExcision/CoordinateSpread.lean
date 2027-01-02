/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.LineExcision.Coordinate

/-!
# A finite coordinate over a domain, from the generic fibre

Let `A` be an algebra over a domain `B` and `A_K` its localization at the nonzero elements of `B`,
an algebra over the fraction field `K`. If `A` is of finite type over `B`, then `A_K` is of finite
type over `K` (`finiteType_localization`); if `B → A` is injective and `A` is a domain, so is
`A_K` (`isDomain_localization`). If moreover `A` is étale over `B[X]` through `X ↦ τ`, then `τ`
stays transcendental over `K` and `A_K` is algebraic over `K[τ]` (`generic_algebraic`), so the
field case applies to `A_K`, with a coordinate `q` taken in `A` and congruent to `τ` modulo a
given `s ≠ 0` (`exists_generic_coordinate`).
-/

set_option autoImplicit false

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Projection
open Polynomial

variable {B A : Type*} [CommRing B] [CommRing A] [Algebra B A]

local notation "K" => FractionRing B
local notation "AK" => Localization (Algebra.algebraMapSubmonoid A (nonZeroDivisors B))

/- **A localization of an algebra of finite type is of finite type over the localized base.** -/
private theorem finiteType_localization_of (M : Submonoid B) [Algebra.FiniteType B A] :
    Algebra.FiniteType (Localization M) (Localization (Algebra.algebraMapSubmonoid A M)) := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := B) (A := A)
  let L := Localization (Algebra.algebraMapSubmonoid A M)
  refine ⟨⟨s.image (algebraMap A L), ?_⟩⟩
  rw [Finset.coe_image, eq_top_iff]
  intro x _
  obtain ⟨⟨a, ⟨_, m, hm, rfl⟩⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (Algebra.algebraMapSubmonoid A M) x
  have ha : algebraMap A L a ∈ Algebra.adjoin (Localization M) (algebraMap A L '' (s : Set A)) := by
    have h₁ : a ∈ Algebra.adjoin B (s : Set A) := hs ▸ trivial
    have h₂ : algebraMap A L a ∈
        (Algebra.adjoin B (s : Set A)).map (IsScalarTower.toAlgHom B A L) :=
      Subalgebra.mem_map.2 ⟨a, h₁, rfl⟩
    rw [AlgHom.map_adjoin] at h₂
    have h₃ : Algebra.adjoin B (IsScalarTower.toAlgHom B A L '' (s : Set A)) ≤
        (Algebra.adjoin (Localization M) (algebraMap A L '' (s : Set A))).restrictScalars B :=
      Algebra.adjoin_le (Algebra.subset_adjoin (R := Localization M))
    exact h₃ h₂
  change IsLocalization.mk' L a _ ∈ _
  rw [IsLocalization.mk'_eq_mul_mk'_one, mul_comm]
  refine Subalgebra.mul_mem _ ?_ ha
  have h₁ := IsLocalization.algebraMap_mk' (S := A) (Rₘ := Localization M) (Sₘ := L) (1 : B)
    (⟨m, hm⟩ : M)
  rw [map_one] at h₁
  convert Subalgebra.algebraMap_mem
    (Algebra.adjoin (Localization M) (algebraMap A L '' (s : Set A)))
    (IsLocalization.mk' (Localization M) (1 : B) (⟨m, hm⟩ : M)) using 1
  exact h₁.symm

/- **The generic fibre of an algebra of finite type is of finite type over the fraction field.** -/
private theorem finiteType_localization [Algebra.FiniteType B A] : Algebra.FiniteType K AK :=
  finiteType_localization_of (nonZeroDivisors B)

/- **The generic fibre of a domain over a domain is a domain**, if `B → A` is injective. -/
public theorem isDomain_localization [Nontrivial B] [IsDomain A]
    (hBA : Function.Injective (algebraMap B A)) : IsDomain AK := by
  refine IsLocalization.isDomain_localization (M := Algebra.algebraMapSubmonoid A
    (nonZeroDivisors B)) ?_
  rintro _ ⟨m, hm, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero fun h0 =>
    nonZeroDivisors.ne_zero hm (hBA (h0.trans (map_zero _).symm))

/- The map from an algebra to its generic fibre is injective, if `B → A` is injective and `A` is a
domain. -/
public theorem injective_localization [Nontrivial B] [IsDomain A]
    (hBA : Function.Injective (algebraMap B A)) : Function.Injective (algebraMap A AK) :=
  IsLocalization.injective (M := Algebra.algebraMapSubmonoid A (nonZeroDivisors B)) AK (by
    rintro _ ⟨m, hm, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h0 =>
      nonZeroDivisors.ne_zero hm (hBA (h0.trans (map_zero _).symm)))

/- **The generic fibre of a domain étale over `B[X]`**: the coordinate stays transcendental, and
the generic fibre is algebraic over it. -/
public theorem generic_algebraic [IsDomain B] [IsDomain A]
    (hBA : Function.Injective (algebraMap B A)) {τ : A}
    (he : letI : Algebra B[X] A := (aeval τ).toRingHom.toAlgebra; Algebra.Etale B[X] A) :
    Transcendental K (algebraMap A AK τ) ∧
      Algebra.IsAlgebraic (Algebra.adjoin K {algebraMap A AK τ}) AK := by
  let : Algebra B[X] A := (aeval τ).toRingHom.toAlgebra
  obtain ⟨hinj, halg⟩ := isAlgebraic_of_etale B[X] (A := A)
  have hA := injective_localization (A := A) hBA
  set τ' := algebraMap A AK τ with hτ'
  have hev (f : B[X]) : aeval τ' f = algebraMap A AK (aeval τ f) := by
    rw [hτ', aeval_algebraMap_apply]
  -- the coordinate stays transcendental
  have htr : Transcendental K τ' := by
    rintro ⟨P, hP, hPτ⟩
    let Q := IsLocalization.integerNormalization (nonZeroDivisors B) P
    have hQ : Q ≠ 0 := by
      rw [Ne, IsLocalization.integerNormalization_eq_zero_iff le_rfl]
      exact hP
    have hQτ : aeval τ' Q = 0 :=
      IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors B) (S := K) P hPτ
    rw [hev] at hQτ
    have h₀ : algebraMap B[X] A Q = algebraMap B[X] A 0 := by
      rw [map_zero]
      exact hA (hQτ.trans (map_zero _).symm)
    exact hQ (hinj h₀)
  refine ⟨htr, ⟨fun x => ?_⟩⟩
  obtain ⟨⟨a, ⟨_, m, hm, rfl⟩⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (Algebra.algebraMapSubmonoid A (nonZeroDivisors B)) x
  obtain ⟨Q, hQ, hQa⟩ := halg.isAlgebraic a
  -- `B[X]` maps injectively to `K[τ']`
  let φ : B[X] →+* Algebra.adjoin K {τ'} :=
    ((aeval τ').restrictScalars B |>.codRestrict ((Algebra.adjoin K {τ'}).restrictScalars B)
      (fun f => by
        change aeval τ' f ∈ Algebra.adjoin K {τ'}
        rw [Algebra.adjoin_singleton_eq_range_aeval]
        refine ⟨f.map (algebraMap B K), ?_⟩
        change aeval τ' (f.map (algebraMap B K)) = aeval τ' f
        exact aeval_map_algebraMap K τ' f)).toRingHom
  have hφ (f : B[X]) :
      ((φ f : Algebra.adjoin K {τ'}) : AK) = algebraMap A AK (algebraMap B[X] A f) := hev f
  have hφi : Function.Injective φ := fun f g hfg => hinj (hA (by
    rw [← hφ, ← hφ, hfg]))
  let Q' := Q.map φ
  have hQ' : Q' ≠ 0 := (Polynomial.map_ne_zero_iff hφi).2 hQ
  have hQ'a : aeval (algebraMap A AK a) Q' = 0 := by
    have hc : (algebraMap (Algebra.adjoin K {τ'}) AK).comp φ =
        (algebraMap A AK).comp (algebraMap B[X] A) := RingHom.ext hφ
    rw [aeval_def, eval₂_map, hc, ← hom_eval₂, ← aeval_def, hQa, map_zero]
  -- and `x = a / m` is a root of `Q'(m Y)`
  change IsAlgebraic _ (IsLocalization.mk' AK a _)
  let m' : Algebra.adjoin K {τ'} := algebraMap B _ m
  have hm'A : ((m' : Algebra.adjoin K {τ'}) : AK) = algebraMap A AK (algebraMap B A m) := by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  have hm' : m' ≠ 0 := by
    intro h0
    have h₁ : algebraMap A AK (algebraMap B A m) = 0 := by
      rw [← hm'A, h0]
      rfl
    exact nonZeroDivisors.ne_zero hm
      (hBA ((hA (h₁.trans (map_zero _).symm)).trans (map_zero _).symm))
  refine ⟨Q'.comp (C m' * X), fun h0 => ?_, ?_⟩
  · rw [comp_eq_zero_iff] at h0
    rcases h0 with h0 | ⟨-, h0⟩
    · exact hQ' h0
    · have h₂ := congrArg (fun p => p.coeff 1) h0
      simp only [coeff_C_mul_X, coeff_C, one_ne_zero, ite_false] at h₂
      exact hm' (by simpa using h₂)
  · rw [aeval_comp]
    have h₃ : aeval (IsLocalization.mk' AK a (⟨algebraMap B A m, m, hm, rfl⟩ :
        Algebra.algebraMapSubmonoid A (nonZeroDivisors B))) (C m' * X) = algebraMap A AK a := by
      rw [map_mul, aeval_C, aeval_X]
      change ((m' : Algebra.adjoin K {τ'}) : AK) * _ = _
      rw [hm'A]
      exact IsLocalization.mk'_spec' AK a _
    rw [h₃]
    exact hQ'a

/- **A finite coordinate on the generic fibre, coming from `A`.** If `A` is a domain of finite type
over a domain `B`, with `B → A` injective, étale over `B[X]` through `X ↦ τ`, then for `s ≠ 0` there
is `q ∈ τ + s A` such that the generic fibre is finite and free over `K[X]` through `X ↦ q`. -/
public theorem exists_generic_coordinate [IsDomain B] [IsDomain A] [Algebra.FiniteType B A]
    (hBA : Function.Injective (algebraMap B A)) {τ : A}
    (he : letI : Algebra B[X] A := (aeval τ).toRingHom.toAlgebra; Algebra.Etale B[X] A)
    {s : A} (hs : s ≠ 0) :
    ∃ q : A, q - τ ∈ Ideal.span {s} ∧ Transcendental K (algebraMap A AK q) ∧
      letI : Algebra K[X] AK := (aeval (algebraMap A AK q)).toRingHom.toAlgebra
      Module.Finite K[X] AK ∧ Module.Free K[X] AK := by
  have : IsDomain AK := isDomain_localization hBA
  have : Algebra.FiniteType K AK := finiteType_localization
  have hA := injective_localization (A := A) hBA
  obtain ⟨hτ, halg⟩ := generic_algebraic hBA he
  obtain ⟨h, hh, hint⟩ := exists_normalization_one hτ halg
  -- the variable may be taken in `A`
  obtain ⟨⟨a₀, m⟩, hm⟩ :=
    IsLocalization.mk'_surjective (Algebra.algebraMapSubmonoid A (nonZeroDivisors B)) h
  replace hm : IsLocalization.mk' AK a₀ m = h := hm
  obtain ⟨m₀, hm₀, hmm⟩ := m.2
  let c : K := algebraMap B K m₀
  have hc : c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hm₀
  set h₀ := algebraMap A AK a₀ with hh₀
  have h₀c : h₀ = algebraMap K AK c * h := by
    have e₁ := IsLocalization.mk'_spec' (M := Algebra.algebraMapSubmonoid A (nonZeroDivisors B))
      AK a₀ m
    rw [hm] at e₁
    rw [hh₀, ← e₁, ← hmm, ← IsScalarTower.algebraMap_apply B A AK,
      IsScalarTower.algebraMap_apply B K AK]
  have hhc : h = algebraMap K AK c⁻¹ * h₀ := by
    rw [h₀c, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  -- `h₀ = c h` is again a transcendental variable
  have hh₀t : Transcendental K h₀ := by
    rw [transcendental_iff_injective] at hh ⊢
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h₁ : aeval h (p.comp (C c * X)) = 0 := by
      rw [aeval_comp, map_mul, aeval_C, aeval_X, ← h₀c]
      exact hp
    have h₂ : p.comp (C c * X) = 0 := hh (h₁.trans (map_zero _).symm)
    rcases comp_eq_zero_iff.1 h₂ with h₃ | ⟨-, h₃⟩
    · exact h₃
    · have h₄ := congrArg (fun r => r.coeff 1) h₃
      simp only [coeff_C_mul_X, coeff_C, one_ne_zero, ite_false] at h₄
      exact absurd (by simpa using h₄) hc
  have hmem : h ∈ Algebra.adjoin K {h₀} := by
    rw [hhc]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
  have hint₀ : Algebra.IsIntegral (Algebra.adjoin K {h₀}) AK := ⟨fun x =>
    isIntegral_of_le_integralClosure
      (Algebra.adjoin_le (Set.singleton_subset_iff.2
      (isIntegral_algebraMap (R := Algebra.adjoin K {h₀}) (x := ⟨h, hmem⟩))))
      (hint.isIntegral x)⟩
  -- a polynomial in `h₀` that is a multiple of `s` in `A`
  have hs' : algebraMap A AK s ≠ 0 := fun h0 => hs (hA (h0.trans (map_zero _).symm))
  obtain ⟨p, hp0, hps⟩ := exists_poly_mem_span hs' (hint₀.isIntegral (algebraMap A AK s))
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hps
  obtain ⟨⟨a₁, m'⟩, hm'⟩ :=
    IsLocalization.mk'_surjective (Algebra.algebraMapSubmonoid A (nonZeroDivisors B)) y
  replace hm' : IsLocalization.mk' AK a₁ m' = y := hm'
  obtain ⟨n₁, hn₁, hnn⟩ := m'.2
  let c₁ : K := algebraMap B K n₁
  have hc₁ : c₁ ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hn₁
  have hp : p ≠ 0 := fun h0 => hp0 (by rw [h0, map_zero])
  have hp'0 : C c₁ * p ≠ 0 := mul_ne_zero (C_ne_zero.2 hc₁) hp
  have hp' : aeval h₀ (C c₁ * p) = algebraMap A AK (a₁ * s) := by
    have e₁ := IsLocalization.mk'_spec' (M := Algebra.algebraMapSubmonoid A (nonZeroDivisors B))
      AK a₁ m'
    rw [hm'] at e₁
    rw [map_mul, aeval_C, ← hy, ← mul_assoc, map_mul, ← e₁, ← hnn,
      ← IsScalarTower.algebraMap_apply B A AK, IsScalarTower.algebraMap_apply B K AK]
  -- the coordinate
  obtain ⟨N₀, hN⟩ := finite_coordinate_of_poly hh₀t hint₀ (algebraMap A AK τ) hp'0
  refine ⟨τ + (a₁ * s * a₀) ^ (N₀ + 1), ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact Ideal.pow_mem_of_mem _ (Ideal.mul_mem_right _ _
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self s))) _ (Nat.succ_pos N₀)
  · have hq : algebraMap A AK (τ + (a₁ * s * a₀) ^ (N₀ + 1)) =
        algebraMap A AK τ + (aeval h₀ (C c₁ * p) * h₀) ^ (N₀ + 1) := by
      rw [map_add, map_pow, map_mul, hp']
    rw [hq]
    exact hN _ (Nat.le_succ N₀)

section Spread
attribute [local instance] Polynomial.algebra

/- **Integral multiples.** If the generic fibre is finite over `K[X]` through `X ↦ q`, every
element of `A` has a multiple by a nonzero element of `B` that is integral over `B[X]` through
`X ↦ q`. -/
private theorem exists_integral_multiple [IsDomain B] [IsDomain A]
    (hBA : Function.Injective (algebraMap B A)) (q : A)
    (hfin : letI : Algebra K[X] AK := (aeval (algebraMap A AK q)).toRingHom.toAlgebra
      Module.Finite K[X] AK) (a : A) :
    ∃ b ∈ nonZeroDivisors B, letI : Algebra B[X] A := (aeval q).toRingHom.toAlgebra
      IsIntegral B[X] (algebraMap B A b * a) := by
  let : Algebra K[X] AK := (aeval (algebraMap A AK q)).toRingHom.toAlgebra
  let : Algebra B[X] A := (aeval q).toRingHom.toAlgebra
  have hA := injective_localization (A := A) hBA
  have : IsScalarTower B[X] K[X] AK := IsScalarTower.of_algebraMap_eq fun f => by
    rw [IsScalarTower.algebraMap_apply B[X] A AK]
    change algebraMap A AK (aeval q f) = aeval (algebraMap A AK q) (f.map (algebraMap B K))
    rw [aeval_map_algebraMap, aeval_algebraMap_apply]
  have hint : IsIntegral K[X] (algebraMap A AK a) := IsIntegral.of_finite K[X] _
  have : IsLocalization ((nonZeroDivisors B).map (C : B →+* B[X])) K[X] :=
    Polynomial.isLocalization (nonZeroDivisors B) K
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    ((nonZeroDivisors B).map (C : B →+* B[X])) (Rₘ := K[X]) _ hint
  obtain ⟨b, hb, hbm⟩ := m.2
  refine ⟨b, hb, ?_⟩
  have e : m • algebraMap A AK a = IsScalarTower.toAlgHom B[X] A AK (algebraMap B A b * a) := by
    rw [Submonoid.smul_def, ← hbm, IsScalarTower.coe_toAlgHom', map_mul, Algebra.smul_def,
      IsScalarTower.algebraMap_apply B[X] A AK]
    congr 2
    change aeval q (C b) = _
    rw [aeval_C]
  rw [e] at hm
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom B[X] A AK) hA).1 hm

/- The localization of `A` away from a nonzero element of `B`. -/
local notation "Aw" b => Localization (Algebra.algebraMapSubmonoid A (Submonoid.powers b))

/- **Finiteness over the shrunk base.** If the generic fibre is finite over `K[X]` through
`X ↦ q`, then after inverting a nonzero `b ∈ B`, `A_b` is finite over `B_b[X]` through `X ↦ q`. -/
public theorem exists_finite_away [IsDomain B] [IsDomain A] [Algebra.FiniteType B A]
    (hBA : Function.Injective (algebraMap B A)) (q : A)
    (hfin : letI : Algebra K[X] AK := (aeval (algebraMap A AK q)).toRingHom.toAlgebra
      Module.Finite K[X] AK) :
    ∃ b ∈ nonZeroDivisors B,
      letI : Algebra (Localization.Away b)[X] (Aw b) :=
        (aeval (algebraMap A (Aw b) q)).toRingHom.toAlgebra
      Module.Finite (Localization.Away b)[X] (Aw b) := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := B) (A := A)
  have hmul := fun g : s => exists_integral_multiple hBA q hfin (g : A)
  choose bg hbg hint using hmul
  let b := ∏ g : s, bg g
  have hb : b ∈ nonZeroDivisors B := prod_mem fun g _ => hbg g
  refine ⟨b, hb, ?_⟩
  let Bb := Localization.Away b
  let Ab := Aw b
  let : Algebra Bb[X] Ab := (aeval (algebraMap A Ab q)).toRingHom.toAlgebra
  let : Algebra B[X] A := (aeval q).toRingHom.toAlgebra
  have : IsScalarTower Bb Bb[X] Ab := IsScalarTower.of_algebraMap_eq fun c => (aeval_C _ c).symm
  have : IsScalarTower B Bb[X] Ab := IsScalarTower.of_algebraMap_eq fun c => by
    change _ = aeval (algebraMap A Ab q) (C (algebraMap B Bb c))
    rw [aeval_C, ← IsScalarTower.algebraMap_apply]
  have : IsScalarTower B[X] Bb[X] Ab := IsScalarTower.of_algebraMap_eq fun f => by
    rw [IsScalarTower.algebraMap_apply B[X] A Ab]
    change algebraMap A Ab (aeval q f) = aeval (algebraMap A Ab q) (f.map (algebraMap B Bb))
    rw [aeval_map_algebraMap, aeval_algebraMap_apply]
  have hBb (c : Bb) : IsIntegral Bb[X] (algebraMap Bb Ab c) := by
    rw [IsScalarTower.algebraMap_apply Bb Bb[X] Ab]
    exact isIntegral_algebraMap
  -- the images of the generators are integral
  have hgen : ∀ g : s, IsIntegral Bb[X] (algebraMap A Ab g) := by
    intro g
    have h₁ : IsIntegral B[X] (algebraMap A Ab (algebraMap B A (bg g) * g)) :=
      (hint g).map (IsScalarTower.toAlgHom B[X] A Ab)
    have h₂ : IsIntegral Bb[X] (algebraMap A Ab (algebraMap B A (bg g) * g)) := h₁.tower_top
    have hu : IsUnit (algebraMap B Bb (bg g)) := by
      have hb' : IsUnit (algebraMap B Bb b) := IsLocalization.Away.algebraMap_isUnit b
      have e : algebraMap B Bb b =
          algebraMap B Bb (bg g) * algebraMap B Bb (∏ h ∈ Finset.univ.erase g, bg h) := by
        rw [← map_mul, Finset.mul_prod_erase _ _ (Finset.mem_univ g)]
      rw [e] at hb'
      exact isUnit_of_mul_isUnit_left hb'
    obtain ⟨u, hu'⟩ := hu
    have h₃ : algebraMap A Ab g =
        algebraMap Bb Ab ↑u⁻¹ * algebraMap A Ab (algebraMap B A (bg g) * g) := by
      rw [map_mul, ← IsScalarTower.algebraMap_apply B A Ab, IsScalarTower.algebraMap_apply B Bb Ab,
        ← hu', ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    rw [h₃]
    exact (hBb _).mul h₂
  -- so is every element
  have hA' (a : A) : IsIntegral Bb[X] (algebraMap A Ab a) := by
    have h₁ : a ∈ Algebra.adjoin B (s : Set A) := hs ▸ trivial
    have h₂ : Algebra.adjoin B (s : Set A) ≤
        ((integralClosure Bb[X] Ab).restrictScalars B).comap (IsScalarTower.toAlgHom B A Ab) :=
      Algebra.adjoin_le fun g hg => hgen ⟨g, hg⟩
    exact h₂ h₁
  have : Algebra.IsIntegral Bb[X] Ab := ⟨fun x => by
    obtain ⟨⟨a, ⟨_, m, hm, rfl⟩⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (Algebra.algebraMapSubmonoid A (Submonoid.powers b)) x
    change IsIntegral Bb[X] (IsLocalization.mk' Ab a _)
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    refine (hA' a).mul ?_
    have h₁ := IsLocalization.algebraMap_mk' (S := A) (Rₘ := Bb) (Sₘ := Ab) (1 : B)
      (⟨m, hm⟩ : Submonoid.powers b)
    rw [map_one] at h₁
    rw [← h₁]
    exact hBb _⟩
  have : Algebra.FiniteType Bb Ab := finiteType_localization_of (Submonoid.powers b)
  have : Algebra.FiniteType Bb[X] Ab := Algebra.FiniteType.of_restrictScalars_finiteType Bb Bb[X] Ab
  exact Algebra.IsIntegral.finite

/- A coordinate transcendental over the total quotient ring is transcendental over `B`. -/
public theorem transcendental_of_generic {q : A}
    (hq : Transcendental K (algebraMap A AK q)) : Transcendental B q := by
  rw [transcendental_iff_injective] at hq ⊢
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h₁ : aeval (algebraMap A AK q) (f.map (algebraMap B K)) = 0 := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, hf, map_zero]
  have h₂ : f.map (algebraMap B K) = 0 := hq (h₁.trans (map_zero _).symm)
  exact (Polynomial.map_eq_zero_iff (IsFractionRing.injective B K)).1 h₂

end Spread

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Projection
