/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.FiveDefs
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.Tactic.Ring

noncomputable section
open scoped NumberField ComplexConjugate
open NumberField IsCyclotomicExtension
namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

local instance : IsCyclotomicExtension {5} ℚ K := by
  let : NeZero ((5 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension _ _
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : IsCMField K := Rat.isCMField K (S := {5}) ⟨5, by simp, by decide⟩

private abbrev root := zeta_spec 5 ℚ K
private abbrev ζ := root.toInteger
private abbrev τ := (Rat.galEquivZMod 5 K).symm (ZMod.unitOfCoprime 2 (by decide))
private abbrev σ := RingOfIntegers.mapRingEquiv τ.toRingEquiv

private theorem square : σ ζ = ζ ^ 2 := by
  apply RingOfIntegers.coe_injective
  change (σ ζ : K) = algebraMap R K (ζ ^ 2)
  rw [RingOfIntegers.mapRingEquiv_apply, map_pow]
  have ht := Rat.galEquivZMod_apply_of_pow_eq 5 K τ root.pow_eq_one
  rw [show Rat.galEquivZMod 5 K τ = _ from MulEquiv.apply_symm_apply _ _] at ht
  exact ht

-- It is enough to test the two maps on the generating root.
private theorem on_generator {S : Type*} [CommRing S] (f g : R →+* S)
    (h : f ζ = g ζ) (x : R) : f x = g x := by
  have hx : x ∈ Algebra.adjoin ℤ ({ζ} : Set R) := by
    rw [Rat.adjoin_singleton_eq_top root]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact (Set.mem_singleton_iff.mp hy).symm ▸ h
  | algebraMap => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]

private theorem conj_sq (f : R →+* ℂ) (hf : Function.Injective f) (t : R) :
    f (σ (σ t)) = conj (f t) := by
  apply on_generator ((f.comp σ.toRingHom).comp σ.toRingHom) ((starRingEnd ℂ).comp f) _ t
  change f (σ (σ ζ)) = conj (f ζ)
  have hp := root.toInteger_isPrimitiveRoot.map_of_injective hf
  rw [square, map_pow, square, map_pow, map_pow, ← pow_mul]
  apply mul_left_cancel₀ (hp.ne_zero (by decide))
  rw [← pow_succ', show 2 * 2 + 1 = 5 by decide, hp.pow_eq_one, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, hp.norm'_eq_one (by decide), one_pow, Complex.ofReal_one]

private theorem ram_diff (t : R) : ζ - 1 ∣ t - σ (σ t) := by
  let f := Ideal.Quotient.mk (Ideal.span {ζ - 1})
  apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mp
  change f (t - σ (σ t)) = 0
  rw [map_sub, sub_eq_zero]
  apply on_generator f ((f.comp σ.toRingHom).comp σ.toRingHom) _ t
  have hz : f ζ = 1 := by
    have : f (ζ - 1) = 0 := (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl
    rwa [map_sub, map_one, sub_eq_zero] at this
  change f ζ = f (σ (σ ζ))
  rw [square, map_pow, square, map_pow, map_pow, hz, one_pow, one_pow]

private theorem prod_norm (φ : K →+* ℂ) (t : R) :
    (((Algebra.norm ℤ t).natAbs : ℕ) : ℝ) = ‖φ (t : K)‖ ^ 2 * ‖φ (σ t : K)‖ ^ 2 := by
  classical
  let ψ := φ.comp (τ.toRingEquiv : K →+* K)
  have hne : InfinitePlace.mk φ ≠ InfinitePlace.mk ψ := by
    rw [Ne, InfinitePlace.mk_eq_iff]
    let f := φ.comp (algebraMap R K)
    have hf : Function.Injective f := φ.injective.comp RingOfIntegers.coe_injective
    have hp := root.toInteger_isPrimitiveRoot
    intro h
    rcases h with h | h
    · have he : f ζ = f (σ ζ) := by
        simpa only [f, ψ, RingHom.comp_apply, ← RingOfIntegers.coe_eq_algebraMap, σ,
          RingOfIntegers.mapRingEquiv_apply, RingEquiv.coe_toRingHom, RingHom.coe_coe] using
          DFunLike.congr_fun h (ζ : K)
      have he' := hf he
      rw [square] at he'
      exact (by decide : (1 : ℕ) ≠ 2) (hp.pow_inj (by decide) (by decide) ((pow_one _).trans he'))
    · have he : conj (f ζ) = f (σ ζ) := by
        simpa only [f, ψ, RingHom.comp_apply, ← RingOfIntegers.coe_eq_algebraMap, σ,
          RingOfIntegers.mapRingEquiv_apply, RingEquiv.coe_toRingHom, RingHom.coe_coe,
          ComplexEmbedding.conjugate_coe_eq] using
          DFunLike.congr_fun h (ζ : K)
      rw [← conj_sq f hf] at he
      have he' := σ.injective (hf he)
      rw [square] at he'
      exact (by decide : (2 : ℕ) ≠ 1)
        (hp.pow_inj (by decide) (by decide) (he'.trans (pow_one _).symm))
  have hc : Fintype.card (InfinitePlace K) = 2 := by
    have h := InfinitePlace.card_add_two_mul_card_eq_rank K
    rw [IsTotallyComplex.nrRealPlaces_eq_zero K, zero_add, Rat.finrank 5 K] at h
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyComplex.nrRealPlaces_eq_zero K, zero_add]
    change 2 * InfinitePlace.nrComplexPlaces K = 4 at h
    omega
  have hu : (Finset.univ : Finset (InfinitePlace K)) = {InfinitePlace.mk φ, InfinitePlace.mk ψ} :=
    (Finset.eq_univ_of_card _ (by simp [hne, hc])).symm
  have he := InfinitePlace.prod_eq_abs_norm (t : K)
  have hm (w : InfinitePlace K) : w.mult = 2 :=
    InfinitePlace.IsComplex.mult_eq_two (IsTotallyComplex.isComplex w)
  rw [hu, Finset.prod_pair hne, hm, hm, ← Algebra.coe_norm_int t] at he
  push_cast at he
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at he
  simpa only [InfinitePlace.apply, ψ, RingHom.comp_apply, σ, RingOfIntegers.mapRingEquiv_apply,
    RingEquiv.coe_toRingHom, RingHom.coe_coe] using he.symm

public theorem frame_exists : Nonempty Frame := by
  let φ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let f := φ.comp (algebraMap R K)
  have hf : Function.Injective f := φ.injective.comp RingOfIntegers.coe_injective
  refine ⟨⟨ζ, root.toInteger_isPrimitiveRoot, σ, square, f, hf, conj_sq f hf,
    prod_norm φ, ?_, ram_diff⟩⟩
  rw [root.norm_toInteger_sub_one_of_prime_ne_two' (by decide)]
  rfl

end MetaMathlibExt.NagellLjunggrenStructure.Internal
