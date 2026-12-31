/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from the following files
in https://github.com/anthropics/fermats-last-theorem
at commit 6e837e75355538c7f80bab5b956861e86c4eacc2:
the theorem files `Theorems/Thm_<Y>.lean` and solution files `P2M/Sol/S_<Y>.lean`
for `<Y>` in the list below, where `CF_` abbreviates `CerednikDrinfeld_FormalOmega_`:
`CF_DrinfeldDatum_IsQuadrupleOf_N_eq_of_isQuadrupleOf`
`CF_DrinfeldDatum_IsQuadrupleOf_isIsomorphic_of_N_eq`
`CF_DrinfeldDatum_IsQuadrupleOf_of_isIsomorphic`
`CF_DrinfeldDatum_IsQuadrupleOf_isQuadrupleOf_iff_isIsomorphic`
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits Mathlib as a whole:
https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import MathlibExt.AlgebraicGeometry.FormalOmega.DrinfeldDatum
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.LocalRing.Module
import MathlibExt.AlgebraicGeometry.FormalOmega.InvertibleModule

/-!
# Gluing stalkwise isomorphisms of invertible modules

Auxiliary results for `QuadrupleUnique`: two families of surjections from the stalkwise base
changes of a family of lattices onto the stalks of two invertible modules, with equal kernels and
continuous (locally constant on basic opens) values, come from a global isomorphism of the
invertible modules.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open LT.LatticeTree CerednikDrinfeld CerednikDrinfeld.FormalOmega

namespace CerednikDrinfeld.FormalOmega.QuadrupleUniqueAux

section QuotIso

variable {R M N N' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup N'] [Module R N']

private def quotIso (u : M →ₗ[R] N) (u' : M →ₗ[R] N') (hu : Function.Surjective u)
    (hu' : Function.Surjective u') (hker : LinearMap.ker u = LinearMap.ker u') : N ≃ₗ[R] N' :=
  (u.quotKerEquivOfSurjective hu).symm ≪≫ₗ (Submodule.quotEquivOfEq _ _ hker) ≪≫ₗ
    (u'.quotKerEquivOfSurjective hu')

end QuotIso

section Generic

variable {B : Type*} [CommRing B]

/-- Let $T$ be a finitely generated module over a commutative ring $B$, $x$ a prime ideal of $B$,
$t ∈ T$ and $s ∈ B$ outside $x$. If $t/s$ generates $T_x$ over $B_x$, some $g ∈ B$ outside $x$
sends all of $T$ into the span of $t$. -/
private theorem exists_smul_mem_span_of_stalk_generator {T : Type*} [AddCommGroup T] [Module B T]
    [Module.Finite B T] (x : PrimeSpectrum B) (t : T) (s : x.asIdeal.primeCompl)
    (ht : ∀ m : LocalizedModule x.asIdeal.primeCompl T, ∃ r : Localization x.asIdeal.primeCompl,
      m = r • LocalizedModule.mk t s) :
    ∃ g : B, g ∉ x.asIdeal ∧ ∀ m : T, g • m ∈ B ∙ t := by
  let P := B ∙ t
  have hx : x ∉ Module.support B (T ⧸ P) := by
    refine Module.notMem_support_iff.mpr ((subsingleton_iff_forall_eq 0).mpr fun z => ?_)
    obtain ⟨m, rfl⟩ := LocalizedModule.map_surjective x.asIdeal.primeCompl P.mkQ P.mkQ_surjective z
    obtain ⟨r, rfl⟩ := ht m
    have hzero : P.mkQ t = 0 :=
      (Submodule.Quotient.mk_eq_zero P).mpr (Submodule.mem_span_singleton_self t)
    rw [map_smul, LocalizedModule.map_mk, hzero, LocalizedModule.zero_mk, smul_zero]
  rw [Module.mem_support_iff_of_finite, Submodule.annihilator_quotient] at hx
  obtain ⟨g, hg, hgx⟩ := IsConcreteLE.not_le_iff_exists.mp hx
  exact ⟨g, hgx, fun m => Submodule.mem_colon.mp hg m trivial⟩

private theorem exists_isUnit_of_span_eq_top {R : Type*} [CommRing R] [IsLocalRing R] {ι : Type*}
    (a : ι → R) (h : Ideal.span (Set.range a) = ⊤) : ∃ i, IsUnit (a i) := by
  by_contra hne
  push Not at hne
  have : Ideal.span (Set.range a) ≤ IsLocalRing.maximalIdeal R := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).mpr (hne i)
  rw [h] at this
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.mp this)

/-- Let $M$ be a module over a commutative ring $B$ and $S ≤ P$ submonoids of $B$.
For $b ∈ B$, $m,t ∈ M$ and $d,e ∈ S$, if $(b/d) • (m/1) = t/e$ in the localization at $S$,
the same equality holds in the localization at $P$. -/
private theorem smul_mk_of_le {M : Type*} [AddCommGroup M] [Module B M] {S P : Submonoid B}
    (hle : S ≤ P) {b : B} {d e : S} {m t : M}
    (h : Localization.mk b d • LocalizedModule.mk m 1 = LocalizedModule.mk t e) :
    Localization.mk b ⟨d.val, hle d.2⟩ • LocalizedModule.mk m 1 =
      LocalizedModule.mk t ⟨e.val, hle e.2⟩ := by
  rw [LocalizedModule.mk_smul_mk, mul_one] at h ⊢
  simpa only [LocalizedModule.liftOfLE, IsLocalizedModule.mk_eq_mk',
    IsLocalizedModule.liftOfLE_mk'] using congrArg (LocalizedModule.liftOfLE S P hle) h

end Generic

section Core

variable {𝒪 : Type} [CommRing 𝒪] {K : Type} [Field K] [Algebra 𝒪 K]
  {B : Type} [CommRing B] [Algebra 𝒪 B]

private theorem mem_span_image_tmul {L : FullLattice 𝒪 K} (x : PrimeSpectrum B) {T : Type}
    [AddCommGroup T] [Module B T]
    (u : latticeBaseChange 𝒪 K (locRing B x) L →ₗ[locRing B x] stalk B x T)
    (w : latticeBaseChange 𝒪 K (locRing B x) L) :
    u w ∈ Submodule.span (locRing B x)
      (Set.range fun v : ↥L.1 => u ((1 : locRing B x) ⊗ₜ[𝒪] v)) := by
  induction w using TensorProduct.inductionOn with
  | tmul b v =>
    have : b ⊗ₜ[𝒪] v = b • ((1 : locRing B x) ⊗ₜ[𝒪] v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  | add w₁ w₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂

private theorem exists_generator {L : FullLattice 𝒪 K} (x : PrimeSpectrum B) {T : Type}
    [AddCommGroup T] [Module B T] [Module.Invertible B T]
    (u : latticeBaseChange 𝒪 K (locRing B x) L →ₗ[locRing B x] stalk B x T)
    (hu : Function.Surjective u) :
    ∃ v₀ : ↥L.1, ∀ m : stalk B x T, ∃ r : locRing B x,
      m = r • u ((1 : locRing B x) ⊗ₜ[𝒪] v₀) := by
  have : Module.Free (locRing B x) (stalk B x T) := Module.free_of_flat_of_isLocalRing
  obtain ⟨e⟩ := (Module.Invertible.free_iff_linearEquiv (R := locRing B x)
    (M := stalk B x T)).mp this
  have hspan :
      Ideal.span (Set.range fun v : ↥L.1 => e (u ((1 : locRing B x) ⊗ₜ[𝒪] v))) = ⊤ := by
    rw [eq_top_iff]
    rintro r -
    obtain ⟨w, hw⟩ := hu (e.symm r)
    have hmem := mem_span_image_tmul x u w
    rw [hw] at hmem
    have := Submodule.mem_map_of_mem (f := e.toLinearMap) hmem
    rw [Submodule.map_span, ← Set.range_comp] at this
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    exact this
  obtain ⟨v₀, hv₀⟩ := exists_isUnit_of_span_eq_top _ hspan
  refine ⟨v₀, fun m => ⟨e m * (hv₀.unit⁻¹ : (locRing B x)ˣ), ?_⟩⟩
  apply e.injective
  rw [map_smul, smul_eq_mul, mul_assoc, IsUnit.val_inv_mul, mul_one]

private theorem exists_chart
    (N : PrimeSpectrum B → Submodule 𝒪 (Fin 2 → K)) (full : ∀ x, Submodule.IsFullLattice K (N x))
    (T T' : Type) [AddCommGroup T] [Module B T] [AddCommGroup T'] [Module B T']
    [Module.Invertible B T']
    (u : ∀ x : PrimeSpectrum B,
      latticeBaseChange 𝒪 K (locRing B x) ⟨N x, full x⟩ →ₗ[locRing B x] stalk B x T)
    (u' : ∀ x : PrimeSpectrum B,
      latticeBaseChange 𝒪 K (locRing B x) ⟨N x, full x⟩ →ₗ[locRing B x] stalk B x T')
    (hu' : ∀ x, Function.Surjective (u' x))
    (φ : ∀ x : PrimeSpectrum B, stalk B x T' ≃ₗ[locRing B x] stalk B x T)
    (hφ : ∀ x w, φ x (u' x w) = u x w)
    (hc : ∀ (x : PrimeSpectrum B) (v : Fin 2 → K), v ∈ N x → ∃ (f : B) (t : T), f ∉ x.asIdeal ∧
      ∀ (y : PrimeSpectrum B) (hy : f ∉ y.asIdeal), ∃ hv : v ∈ N y,
        u y ((1 : locRing B y) ⊗ₜ[𝒪] (⟨v, hv⟩ : ↥(N y))) = LocalizedModule.mk t ⟨f, hy⟩)
    (hc' : ∀ (x : PrimeSpectrum B) (v : Fin 2 → K), v ∈ N x → ∃ (f : B) (t : T'),
      f ∉ x.asIdeal ∧ ∀ (y : PrimeSpectrum B) (hy : f ∉ y.asIdeal), ∃ hv : v ∈ N y,
        u' y ((1 : locRing B y) ⊗ₜ[𝒪] (⟨v, hv⟩ : ↥(N y))) = LocalizedModule.mk t ⟨f, hy⟩)
    (x : PrimeSpectrum B) :
    ∃ (f : B) (_ : f ∉ x.asIdeal) (Φ : T' →ₗ[B] LocalizedModule (Submonoid.powers f) T),
      ∀ (y : PrimeSpectrum B), f ∉ y.asIdeal → ∀ (a : T') (t : T) (n : ℕ),
        Φ a = LocalizedModule.mk t ⟨f ^ n, Submonoid.mem_powers_iff _ _ |>.mpr ⟨n, rfl⟩⟩ →
          ∀ s : y.asIdeal.primeCompl, (s : B) = f ^ n →
            ((φ y).toLinearMap.restrictScalars B) (LocalizedModule.mk a 1) =
              LocalizedModule.mk t s := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_generator x (u' x) (hu' x)
  obtain ⟨f, t, hf, H⟩ := hc x v₀ v₀.2
  obtain ⟨f', t', hf', H'⟩ := hc' x v₀ v₀.2
  have hvx : u' x ((1 : locRing B x) ⊗ₜ[𝒪] v₀) = LocalizedModule.mk t' ⟨f', hf'⟩ :=
    (H' x hf').2
  rw [hvx] at hv₀
  obtain ⟨g, hg, hgen⟩ := exists_smul_mem_span_of_stalk_generator x t' ⟨f', hf'⟩ hv₀
  let h := f * f' * g
  have hh : h ∉ x.asIdeal := x.isPrime.mul_notMem (x.isPrime.mul_notMem hf hf') hg
  let S := Submonoid.powers h
  let ψ := LinearMap.toSpanSingleton (Localization S) (LocalizedModule S T)
    (LocalizedModule.mk (f' • t) 1)
  let ψ' := LinearMap.toSpanSingleton (Localization S) (LocalizedModule S T')
    (LocalizedModule.mk (f • t') 1)
  have hbij' : Function.Bijective ψ' := by
    refine Module.Invertible.bijective_of_surjective fun w => ?_
    induction w using LocalizedModule.induction_on with
    | h m s =>
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hgen m)
      let d : S := ⟨h, Submonoid.mem_powers h⟩
      have he : (f' * b) • (f • t') = d • m := by
        change _ = (f * f' * g) • m
        rw [mul_smul (f * f'), ← hb, mul_smul, mul_smul, smul_comm b f, smul_comm f' f]
      refine ⟨Localization.mk (f' * b) (d * s), ?_⟩
      rw [LinearMap.toSpanSingleton_apply, LocalizedModule.mk_smul_mk, mul_one, he,
        LocalizedModule.mk_cancel_common_left]
  let e' := LinearEquiv.ofBijective ψ' hbij'
  refine ⟨h, hh, (ψ.restrictScalars B) ∘ₗ (e'.symm.toLinearMap.restrictScalars B) ∘ₗ
    LocalizedModule.mkLinearMap S T', ?_⟩
  intro y hy a₁ t₁ n hΦ s hs
  have hle : S ≤ y.asIdeal.primeCompl := Submonoid.powers_le.mpr hy
  simp only [h, y.isPrime.mul_mem_iff_mem_or_mem, not_or] at hy
  obtain ⟨⟨hfy, hf'y⟩, -⟩ := hy
  have Hφa : φ y (LocalizedModule.mk (f • t') 1) = LocalizedModule.mk (f' • t) 1 := by
    let d : y.asIdeal.primeCompl := ⟨f, hfy⟩ * ⟨f', hf'y⟩
    have hfrac : φ y (LocalizedModule.mk (f • t') d) = LocalizedModule.mk (f' • t) d := by
      refine (congrArg (φ y)
        (LocalizedModule.mk_cancel_common_left ⟨f, hfy⟩ ⟨f', hf'y⟩ t')).trans ?_
      rw [← (H' y hf'y).2, hφ]
      exact (H y hfy).2.trans (LocalizedModule.mk_cancel_common_right ⟨f, hfy⟩ ⟨f', hf'y⟩ t).symm
    simpa only [Localization.mk, ← (φ y).map_smul, OreLocalization.smul_cancel] using
      congrArg (fun z : stalk B y T => (Localization.mk (d : B) 1 : locRing B y) • z) hfrac
  obtain ⟨b, d, hr⟩ := IsLocalization.exists_mk'_eq S (e'.symm (LocalizedModule.mk a₁ 1))
  rw [← Localization.mk_eq_mk'_apply] at hr
  have e1 : ψ' (e'.symm (LocalizedModule.mk a₁ 1)) = LocalizedModule.mk a₁ 1 :=
    e'.apply_symm_apply _
  have e2 : ψ (e'.symm (LocalizedModule.mk a₁ 1)) =
      LocalizedModule.mk t₁ ⟨h ^ n, Submonoid.mem_powers_iff _ _ |>.mpr ⟨n, rfl⟩⟩ := hΦ
  rw [← hr, LinearMap.toSpanSingleton_apply] at e1 e2
  refine (congrArg (φ y) (smul_mk_of_le hle e1).symm).trans ?_
  rw [map_smul, Hφa, smul_mk_of_le hle e2]
  exact congrArg (LocalizedModule.mk t₁) (Subtype.ext hs.symm)

/-- Two families of stalkwise surjections `u x`, `u' x` from the base changes of a family of full
lattices `N x` onto the stalks of invertible modules `T` and `T'`, with equal kernels and values
given locally on basic opens by global sections, are related by a global isomorphism
`τ : T' ≃ₗ[B] T`: `τ` localized at `x` carries `u' x` to `u x` for every point `x`. -/
theorem exists_linearEquiv_map_comp_eq
    (N : PrimeSpectrum B → Submodule 𝒪 (Fin 2 → K)) (full : ∀ x, Submodule.IsFullLattice K (N x))
    (T T' : Type) [AddCommGroup T] [Module B T] [AddCommGroup T'] [Module B T']
    [Module.Invertible B T] [Module.Invertible B T']
    (u : ∀ x : PrimeSpectrum B,
      latticeBaseChange 𝒪 K (locRing B x) ⟨N x, full x⟩ →ₗ[locRing B x] stalk B x T)
    (u' : ∀ x : PrimeSpectrum B,
      latticeBaseChange 𝒪 K (locRing B x) ⟨N x, full x⟩ →ₗ[locRing B x] stalk B x T')
    (hu : ∀ x, Function.Surjective (u x)) (hu' : ∀ x, Function.Surjective (u' x))
    (hker : ∀ x, LinearMap.ker (u' x) = LinearMap.ker (u x))
    (hc : ∀ (x : PrimeSpectrum B) (v : Fin 2 → K), v ∈ N x → ∃ (f : B) (t : T), f ∉ x.asIdeal ∧
      ∀ (y : PrimeSpectrum B) (hy : f ∉ y.asIdeal), ∃ hv : v ∈ N y,
        u y ((1 : locRing B y) ⊗ₜ[𝒪] (⟨v, hv⟩ : ↥(N y))) = LocalizedModule.mk t ⟨f, hy⟩)
    (hc' : ∀ (x : PrimeSpectrum B) (v : Fin 2 → K), v ∈ N x → ∃ (f : B) (t : T'),
      f ∉ x.asIdeal ∧ ∀ (y : PrimeSpectrum B) (hy : f ∉ y.asIdeal), ∃ hv : v ∈ N y,
        u' y ((1 : locRing B y) ⊗ₜ[𝒪] (⟨v, hv⟩ : ↥(N y))) = LocalizedModule.mk t ⟨f, hy⟩) :
    ∃ τ : T' ≃ₗ[B] T, ∀ (x : PrimeSpectrum B)
      (w : latticeBaseChange 𝒪 K (locRing B x) ⟨N x, full x⟩),
      LocalizedModule.map x.asIdeal.primeCompl τ.toLinearMap (u' x w) = u x w := by
  classical
  let φ : ∀ x : PrimeSpectrum B, stalk B x T' ≃ₗ[locRing B x] stalk B x T :=
    fun x => quotIso (u' x) (u x) (hu' x) (hu x) (hker x)
  have hφ : ∀ x w, φ x (u' x w) = u x w := by simp [φ, quotIso]
  obtain ⟨τ₀, hτ₀⟩ := LinearMap.exists_forall_localizedModule_mk_eq_of_forall_exists_chart
    (fun x => (φ x).toLinearMap.restrictScalars B)
    (fun x => exists_chart N full T T' u u' hu' φ hφ hc hc' x)
  have hmap : ∀ (x : PrimeSpectrum B) (w' : stalk B x T'),
      LocalizedModule.map x.asIdeal.primeCompl τ₀ w' = φ x w' := by
    intro x w'
    induction w' using LocalizedModule.induction_on with
    | h a s =>
      have h1 : (LocalizedModule.mk a s : stalk B x T') =
          (Localization.mk 1 s) • LocalizedModule.mk a 1 := by
        rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
      rw [h1, map_smul, map_smul, LocalizedModule.map_mk]
      exact congrArg _ (hτ₀ x a)
  have hbij : Function.Bijective τ₀ := by
    apply Module.Invertible.bijective_of_surjective
    refine surjective_of_localized_maximal τ₀ fun J hJ => ?_
    rw [funext (hmap ⟨J, hJ.isPrime⟩)]
    exact (φ ⟨J, hJ.isPrime⟩).surjective
  refine ⟨LinearEquiv.ofBijective τ₀ hbij, fun x w => ?_⟩
  have hτ : (LinearEquiv.ofBijective τ₀ hbij).toLinearMap = τ₀ := LinearMap.ext fun _ => rfl
  rw [hτ, hmap, hφ]

end Core

end CerednikDrinfeld.FormalOmega.QuadrupleUniqueAux

end
