/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.NumberTheory.Modular
public import MathlibExt.Analysis.CKMRVInterpolation.Internal.Growth
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import MathlibExt.NumberTheory.ModularForms.GammaFundamentalSet
import MathlibExt.NumberTheory.ModularForms.ModularGroupFreeProduct

/-!
# The functional equations and their measurable solutions

For an even weight `k`, a sign `ε` and a function `g` with `g(-1/z) = ε zᵏ g(z)`, the functional
equations are `F(z + 2) - 2 F(z + 1) + F(z) = 0` and `F(-1/z) = zᵏ (g(z) - ε F(z))`. They amount to
an affine action of the modular group on triples of values. For measurable `g` this gives a
measurable function, zero on the open fundamental domain, which satisfies the equations at all
points equivalent to a point of that domain, that is almost everywhere.
-/

open UpperHalfPlane ModularGroup MeasureTheory
open scoped MatrixGroups Modular

namespace MathlibExt.Analysis.CKMRVInterpolation.Internal

@[expose] public section

-- The functional equations with right-hand side `g` at the point `z`.
structure SolAt (k : ℕ) (ε : ℂ) (g F : ℍ → ℂ) (z : ℍ) : Prop where
  shift : F (T • T • z) - 2 * F (T • z) + F z = 0
  inv : F (S • z) = (z : ℂ) ^ k * (g z - ε * F z)

-- The right-hand side `g` is compatible with the inversion: `g(-1/z) = ε zᵏ g(z)`.
def Compat (k : ℕ) (ε : ℂ) (g : ℍ → ℂ) : Prop := ∀ z : ℍ, g (S • z) = ε * (z : ℂ) ^ k * g z

-- The third function attached to `F`: the transform of weight `k` of `F(z + 1)` under the
-- inversion.
noncomputable def third (k : ℕ) (F : ℍ → ℂ) (z : ℍ) : ℂ := ((z : ℂ) ^ k)⁻¹ * F (T • S • z)

-- The inhomogeneous term in the shift of the third function.
noncomputable def thirdDefect (k : ℕ) (ε : ℂ) (g : ℍ → ℂ) (z : ℍ) : ℂ :=
  ((z : ℂ) ^ k)⁻¹ * g (T⁻¹ • S • z) - 2 * ε * g z

end

public section

variable {k : ℕ} {ε : ℂ} {g F : ℍ → ℂ}

-- The element `S` of the modular group maps `z` to `-1/z`.
lemma coe_S_smul (z : ℍ) : ((S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
  rw [modular_S_smul]; simp

-- The element `T` of the modular group maps `z` to `z + 1`.
lemma coe_T_smul (z : ℍ) : ((T • z : ℍ) : ℂ) = z + 1 := by
  rw [modular_T_smul, coe_vadd]; simp [add_comm]

private lemma coe_T_inv_smul (z : ℍ) : ((T⁻¹ • z : ℍ) : ℂ) = z - 1 := by
  have := coe_T_zpow_smul_eq z (n := -1)
  simpa [sub_eq_add_neg] using this

-- The inversion `z ↦ -1/z` is an involution.
lemma S_smul_S_smul (z : ℍ) : S • S • z = z := by
  ext; rw [coe_S_smul, coe_S_smul]; simp

-- `T S T = -S T⁻¹ S` in the modular group.
private lemma T_smul_S_smul_T_smul (z : ℍ) : T • S • T • z = S • T⁻¹ • S • z := by
  ext
  have h0 : (z : ℂ) ≠ 0 := ne_zero z
  have h1 : (z : ℂ) + 1 ≠ 0 := by rw [← coe_T_smul]; exact ne_zero _
  have h2 : -(z : ℂ)⁻¹ - 1 ≠ 0 := by
    rw [← coe_S_smul, ← coe_T_inv_smul]; exact ne_zero _
  rw [coe_T_smul, coe_S_smul, coe_T_smul, coe_S_smul, coe_T_inv_smul, coe_S_smul]
  field_simp
  have h3 : -1 - (z : ℂ) ≠ 0 := by
    intro h; apply h1; linear_combination -h
  field_simp
  ring

private lemma coe_pow_S_mul (hk : Even k) (z : ℍ) : ((S • z : ℍ) : ℂ) ^ k * (z : ℂ) ^ k = 1 := by
  have h0 : (z : ℂ) ≠ 0 := ne_zero z
  rw [coe_S_smul, ← mul_pow, neg_mul, inv_mul_cancel₀ h0, hk.neg_one_pow]

-- For even `k`, the `k`th power of `-1/z` is `z⁻ᵏ`.
lemma coe_pow_S (hk : Even k) (z : ℍ) : ((S • z : ℍ) : ℂ) ^ k = ((z : ℂ) ^ k)⁻¹ :=
  eq_inv_of_mul_eq_one_left (coe_pow_S_mul hk z)

private lemma coe_pow_T_inv_S (hk : Even k) (z : ℍ) :
    ((T⁻¹ • S • z : ℍ) : ℂ) ^ k = ((z : ℂ) ^ k)⁻¹ * ((T • z : ℍ) : ℂ) ^ k := by
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  rw [coe_T_inv_smul, coe_S_smul, coe_T_smul, ← inv_pow, ← mul_pow,
    show -(z : ℂ)⁻¹ - 1 = -((z : ℂ)⁻¹ * (z + 1)) by field_simp; ring, hk.neg_pow]

-- The value of `F` at `-1/z + 1` in terms of the third function.
lemma apply_T_smul_S_smul (z : ℍ) : F (T • S • z) = (z : ℂ) ^ k * third k F z := by
  have h0 : (z : ℂ) ^ k ≠ 0 := pow_ne_zero _ (ne_zero z)
  rw [third, mul_inv_cancel_left₀ h0]

-- The value of the third function at `-1/z`, for even `k`.
lemma third_S_smul (hk : Even k) (z : ℍ) : third k F (S • z) = (z : ℂ) ^ k * F (T • z) := by
  rw [third, S_smul_S_smul, coe_pow_S hk, inv_inv]

-- The value of the third function of a solution at `z + 1`, for even `k` and `ε ^ 2 = 1`.
lemma third_T_smul (hk : Even k) (hε : ε ^ 2 = 1) (z : ℍ)
    (h1 : SolAt k ε g F (T⁻¹ • S • z)) (h2 : SolAt k ε g F z) :
    third k F (T • z) = 2 * F z + ε * third k F z + thirdDefect k ε g z := by
  have h0 : (z : ℂ) ^ k ≠ 0 := pow_ne_zero _ (ne_zero z)
  have hT : ((T • z : ℍ) : ℂ) ^ k ≠ 0 := pow_ne_zero _ (ne_zero _)
  have h3 := h1.shift
  rw [smul_inv_smul, apply_T_smul_S_smul (k := k) (F := F), h2.inv] at h3
  rw [third, T_smul_S_smul_T_smul, h1.inv, coe_pow_T_inv_S hk, thirdDefect]
  field_simp
  have h4 : F (T⁻¹ • S • z) =
      2 * ((z : ℂ) ^ k * (g z - ε * F z)) - (z : ℂ) ^ k * third k F z := by
    linear_combination h3
  rw [h4]
  linear_combination (2 * F z * (z : ℂ) ^ k) * hε

/-! ### The action of the modular group on triples of values -/

private lemma S_T_S_T_smul (z : ℍ) : S • T • S • T • z = T⁻¹ • S • z := by
  rw [T_smul_S_smul_T_smul, S_smul_S_smul]

private lemma T_S_T_S_T_smul (z : ℍ) : T • S • T • S • T • z = S • z := by
  rw [S_T_S_T_smul, smul_inv_smul]

private lemma T_inv_S_T_inv_S_smul (z : ℍ) : T⁻¹ • S • T⁻¹ • S • z = S • T • z := by
  rw [← S_T_S_T_smul z, ← S_T_S_T_smul, T_S_T_S_T_smul, S_smul_S_smul]

private lemma coe_pow_T_S_T (hk : Even k) (z : ℍ) :
    ((T • S • T • z : ℍ) : ℂ) ^ k = (z : ℂ) ^ k * (((T • z : ℍ) : ℂ) ^ k)⁻¹ := by
  rw [T_smul_S_smul_T_smul, coe_pow_S hk, coe_pow_T_inv_S hk, mul_inv, inv_inv]

-- The space on which the modular group acts: points with a triple of values.
private abbrev Triples : Type := ℍ × ℂ × ℂ × ℂ

private noncomputable def stepS (k : ℕ) (ε : ℂ) (g : ℍ → ℂ) (p : Triples) : Triples :=
  (S • p.1, (p.1 : ℂ) ^ k * (g p.1 - ε * p.2.1), (p.1 : ℂ) ^ k * p.2.2.2, (p.1 : ℂ) ^ k * p.2.2.1)

private noncomputable def stepT (k : ℕ) (ε : ℂ) (g : ℍ → ℂ) (p : Triples) : Triples :=
  (T • p.1, p.2.2.1, 2 * p.2.2.1 - p.2.1, 2 * p.2.1 + ε * p.2.2.2 + thirdDefect k ε g p.1)

private lemma stepS_stepS (hk : Even k) (hε : ε ^ 2 = 1) (hg : Compat k ε g) (p : Triples) :
    stepS k ε g (stepS k ε g p) = p := by
  obtain ⟨z, v, w, u⟩ := p
  have h0 : (z : ℂ) ^ k ≠ 0 := pow_ne_zero _ (ne_zero z)
  simp only [stepS, S_smul_S_smul, coe_pow_S hk, hg z, Prod.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination v * hε
  · field_simp
  · field_simp

private lemma step_cube (hk : Even k) (hε : ε ^ 2 = 1) (hg : Compat k ε g) (p : Triples) :
    stepS k ε g (stepT k ε g (stepS k ε g (stepT k ε g (stepS k ε g (stepT k ε g p))))) = p := by
  obtain ⟨z, v, w, u⟩ := p
  have h0 : (z : ℂ) ^ k ≠ 0 := pow_ne_zero _ (ne_zero z)
  have h1 : ((T • z : ℍ) : ℂ) ^ k ≠ 0 := pow_ne_zero _ (ne_zero _)
  have e1 : thirdDefect k ε g (S • T • z) =
      ((T • z : ℍ) : ℂ) ^ k * g z - 2 * ε * (ε * ((T • z : ℍ) : ℂ) ^ k * g (T • z)) := by
    rw [thirdDefect, S_smul_S_smul, inv_smul_smul, coe_pow_S hk, inv_inv, hg]
  have e2 : thirdDefect k ε g (T⁻¹ • S • z) = (((z : ℂ) ^ k)⁻¹ * ((T • z : ℍ) : ℂ) ^ k)⁻¹ *
      (ε * ((T • z : ℍ) : ℂ) ^ k * g (T • z)) - 2 * ε * g (T⁻¹ • S • z) := by
    rw [thirdDefect, T_inv_S_T_inv_S_smul, coe_pow_T_inv_S hk, hg]
  have e3 : g (T • S • T • z) = ε * (((z : ℂ) ^ k)⁻¹ * ((T • z : ℍ) : ℂ) ^ k) *
      g (T⁻¹ • S • z) := by
    rw [T_smul_S_smul_T_smul, hg, coe_pow_T_inv_S hk]
  simp only [stepS, stepT, coe_pow_T_S_T hk, e1, e3, S_T_S_T_smul, e2, smul_inv_smul,
    S_smul_S_smul, coe_pow_S hk, hg z, Prod.mk.injEq, true_and]
  simp only [thirdDefect]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination (v + 2 * ε * g (T • z)) * hε
  · field_simp
    linear_combination w * (z : ℂ) ^ k * hε
  · field_simp
    linear_combination (u - 4 * g (T • z) - 2 * g z) * (z : ℂ) ^ k * hε

private lemma stepS_stepT_cube (hk : Even k) (hε : ε ^ 2 = 1) (hg : Compat k ε g) :
    (stepS k ε g ∘ stepT k ε g)^[3] = id := by
  funext p
  exact step_cube hk hε hg p

-- Elements with `s² = 1` and `u³ = 1` of a group are the images of `S` and `S T` under a
-- homomorphism from the modular group.
private lemma exists_hom {G : Type*} [Group G] {s u : G} (hs : s ^ 2 = 1) (hu : u ^ 3 = 1) :
    ∃ φ : SL(2, ℤ) →* G, φ S = s ∧ φ (S * T) = u := by
  obtain ⟨e, he0, he1⟩ := ModularGroup.exists_mulEquiv_freeProduct_quotient_center
  have key : ∀ (n : ℕ) (x : G), x ^ n = 1 → ∃ c : Multiplicative (ZMod n) →* G,
      c (Multiplicative.ofAdd 1) = x := by
    intro n x hx
    refine ⟨AddMonoidHom.toMultiplicativeLeft (ZMod.lift n ⟨zmultiplesHom (Additive G)
      (Additive.ofMul x), by simp [← ofMul_pow, hx]⟩), ?_⟩
    have := ZMod.lift_coe n (⟨zmultiplesHom (Additive G) (Additive.ofMul x),
      by simp [← ofMul_pow, hx]⟩ : {f : ℤ →+ Additive G // f n = 0}) 1
    simp only [Int.cast_one] at this
    simpa using congrArg Additive.toMul this
  choose c hc using key
  let f : (i : Fin 2) → Multiplicative (ZMod (i.val + 2)) →* G := fun i ↦
    match i with
    | 0 => c 2 s hs
    | 1 => c 3 u hu
  refine ⟨(Monoid.CoprodI.lift f).comp (e.symm.toMonoidHom.comp
    (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))), ?_, ?_⟩
  · simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, ← he0]
    simp only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, Monoid.CoprodI.lift_of]
    exact hc 2 s hs
  · simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, ← he1]
    simp only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, Monoid.CoprodI.lift_of]
    exact hc 3 u hu

-- The modular group acts on triples of values, the generators acting by the functional equations.
private lemma exists_action (hk : Even k) (hε : ε ^ 2 = 1) (hg : Compat k ε g)
    (hm : Measurable g) :
    ∃ φ : SL(2, ℤ) →* Equiv.Perm Triples, (∀ p, φ S p = stepS k ε g p) ∧
      (∀ p, φ T p = stepT k ε g p) ∧ (∀ γ p, (φ γ p).1 = γ • p.1) ∧ (∀ γ, Measurable (φ γ)) ∧
      φ (-1) = 1 := by
  have hS := stepS_stepS (g := g) hk hε hg
  have hU := stepS_stepT_cube (g := g) hk hε hg
  let s : Equiv.Perm Triples := ⟨stepS k ε g, stepS k ε g, hS, hS⟩
  let f := stepS k ε g ∘ stepT k ε g
  let u : Equiv.Perm Triples := ⟨f, f ∘ f, fun p ↦ congrFun hU p, fun p ↦ congrFun hU p⟩
  have hs : s ^ 2 = 1 := by
    ext1 p
    exact hS p
  have hu : u ^ 3 = 1 := by
    ext1 p
    exact congrFun hU p
  obtain ⟨φ, h1, h2⟩ := exists_hom hs hu
  have hφS : ∀ p, φ S p = stepS k ε g p := fun p ↦ by rw [h1]; rfl
  have hφT : ∀ p, φ T p = stepT k ε g p := by
    intro p
    apply (φ S).injective
    rw [← Equiv.Perm.mul_apply, ← map_mul, h2, hφS]
    rfl
  have hcS : Measurable (stepS k ε g) := by
    unfold stepS
    have h3 : Measurable fun p : Triples ↦ S • p.1 := (measurable_const_smul S).comp measurable_fst
    have h4 : Measurable fun p : Triples ↦ (p.1 : ℂ) ^ k :=
      (measurable_coe.comp measurable_fst).pow_const k
    have h5 : Measurable fun p : Triples ↦ g p.1 := hm.comp measurable_fst
    fun_prop
  have hcT : Measurable (stepT k ε g) := by
    unfold stepT thirdDefect
    have h3 : Measurable fun p : Triples ↦ T • p.1 := (measurable_const_smul T).comp measurable_fst
    have h4 : Measurable fun p : Triples ↦ (p.1 : ℂ) ^ k :=
      (measurable_coe.comp measurable_fst).pow_const k
    have h5 : Measurable fun p : Triples ↦ g p.1 := hm.comp measurable_fst
    have h6 : Measurable fun p : Triples ↦ g (T⁻¹ • S • p.1) :=
      hm.comp ((measurable_const_smul T⁻¹).comp ((measurable_const_smul S).comp measurable_fst))
    fun_prop
  have hgen := SpecialLinearGroup.SL2Z_generators
  refine ⟨φ, hφS, hφT, ?_, ?_, ?_⟩
  · have : ∀ γ : SL(2, ℤ), ∀ p, (φ γ p).1 = γ • p.1 := by
      intro γ
      have hγ : γ ∈ Subgroup.closure ({S, T} : Set SL(2, ℤ)) := by rw [hgen]; trivial
      induction hγ using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · intro p; rw [hφS]; rfl
        · intro p; rw [hφT]; rfl
      | one => intro p; simp
      | mul x y _ _ hx hy => intro p; rw [map_mul, Equiv.Perm.mul_apply, hx, hy, mul_smul]
      | inv x _ hx =>
        intro p
        have := hx (φ x⁻¹ p)
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
          Equiv.Perm.one_apply] at this
        rw [this, inv_smul_smul]
    exact this
  · have : ∀ γ : SL(2, ℤ), Measurable (φ γ) ∧ Measurable (φ γ⁻¹) := by
      intro γ
      have hγ : γ ∈ Subgroup.closure ({S, T} : Set SL(2, ℤ)) := by rw [hgen]; trivial
      have hSi : φ S⁻¹ = φ S := by
        rw [map_inv, h1, inv_eq_iff_mul_eq_one, ← sq, hs]
      have hmS : Measurable (φ S) := by
        rw [show (φ S : Triples → Triples) = stepS k ε g from funext hφS]; exact hcS
      have hmT : Measurable (φ T) := by
        rw [show (φ T : Triples → Triples) = stepT k ε g from funext hφT]; exact hcT
      induction hγ using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · exact ⟨hmS, by rw [hSi]; exact hmS⟩
        · refine ⟨hmT, ?_⟩
          have : φ T⁻¹ = φ (S * T) * φ (S * T) * φ S := by
            have h3 : φ (S * T) * φ (S * T) = (φ (S * T))⁻¹ := by
              rw [eq_inv_iff_mul_eq_one, ← sq, ← pow_succ, h2, hu]
            rw [h3, map_mul, mul_inv_rev, inv_mul_cancel_right, map_inv]
          rw [this, map_mul]
          exact ((hmS.comp hmT).comp (hmS.comp hmT)).comp hmS
      | one => simp only [map_one, inv_one]; exact ⟨measurable_id, measurable_id⟩
      | mul x y _ _ hx hy =>
        rw [mul_inv_rev, map_mul, map_mul]
        exact ⟨hx.1.comp hy.1, hy.2.comp hx.2⟩
      | inv x _ hx => rw [inv_inv]; exact ⟨hx.2, hx.1⟩
    exact fun γ ↦ (this γ).1
  · have : (-1 : SL(2, ℤ)) = S * S := by decide
    rw [this, map_mul, h1, ← sq, hs]

end

private instance countable_modularGroup : Countable SL(2, ℤ) := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  exact inferInstanceAs (Countable {A : Matrix (Fin 2) (Fin 2) ℤ // A.det = 1})

@[expose] public section

-- The points of the upper half-plane equivalent to a point of the open fundamental domain.
def generic : Set ℍ := {z | ∃ γ : SL(2, ℤ), γ • z ∈ 𝒟ᵒ}

end

public section

variable {k : ℕ} {ε : ℂ}

-- The set `generic` is invariant under the modular group.
lemma smul_mem_generic {z : ℍ} (hz : z ∈ generic) (γ : SL(2, ℤ)) : γ • z ∈ generic := by
  obtain ⟨δ, h⟩ := hz
  exact ⟨δ * γ⁻¹, by rwa [mul_smul, inv_smul_smul]⟩

-- Almost every point of the upper half-plane is in `generic`.
lemma ae_mem_generic : ∀ᵐ z : ℍ, z ∈ generic := by
  have h : ∀ᵐ z : ℍ, ∀ γ : SL(2, ℤ), γ • z ∉ 𝒟 \ 𝒟ᵒ := by
    rw [ae_all_iff]
    intro γ
    have h1 : volume ((fun z : ℍ ↦ γ • z) ⁻¹' (𝒟 \ 𝒟ᵒ)) = 0 := by
      have := measure_preimage_smul (μ := (volume : Measure ℍ))
        (Matrix.SpecialLinearGroup.mapGL ℝ γ) (𝒟 \ 𝒟ᵒ)
      exact this.trans ModularGroup.volume_fd_diff_fdo
    exact measure_eq_zero_iff_ae_notMem.mp h1
  filter_upwards [h] with z hz
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd z
  exact ⟨γ, by_contra fun hn ↦ hz γ ⟨hγ, hn⟩⟩

-- The set `generic` is measurable.
lemma measurableSet_generic : MeasurableSet generic := by
  have : generic = ⋃ γ : SL(2, ℤ), (fun z : ℍ ↦ γ • z) ⁻¹' 𝒟ᵒ := by
    ext z; simp [generic]
  rw [this]
  exact MeasurableSet.iUnion fun γ ↦
    measurable_const_smul γ (ModularGroup.isOpen_fdo.measurableSet)

-- A point of `generic` in the closed fundamental domain is in the open one.
lemma mem_fdo_of_mem_generic {z : ℍ} (hz : z ∈ generic) (h : z ∈ 𝒟) : z ∈ 𝒟ᵒ := by
  obtain ⟨γ, hγ⟩ := hz
  have h1 : γ⁻¹ • γ • z ∈ 𝒟 := by rwa [inv_smul_smul]
  rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd hγ h1 with h2 | h2
  · rw [inv_eq_one] at h2; simpa [h2] using hγ
  · rw [inv_eq_iff_eq_inv] at h2
    rw [h2, inv_neg, inv_one] at hγ
    simpa using hγ

-- Let `k` be even, `ε ^ 2 = 1`, and let `g` be measurable and compatible with the inversion. Then
-- there is a measurable function `F` which satisfies the functional equations at all points of
-- `generic` and which vanishes, together with `F(z + 1)` and `F(-1/z + 1)`, on the open fundamental
-- domain.
theorem exists_measurable_solution (hk : Even k) (hε : ε ^ 2 = 1) {g : ℍ → ℂ}
    (hm : Measurable g) (hg : Compat k ε g) :
    ∃ F : ℍ → ℂ, Measurable F ∧ (∀ z ∈ generic, SolAt k ε g F z) ∧
      ∀ z ∈ 𝒟ᵒ, F z = 0 ∧ F (T • z) = 0 ∧ F (T • S • z) = 0 := by
  obtain ⟨φ, hS, hT, hfst, hmeas, hneg⟩ := exists_action hk hε hg hm
  let H (γ : SL(2, ℤ)) (z : ℍ) : ℂ × ℂ × ℂ := (φ γ⁻¹ (γ • z, 0, 0, 0)).2
  have hH : ∀ γ, Measurable (H γ) := by
    intro γ
    have h1 : Measurable fun z : ℍ ↦ ((γ • z, 0, 0, 0) : Triples) :=
      (measurable_const_smul γ).prodMk measurable_const
    exact measurable_snd.comp ((hmeas γ⁻¹).comp h1)
  have hopen : ∀ γ : SL(2, ℤ), MeasurableSet {z : ℍ | γ • z ∈ 𝒟ᵒ} := fun γ ↦
    measurable_const_smul γ (ModularGroup.isOpen_fdo.measurableSet)
  obtain ⟨F, hF, hFeq⟩ := exists_measurable_piecewise (fun γ : SL(2, ℤ) ↦ {z : ℍ | γ • z ∈ 𝒟ᵒ})
    hopen H hH (by
      rintro γ δ - z ⟨h1, h2⟩
      have h3 : (δ * γ⁻¹) • γ • z ∈ 𝒟ᵒ := by rwa [mul_smul, inv_smul_smul]
      rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo h1 h3 with h4 | h4
      · rw [mul_inv_eq_one] at h4; rw [h4]
      · rw [mul_inv_eq_iff_eq_mul, neg_one_mul] at h4
        have h5 : φ δ⁻¹ = φ γ⁻¹ := by
          rw [h4, ← neg_one_mul, mul_inv_rev, map_mul, map_inv φ (-1), hneg, inv_one, mul_one]
        change (φ γ⁻¹ (γ • z, 0, 0, 0)).2 = (φ δ⁻¹ (δ • z, 0, 0, 0)).2
        rw [h5, h4, ModularGroup.SL_neg_smul])
  -- the triple at `γ z` is obtained from the triple at `z` by the action
  have hequiv : ∀ z ∈ generic, ∀ δ : SL(2, ℤ), (δ • z, F (δ • z)) = φ δ (z, F z) := by
    rintro z ⟨γ, hγ⟩ δ
    have h1 : F z = H γ z := hFeq γ hγ
    have h2 : F (δ • z) = H (γ * δ⁻¹) (δ • z) :=
      hFeq (γ * δ⁻¹) (by
        change (γ * δ⁻¹) • δ • z ∈ 𝒟ᵒ
        rwa [mul_smul, inv_smul_smul])
    have h3 : (z, F z) = φ γ⁻¹ (γ • z, 0, 0, 0) := by
      refine Prod.ext ?_ h1
      rw [hfst, inv_smul_smul]
    have h4 : (δ • z, F (δ • z)) = φ (γ * δ⁻¹)⁻¹ (γ • z, 0, 0, 0) := by
      refine Prod.ext ?_ ?_
      · rw [hfst, mul_inv_rev, inv_inv, mul_smul, inv_smul_smul]
      · rw [h2]
        change (φ (γ * δ⁻¹)⁻¹ ((γ * δ⁻¹) • δ • z, 0, 0, 0)).2 = _
        rw [mul_smul, inv_smul_smul]
    rw [h4, h3, mul_inv_rev, inv_inv, map_mul, Equiv.Perm.mul_apply]
  have hz0 : ∀ z ∈ 𝒟ᵒ, F z = 0 := by
    intro z hz
    have h1 : F z = H 1 z := hFeq 1 (by simpa using hz)
    rw [h1]
    simp only [H, inv_one, map_one, one_smul, Equiv.Perm.one_apply]
    rfl
  have hTz : ∀ z ∈ generic, F (T • z) = ((F z).2.1, 2 * (F z).2.1 - (F z).1,
      2 * (F z).1 + ε * (F z).2.2 + thirdDefect k ε g z) := by
    intro z hz
    have := congrArg Prod.snd (hequiv z hz T)
    rw [hT] at this
    exact this
  have hSz : ∀ z ∈ generic, F (S • z) = ((z : ℂ) ^ k * (g z - ε * (F z).1),
      (z : ℂ) ^ k * (F z).2.2, (z : ℂ) ^ k * (F z).2.1) := by
    intro z hz
    have := congrArg Prod.snd (hequiv z hz S)
    rw [hS] at this
    exact this
  refine ⟨fun z ↦ (F z).1, measurable_fst.comp hF, fun z hz ↦ ⟨?_, ?_⟩, fun z hz ↦ ⟨?_, ?_, ?_⟩⟩
  · simp only [hTz _ (smul_mem_generic hz T), hTz z hz]
    ring
  · simp only [hSz z hz]
  · simp only [hz0 z hz]; rfl
  · simp only [hTz z ⟨1, by simpa using hz⟩, hz0 z hz]; rfl
  · have hz' : z ∈ generic := ⟨1, by simpa using hz⟩
    simp only [hTz _ (smul_mem_generic hz' S), hSz z hz', hz0 z hz]
    simp

end

end MathlibExt.Analysis.CKMRVInterpolation.Internal
