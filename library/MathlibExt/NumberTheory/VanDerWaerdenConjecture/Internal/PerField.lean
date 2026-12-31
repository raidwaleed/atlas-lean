/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal.SmallDegrees

/-!
# Van der Waerden's conjecture: polynomials from one field, with the discriminant

A non-rational algebraic integer of a primitive field of discriminant `D` has a conjugate of size
at least `|D| ^ (1 / (n (n - 1))) / 2`, and the resulting saving in the count of polynomials with a
given root field.

The per-field saving exponent `1 / (n (n - 1))` is due to R. J. Lemke Oliver and F. Thorne, as
cited in Bhargava; it is used here in degree 4.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal

open Function Polynomial Filter

noncomputable section

attribute [local instance] algClosureK algClosedK normalK galoisK splitK

open scoped Pointwise ComplexConjugate
open MulAction

variable {a b n H : ℕ} {g : Fin a → K[X]} {p : ℤ[X]}
variable {t : ℕ}
variable {p' : ℤ[X]} {g' : Fin a → K[X]}

open NumberField
open scoped NumberField

attribute [local instance] nf galL

attribute [local instance] field_nf

section FourFive

open scoped NNReal IntermediateField
/-- The discriminant of a number field has absolute value at least `1`. -/
lemma one_le_abs_discr (E : NF) : (1 : ℝ) ≤ (|NumberField.discr E.val| : ℝ) := by
  have h := NumberField.discr_ne_zero E.val
  have : (1 : ℤ) ≤ |NumberField.discr E.val| := Int.one_le_abs h
  exact_mod_cast this

private lemma sum_card_Ioi_mul_two (m : ℕ) :
    (∑ i : Fin m, (Finset.Ioi i).card) * 2 = m * (m - 1) := by
  simp_rw [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ m - 1 - i), Finset.sum_range_reflect (fun i ↦ i),
    Finset.sum_range_id_mul_two]

/-- The absolute field discriminant is at most the absolute discriminant of a power basis with
integral generator. -/
private lemma abs_discr_le_powerBasis {F : Type} [Field F] [NumberField F] (pb : PowerBasis ℚ F)
    (hint : IsIntegral ℤ pb.gen) :
    |(NumberField.discr F : ℚ)| ≤ |Algebra.discr ℚ pb.basis| := by
  classical
  let b := (integralBasis F).reindex ((integralBasis F).indexEquiv pb.basis)
  have hb : Algebra.discr ℚ b = (NumberField.discr F : ℚ) := by
    rw [NumberField.coe_discr, Module.Basis.coe_reindex, Algebra.discr_reindex]
  -- the integral powers of the generator have integral coordinates in the integral basis
  have hP : IsIntegral ℤ (b.toMatrix pb.basis).det := IsIntegral.det fun i j ↦ by
    let w : 𝓞 F := ⟨pb.basis j, by rw [pb.coe_basis]; exact hint.pow _⟩
    rw [Module.Basis.toMatrix_apply, Module.Basis.repr_reindex_apply,
      show pb.basis j = algebraMap (𝓞 F) F w from rfl, NumberField.integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hP
  have key : Algebra.discr ℚ pb.basis = (z : ℚ) ^ 2 * (NumberField.discr F : ℚ) := by
    rw [← hb, ← eq_intCast (algebraMap ℤ ℚ) z, hz, ← Algebra.discr_of_matrix_vecMul,
      Module.Basis.toMatrix_map_vecMul]
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact Algebra.discr_not_zero_of_basis ℚ pb.basis (by rw [key]; simp)
  rw [key, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs (pow_ne_zero 2 hz0))

/-- An algebraic integer generating a number field of degree `n ≥ 2` and discriminant `D` has a
conjugate of size at least `|D| ^ (1 / (n (n - 1))) / 2`. -/
private theorem house_lower_aux {F : Type} [Field F] [NumberField F] {n : ℕ} (hn : 2 ≤ n)
    (hd : Module.finrank ℚ F = n) {x : F} (hx : IsIntegral ℤ x) (hgen' : ℚ⟮x⟯ = ⊤) :
    ∃ σ : F →ₐ[ℚ] ℂ, (|NumberField.discr F| : ℝ) ^ ((1 : ℝ) / (n * (n - 1))) / 2 ≤
      ‖σ x‖ := by
  classical
  have hxi : IsIntegral ℚ x := hx.tower_top
  have hgen : Algebra.adjoin ℚ ({x} : Set F) = ⊤ :=
    Algebra.adjoin_eq_top_of_primitive_element hxi.isAlgebraic hgen'
  let pb := PowerBasis.ofAdjoinEqTop hxi hgen
  have hdim : pb.dim = n := by rw [← pb.finrank, hd]
  have : Nonempty (F →ₐ[ℚ] ℂ) :=
    Fintype.card_pos_iff.mp (by rw [AlgHom.card]; exact Module.finrank_pos)
  obtain ⟨σ, hσ⟩ := Finite.exists_max fun τ : F →ₐ[ℚ] ℂ ↦ ‖τ x‖
  refine ⟨σ, ?_⟩
  have hc : Fintype.card (Fin pb.dim) = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [Fintype.card_fin, AlgHom.card, pb.finrank]
  let e := Fintype.equivOfCardEq hc
  have hprod := Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e
  set h := ‖σ x‖ with hh
  have h0 : 0 ≤ h := norm_nonneg _
  have hdiff : ∀ i j : Fin pb.dim, ‖e j pb.gen - e i pb.gen‖ ≤ 2 * h := by
    intro i j
    change ‖e j x - e i x‖ ≤ 2 * h
    calc ‖e j x - e i x‖ ≤ ‖e j x‖ + ‖e i x‖ := norm_sub_le _ _
      _ ≤ h + h := add_le_add (hσ _) (hσ _)
      _ = 2 * h := by ring
  have hnorm : ‖algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis)‖ =
      |((Algebra.discr ℚ pb.basis : ℚ) : ℝ)| := by
    rw [eq_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  have hbound : |((Algebra.discr ℚ pb.basis : ℚ) : ℝ)| ≤ (2 * h) ^ (n * (n - 1)) := by
    rw [← hnorm, hprod, norm_prod]
    calc ∏ i, ‖∏ j ∈ Finset.Ioi i, (e j pb.gen - e i pb.gen) ^ 2‖
        ≤ ∏ i : Fin pb.dim, ∏ j ∈ Finset.Ioi i, (2 * h) ^ 2 := by
          simp_rw [norm_prod, norm_pow]
          gcongr
          exact hdiff _ _
      _ = (2 * h) ^ (n * (n - 1)) := by
          simp only [Finset.prod_const, Finset.prod_pow_eq_pow_sum, ← pow_mul]
          congr 1
          rw [← hdim, ← Finset.mul_sum]
          linarith [sum_card_Ioi_mul_two pb.dim]
  have hD : (|NumberField.discr F| : ℝ) ≤ (2 * h) ^ (n * (n - 1)) := by
    have h1 := abs_discr_le_powerBasis pb (show IsIntegral ℤ pb.gen from hx)
    have h2 : ((|(NumberField.discr F : ℚ)| : ℚ) : ℝ) ≤ ((|Algebra.discr ℚ pb.basis| : ℚ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    exact h2.trans hbound
  have hm : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  have h3 : (|NumberField.discr F| : ℝ) ^ (((n * (n - 1) : ℕ) : ℝ)⁻¹) ≤ 2 * h := by
    rw [Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by exact_mod_cast hm),
      Real.rpow_natCast]
    exact hD
  rw [Nat.cast_mul, Nat.cast_pred (by omega), ← one_div] at h3
  linarith

/-- A non-rational algebraic integer of a primitive field has a conjugate of size at least
`|D| ^ (1 / (n (n - 1))) / 2`. -/
private theorem house_lower {E : NF} {n : ℕ} (hn : 2 ≤ n) (hd : Module.finrank ℚ E.val = n)
    (hprim : primitiveField E.val) {x : E.val} (hx : IsIntegral ℤ x)
    (hq : x ∉ Set.range (algebraMap ℚ E.val)) :
    ∃ σ : E.val →ₐ[ℚ] ℂ, (|NumberField.discr E.val| : ℝ) ^ ((1 : ℝ) / (n * (n - 1))) / 2 ≤
      ‖σ x‖ := by
  have hbot : x ∉ (⊥ : IntermediateField ℚ E.val) := fun h ↦ hq (IntermediateField.mem_bot.mp h)
  exact house_lower_aux hn hd hx (hprim x hbot)

/-- Integral generators of a primitive field with bounded `vol`, counted with the saving
`μ` coming from `house_lower`. -/
private theorem pack_disc {E : NF} {n : ℕ} (hn : 2 ≤ n) (hd : Module.finrank ℚ E.val = n)
    (hprim : primitiveField E.val) {T : ℝ} {k : ℕ} (hT : 1 ≤ T) (hTk : T ≤ 2 ^ k)
    (S : Set E.val) (hS : ∀ x ∈ S, IsIntegral ℤ x ∧ x ∉ Set.range (algebraMap ℚ E.val) ∧
      vol x ≤ T) :
    S.Finite ∧ (S.ncard : ℝ) ≤ ((k : ℝ) + 1) ^ n * (100 ^ n * T) /
      max 1 ((|NumberField.discr E.val| : ℝ) ^ ((1 : ℝ) / (n * (n - 1))) / 2) := by
  classical
  set μ : ℝ := (|NumberField.discr E.val| : ℝ) ^ ((1 : ℝ) / (n * (n - 1))) / 2 with hμdef
  obtain ⟨hf, hc⟩ := shell_pack hT (by norm_num : (1 : ℝ) ≤ 2) hTk S
    (fun x hx ↦ ⟨(hS x hx).1, (hS x hx).2.2⟩)
  refine ⟨hf, ?_⟩
  have h100 : (30 : ℝ) * 4 ^ n ≤ 100 ^ n := by
    have h1 : (100 : ℝ) ^ n = 25 ^ n * 4 ^ n := by rw [← mul_pow]; norm_num
    have h2 : (25 : ℝ) ^ 2 ≤ 25 ^ n := pow_le_pow_right₀ (by norm_num) hn
    rw [h1]
    have h3 : (0 : ℝ) ≤ 4 ^ n := by positivity
    nlinarith
  rcases le_or_gt μ 1 with hμ | hμ
  · rw [max_eq_left hμ, div_one]
    rw [hd] at hc
    refine hc.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h4 : (2 * 2 : ℝ) ^ n = 4 ^ n := by norm_num
    rw [h4, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h100 (by linarith)
  rw [max_eq_right hμ.le]
  have hμ0 : 0 < μ := by linarith
  have hcardE : Fintype.card (E.val →ₐ[ℚ] ℂ) = n := by rw [AlgHom.card, hd]
  -- dyadic bins of each conjugate, as in `shell_pack` with `B = 2`
  have hex : ∀ (x : E.val) (σ : E.val →ₐ[ℚ] ℂ), x ∈ S → ∃ i : Fin (k + 1),
      (2 : ℝ) ^ i.val ≤ max 1 ‖σ x‖ ∧ max 1 ‖σ x‖ ≤ 2 ^ (i.val + 1) := fun x σ hx ↦
    shells (by norm_num) (le_max_left _ _) ((vol_bound (hS x hx).2.2 σ).trans hTk)
  choose! bins hbnd using hex
  -- pitches, and an embedding of least pitch in each bin
  let P (b : (E.val →ₐ[ℚ] ℂ) → Fin (k + 1)) (σ : E.val →ₐ[ℚ] ℂ) : ℝ := pitch 2 (b σ).val
  have hP4 : ∀ b σ, 4 ≤ P b σ := by
    intro b σ
    simp only [P, pitch]
    have : (1 : ℝ) ≤ 2 ^ (b σ).val := one_le_pow₀ (by norm_num)
    rw [pow_succ]; nlinarith
  have : Nonempty (E.val →ₐ[ℚ] ℂ) := Fintype.card_pos_iff.mp (by omega)
  choose τ hτ using fun b ↦ Finite.exists_min (P b)
  -- cell widths: fine at the embedding of least pitch, coarse elsewhere
  let w (b : (E.val →ₐ[ℚ] ℂ) → Fin (k + 1)) (σ : E.val →ₐ[ℚ] ℂ) : ℝ :=
    if σ = τ b then 1 / 2 else μ / 2
  have hw0 : ∀ b σ, 0 < w b σ := by
    intro b σ; simp only [w]; split_ifs <;> positivity
  have hwμ : ∀ b σ, w b σ ≤ μ / 2 := by
    intro b σ; simp only [w]; split_ifs <;> linarith
  let ri (y : ℂ) : ℝ := y.re + y.im
  let slot (b : (E.val →ₐ[ℚ] ℂ) → Fin (k + 1)) (x : E.val) (σ : E.val →ₐ[ℚ] ℂ) : ℤ :=
    ⌊ri (σ x) / w b σ⌋
  -- two elements with the same slots are equal
  have hinj : ∀ b, ∀ x ∈ S, ∀ y ∈ S, slot b x = slot b y → x = y := by
    intro b x hx y hy he
    by_contra hxy
    have hclose : ∀ σ : E.val →ₐ[ℚ] ℂ, |ri (σ (x - y))| < w b σ := by
      intro σ
      have h := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun he σ)
      rw [← sub_div, abs_div, abs_of_pos (hw0 b σ), div_lt_one (hw0 b σ)] at h
      convert h using 2
      simp only [ri, map_sub, Complex.sub_re, Complex.sub_im]
      ring
    have hsmall : ∀ σ : E.val →ₐ[ℚ] ℂ, ‖σ (x - y)‖ < μ := by
      intro σ
      have h1 := abs_lt.mp (hclose σ)
      have h2 := abs_lt.mp (hclose (embConj σ))
      simp only [ri, embConj_apply, Complex.conj_re, Complex.conj_im] at h1 h2
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      rcases abs_cases (σ (x - y)).re with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      rcases abs_cases (σ (x - y)).im with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
      · rw [ha, hb]; linarith [hwμ b σ, hwμ b (embConj σ)]
    have hint := (hS x hx).1.sub (hS y hy).1
    by_cases hq : x - y ∈ Set.range (algebraMap ℚ E.val)
    · obtain ⟨q, hq⟩ := hq
      rw [← hq, isIntegral_algebraMap_iff] at hint
      obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact hxy (sub_eq_zero.mp (by simpa using hq.symm))
      have hτc := hclose (τ b)
      have hre : ri (τ b (x - y)) = a := by rw [← hq, AlgHom.commutes]; simp [ri]
      have hwτ : w b (τ b) = 1 / 2 := by simp [w]
      rw [hre, hwτ] at hτc
      have h1 : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha0
      linarith
    · obtain ⟨σ, hσ⟩ := house_lower hn hd hprim hint hq
      linarith [hsmall σ]
  -- the count in one bin
  have hbin : ∀ b : (E.val →ₐ[ℚ] ℂ) → Fin (k + 1),
      ((S ∩ {x | bins x = b}).ncard : ℝ) ≤ 24 ^ n * T / μ := by
    intro b
    rcases (S ∩ {x | bins x = b}).eq_empty_or_nonempty with he | ⟨x₀, hx₀S, hx₀b⟩
    · rw [he, Set.ncard_empty, Nat.cast_zero]; positivity
    have hx₀b' : bins x₀ = b := hx₀b
    have hprod : ∏ σ, P b σ ≤ 4 ^ n * T := by
      calc ∏ σ, P b σ ≤ ∏ σ : E.val →ₐ[ℚ] ℂ, 4 * max 1 ‖σ x₀‖ := by
            apply Finset.prod_le_prod₀ (fun σ _ ↦ by linarith [hP4 b σ])
            intro σ _
            have h := (hbnd x₀ σ hx₀S).1
            rw [hx₀b'] at h
            simp only [P, pitch]
            rw [pow_succ]; nlinarith
        _ = 4 ^ n * vol x₀ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcardE]; rfl
        _ ≤ 4 ^ n * T := mul_le_mul_of_nonneg_left (hS x₀ hx₀S).2.2 (by positivity)
    have hbig : ∃ σ₁, σ₁ ≠ τ b ∧ 2 * μ ≤ P b σ₁ := by
      obtain ⟨σ₀, hσ₀⟩ := house_lower hn hd hprim (hS x₀ hx₀S).1 (hS x₀ hx₀S).2.1
      have h0 : 2 * μ ≤ P b σ₀ := by
        have h := (hbnd x₀ σ₀ hx₀S).2
        rw [hx₀b'] at h
        simp only [P, pitch]
        have := le_max_right 1 ‖σ₀ x₀‖
        linarith
      by_cases h : σ₀ = τ b
      · obtain ⟨σ₁, hσ₁⟩ := Fintype.exists_ne_of_one_lt_card (by omega) (τ b)
        exact ⟨σ₁, hσ₁, (h ▸ h0).trans (hτ b σ₁)⟩
      · exact ⟨σ₀, h, h0⟩
    obtain ⟨σ₁, hσ₁τ, hσ₁⟩ := hbig
    let Mx (σ : E.val →ₐ[ℚ] ℂ) : ℕ := ⌊P b σ / w b σ⌋₊ + 1
    let A := Fintype.piFinset fun σ ↦ Finset.Icc (-(Mx σ : ℤ)) (Mx σ)
    have hmem : ∀ x ∈ S ∩ {x | bins x = b}, slot b x ∈ (A : Set _) := by
      rintro x ⟨hxS, hxb⟩
      have hxb' : bins x = b := hxb
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro σ
      have hw := hw0 b σ
      have hr : |ri (σ x)| ≤ P b σ := by
        have h := (hbnd x σ hxS).2
        rw [hxb'] at h
        have h1 := abs_add_le (σ x).re (σ x).im
        have := Complex.abs_re_le_norm (σ x)
        have := Complex.abs_im_le_norm (σ x)
        simp only [ri, P, pitch]
        have := le_max_right 1 ‖σ x‖
        linarith
      have hM : P b σ / w b σ < (Mx σ : ℝ) := by
        simp only [Mx]; push_cast; exact Nat.lt_floor_add_one _
      have hdiv : |ri (σ x) / w b σ| ≤ P b σ / w b σ := by
        rw [abs_div, abs_of_pos hw]; exact div_le_div_of_nonneg_right hr hw.le
      have h' := abs_le.mp (hdiv.trans hM.le)
      exact Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by push_cast; exact h'.1),
        by exact_mod_cast (Int.floor_le _).trans h'.2⟩
    have hcardA : (S ∩ {x | bins x = b}).ncard ≤ A.card := by
      have h := Set.ncard_le_ncard_of_injOn (slot b) hmem
        (fun x hx y hy he ↦ hinj b x hx.1 y hy.1 he) A.finite_toSet
      rwa [Set.ncard_coe_finset] at h
    have hA : (A.card : ℝ) = ∏ σ, (2 * (Mx σ : ℝ) + 1) := by
      rw [Fintype.card_piFinset, Nat.cast_prod]
      refine Finset.prod_congr rfl fun σ _ ↦ ?_
      rw [Int.card_Icc]
      have : (Mx σ : ℤ) + 1 - -(Mx σ : ℤ) = ((2 * Mx σ + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]; push_cast; ring
    let g (σ : E.val →ₐ[ℚ] ℂ) : ℝ := 6 * P b σ * (if σ = σ₁ then μ⁻¹ else 1)
    have hfac : ∀ σ, 2 * (Mx σ : ℝ) + 1 ≤ g σ := by
      intro σ
      have hw := hw0 b σ
      have hfl : (⌊P b σ / w b σ⌋₊ : ℝ) ≤ P b σ / w b σ :=
        Nat.floor_le (div_nonneg (by linarith [hP4 b σ]) hw.le)
      have hMx : 2 * (Mx σ : ℝ) + 1 ≤ 2 * (P b σ / w b σ) + 3 := by
        simp only [Mx]; push_cast; linarith
      have hP := hP4 b σ
      have hcoarse (h : σ ≠ τ b) : P b σ / w b σ = 2 * (P b σ / μ) := by
        simp only [w, ite_eq_right h]; field_simp
      simp only [g]
      by_cases h1 : σ = σ₁
      · subst h1
        rw [ite_eq_left rfl, ← div_eq_mul_inv, mul_div_assoc]
        have h3 : 2 ≤ P b σ / μ := (le_div_iff₀ hμ0).mpr hσ₁
        linarith [hcoarse hσ₁τ]
      · rw [ite_eq_right h1, mul_one]
        by_cases h2 : σ = τ b
        · have hfine : P b σ / w b σ = 2 * P b σ := by simp only [w, ite_eq_left h2]; ring
          linarith
        · linarith [hcoarse h2, div_le_self (by linarith : 0 ≤ P b σ) hμ.le]
    have hg : ∏ σ, g σ = 6 ^ n * (∏ σ, P b σ) / μ := by
      simp only [g]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        hcardE, Finset.prod_ite_eq' Finset.univ σ₁ (fun _ ↦ μ⁻¹)]
      simp only [Finset.mem_univ, ite_true]
      ring
    calc ((S ∩ {x | bins x = b}).ncard : ℝ) ≤ A.card := by exact_mod_cast hcardA
      _ = ∏ σ, (2 * (Mx σ : ℝ) + 1) := hA
      _ ≤ ∏ σ, g σ := Finset.prod_le_prod₀ (fun σ _ ↦ by positivity) (fun σ _ ↦ hfac σ)
      _ = 6 ^ n * (∏ σ, P b σ) / μ := hg
      _ ≤ 6 ^ n * (4 ^ n * T) / μ := by
          apply div_le_div_of_nonneg_right _ hμ0.le
          exact mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 24 ^ n * T / μ := by
          rw [← mul_assoc, ← mul_pow]; norm_num
  -- sum over the bins
  have hsum : S.ncard ≤ ∑ b, (S ∩ {x | bins x = b}).ncard := by
    have h := Finset.set_ncard_biUnion_le Finset.univ fun b ↦ S ∩ {x | bins x = b}
    rwa [show ⋃ b ∈ Finset.univ, S ∩ {x | bins x = b} = S by ext; simp] at h
  have hcardB : ((Finset.univ : Finset ((E.val →ₐ[ℚ] ℂ) → Fin (k + 1))).card : ℝ) =
      ((k : ℝ) + 1) ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcardE]; push_cast; ring
  calc (S.ncard : ℝ) ≤ ∑ b, ((S ∩ {x | bins x = b}).ncard : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _b : (E.val →ₐ[ℚ] ℂ) → Fin (k + 1), 24 ^ n * T / μ := Finset.sum_le_sum fun b _ ↦ hbin b
    _ = ((k : ℝ) + 1) ^ n * (24 ^ n * T) / μ := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardB, ← mul_div_assoc]
    _ ≤ ((k : ℝ) + 1) ^ n * (100 ^ n * T) / μ := by gcongr; norm_num

private lemma not_rat_of_gen {E : NF} {n : ℕ} (hn : 2 ≤ n) (hd : Module.finrank ℚ E.val = n)
    {x : E.val}
    (hg : Algebra.adjoin ℚ ({x} : Set E.val) = ⊤) : x ∉ Set.range (algebraMap ℚ E.val) := by
  rintro ⟨q, rfl⟩
  have h : (⊥ : Subalgebra ℚ E.val) = ⊤ := by
    rw [← hg, eq_comm, ← le_bot_iff, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact Subalgebra.algebraMap_mem _ q
  have := Subalgebra.bot_eq_top_iff_finrank_eq_one.mp h
  omega

private lemma fromField_card_pack {E : NF} {n H : ℕ} (hn : 3 ≤ n) (hd : Module.finrank ℚ E.val = n)
    (hprim : primitiveField E.val) (hH : 1 ≤ H) {k : ℕ} (hk : (n + 1 : ℝ) * H ≤ 2 ^ k) :
    ((fromField E.val n H).ncard : ℝ) ≤ ((k : ℝ) + 1) ^ n * (100 ^ n * ((n + 1 : ℝ) * H)) /
      max 1 ((|NumberField.discr E.val| : ℝ) ^ ((1 : ℝ) / (n * (n - 1))) / 2) := by
  classical
  let S := {x : E.val | IsIntegral ℤ x ∧ x ∉ Set.range (algebraMap ℚ E.val) ∧
    vol x ≤ (n + 1 : ℝ) * H}
  have ht : (1 : ℝ) ≤ (n + 1 : ℝ) * H :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by exact_mod_cast hH)
  obtain ⟨hf, hc⟩ := pack_disc (by omega) hd hprim ht hk S (fun _ h ↦ h)
  -- each counted polynomial is the minimal polynomial of an element of `S`
  have hsub : fromField E.val n H ⊆ minpoly ℤ '' S := by
    rintro p ⟨hp, x, hx, hg⟩
    have hxi : IsIntegral ℤ x := ⟨p, hp.1.1, by rwa [qpoly, aeval_map_algebraMap, aeval_def] at hx⟩
    refine ⟨x, ⟨hxi, not_rat_of_gen (by omega) hd hg,
        (vol_eq hp hx hg hd).trans_le (box_M hH hp.1)⟩,
      Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int ?_⟩
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hxi]
    exact (minpoly.eq_of_irreducible_of_monic hp.2.1 hx (hp.1.1.map _)).symm
  exact (Nat.cast_le.mpr ((Set.ncard_le_ncard hsub (hf.image _)).trans
    (Set.ncard_image_le hf))).trans hc

/-- For `n ≥ 3` and `H ≥ 2`, the discriminant saving for exceptional polynomials from a primitive
degree-`n` field. -/
theorem fromField_card_disc (n : ℕ) (hn : 3 ≤ n) : ∃ C : ℝ, ∀ H : ℕ, 2 ≤ H → ∀ E : NF,
    primitiveField E.val → Module.finrank ℚ E.val = n →
    ((fromField E.val n H).ncard : ℝ) ≤ C * Real.log H ^ n * H /
      (|NumberField.discr E.val| : ℝ) ^ ((1 : ℝ) / (n * (n - 1))) := by
  set c : ℝ := (Real.log ((n : ℝ) + 1) / Real.log 2 + 3) / Real.log 2
  refine ⟨c ^ n * 100 ^ n * ((n : ℝ) + 1) * 2, fun H hH E hprim hd ↦ ?_⟩
  have hH1 : 1 ≤ H := by omega
  have hHr : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlH : Real.log 2 ≤ Real.log H := Real.log_le_log (by norm_num) hHr
  set m : ℕ := (n + 1) * H
  have hm0 : m ≠ 0 := by positivity
  set k : ℕ := Nat.log 2 m + 1
  have hk : (n + 1 : ℝ) * H ≤ 2 ^ k := by
    have := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m).le
    have h' : ((m : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast this
    push_cast [m] at h'; linarith
  have hkl : (k : ℝ) + 1 ≤ c * Real.log H := by
    have h1 : ((2 ^ Nat.log 2 m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hm0
    have h2 : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log m := by
      have := Real.log_le_log (by positivity) h1
      rwa [Nat.cast_pow, Real.log_pow] at this
    have h3 : Real.log m = Real.log ((n : ℝ) + 1) + Real.log H := by
      simp only [m]; push_cast; rw [Real.log_mul (by positivity) (by positivity)]
    have h4 : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) / Real.log 2 * Real.log H := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hlH (Real.log_nonneg (by linarith))
    have hk' : (k : ℝ) + 1 = Nat.log 2 m + 2 := by simp only [k]; push_cast; ring
    rw [hk']
    have h5 : ((Nat.log 2 m : ℝ) + 2) * Real.log 2 ≤ (Real.log ((n : ℝ) + 1) / Real.log 2 + 3) *
        Real.log H := by nlinarith
    simp only [c]
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    linarith
  have hpack := fromField_card_pack hn hd hprim hH1 hk
  set D : ℝ := (|NumberField.discr E.val| : ℝ)
  have hD1 : 1 ≤ D := one_le_abs_discr E
  set u : ℝ := (1 : ℝ) / (n * (n - 1))
  have hDu : 0 < D ^ u := by positivity
  have hmax : 1 / max 1 (D ^ u / 2) ≤ 2 / D ^ u := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le one_pos (le_max_left _ _)) hDu]
    have := le_max_right 1 (D ^ u / 2)
    linarith
  have hk0 : 0 ≤ (k : ℝ) + 1 := by positivity
  have hpow : ((k : ℝ) + 1) ^ n ≤ (c * Real.log H) ^ n := pow_le_pow_left₀ hk0 hkl n
  have hA : 0 ≤ 100 ^ n * ((n + 1 : ℝ) * H) := by positivity
  calc ((fromField E.val n H).ncard : ℝ) ≤ ((k : ℝ) + 1) ^ n * (100 ^ n * ((n + 1 : ℝ) * H)) /
        max 1 (D ^ u / 2) := hpack
    _ = ((k : ℝ) + 1) ^ n * (100 ^ n * ((n + 1 : ℝ) * H)) * (1 / max 1 (D ^ u / 2)) := by ring
    _ ≤ (c * Real.log H) ^ n * (100 ^ n * ((n + 1 : ℝ) * H)) * (2 / D ^ u) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hpow hA) hmax (by positivity)
        exact mul_nonneg ((pow_nonneg (le_trans hk0 hkl)) n) hA
    _ = c ^ n * 100 ^ n * ((n : ℝ) + 1) * 2 * Real.log H ^ n * H / D ^ u := by
        rw [mul_pow]; ring

end FourFive

end

end MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal
