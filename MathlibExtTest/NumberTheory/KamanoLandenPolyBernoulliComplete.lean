/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.NumberTheory.KamanoLandenPolyBernoulliComplete

/-!
# Tests for `MathlibExt.NumberTheory.KamanoLandenPolyBernoulliComplete`

Nonzero positive tests for both `multiplePolylog_landen_connection` and
`multiPolyBernoulliStar_duality`, plus genuinely checked negative boundary tests showing that
dropping the sign factors makes both identities false.
-/

namespace MetaMathlibExtTest

open MetaMathlibExt PowerSeries

/-- Composition `[2]` of `2`. -/
private def comp2 : Composition 2 where
  blocks := [2]
  blocks_pos := by simp
  blocks_sum := by simp

/-- Composition `[1, 1]` of `2`. -/
private def comp11 : Composition 2 where
  blocks := [1, 1]
  blocks_pos := by simp
  blocks_sum := by simp

/-- Composition `[1]` of `1`. -/
private def comp1 : Composition 1 where
  blocks := [1]
  blocks_pos := by simp
  blocks_sum := by simp

private lemma coeff_two_multiplePolylog_comp2 :
    coeff 2 (multiplePolylog comp2.blocks) = (1 / 4 : ℝ) := by
  simp [comp2, multiplePolylog, multiplePolylogCoeffRev]
  norm_num

private lemma coeff_two_multiplePolylog_comp11 :
    coeff 2 (multiplePolylog comp11.blocks) = (1 / 2 : ℝ) := by
  simp only [comp11, multiplePolylog, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, coeff_mk, multiplePolylogCoeffRev, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty]
  norm_num

private lemma filter_boundaries_comp2 :
    Finset.univ.filter (fun k' : Composition 2 => comp2.boundaries ⊆ k'.boundaries) =
      {comp2, comp11} := by
  ext k'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro _
    have hsum := k'.blocks_sum
    cases hb : k'.blocks with
    | nil => simp [hb] at hsum
    | cons a t =>
      have ha : 0 < a := k'.blocks_pos (hb ▸ List.mem_cons_self)
      cases t with
      | nil =>
        have ha2 : a = 2 := by simp [hb] at hsum; omega
        left
        apply Composition.ext
        simp [comp2, hb, ha2]
      | cons b t' =>
        have hb' : 0 < b := k'.blocks_pos (hb ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        cases t' with
        | nil =>
          have hab : a = 1 ∧ b = 1 := by simp [hb] at hsum; omega
          right
          apply Composition.ext
          simp [comp11, hb, hab.1, hab.2]
        | cons c t'' =>
          have hc : 0 < c := k'.blocks_pos
            (hb ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          simp [hb] at hsum
          omega
  · rintro (rfl | rfl)
    · exact Finset.Subset.rfl
    · intro i hi
      simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding, Composition.boundary, OrderEmbedding.coe_ofStrictMono,
        Fin.ext_iff, Composition.sizeUpTo] at hi ⊢
      obtain ⟨j, hj⟩ := hi
      fin_cases j
      · exact ⟨⟨0, by simp [comp11, Composition.length]⟩, by simpa [comp2, comp11] using hj⟩
      · exact ⟨⟨2, by simp [comp11, Composition.length]⟩, by simpa [comp2, comp11] using hj⟩

/-- Nonzero positive test for `multiplePolylog_landen_connection` at `k = [2]`:
extracting the `t^2` coefficient gives `-(1/4 + 1/2) = -3/4 ≠ 0`. -/
example :
    coeff 2 (subst (-(X * mk fun _ => (1 : ℝ))) (multiplePolylog comp2.blocks)) =
        -(3 / 4 : ℝ) ∧
      coeff 2 (subst (-(X * mk fun _ => (1 : ℝ))) (multiplePolylog comp2.blocks)) ≠ 0 := by
  have h := congrArg (coeff 2) (multiplePolylog_landen_connection comp2)
  rw [filter_boundaries_comp2] at h
  have hne : comp2 ≠ comp11 := by
    intro heq
    have := congrArg Composition.blocks heq
    simp [comp2, comp11] at this
  rw [Finset.sum_pair hne] at h
  have hlen : comp2.length = 1 := by simp [comp2, Composition.length]
  rw [hlen, pow_one, neg_smul, one_smul, map_neg, map_add, coeff_two_multiplePolylog_comp2,
    coeff_two_multiplePolylog_comp11] at h
  have hval : coeff 2 (subst (-(X * mk fun _ => (1 : ℝ))) (multiplePolylog comp2.blocks)) =
      -(3 / 4 : ℝ) := by
    linarith
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Negative boundary test for `multiplePolylog_landen_connection` at `k = [1]`:
omitting the `(-1)^k.length` sign factor fails at the `t^1` coefficient (`-1 ≠ 1`). -/
example :
    coeff 1 (subst (-(X * mk fun _ => (1 : ℝ))) (multiplePolylog comp1.blocks)) ≠
      coeff 1 (∑ k' ∈ Finset.univ.filter
        (fun k' : Composition 1 => comp1.boundaries ⊆ k'.boundaries),
        multiplePolylog k'.blocks) := by
  have h := congrArg (coeff 1) (multiplePolylog_landen_connection comp1)
  have huniq : Finset.univ.filter (fun k' : Composition 1 => comp1.boundaries ⊆ k'.boundaries) =
      {comp1} := by
    ext k'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      apply Composition.ext
      have hsum := k'.blocks_sum
      cases hb : k'.blocks with
      | nil => simp [hb] at hsum
      | cons a t =>
        have ha : 0 < a := k'.blocks_pos (hb ▸ List.mem_cons_self)
        cases t with
        | nil =>
          have ha1 : a = 1 := by simp [hb] at hsum; omega
          simp [comp1, ha1]
        | cons b t' =>
          have hb' : 0 < b := k'.blocks_pos (hb ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          simp [hb] at hsum; omega
    · rintro rfl; exact Finset.Subset.rfl
  rw [huniq, Finset.sum_singleton] at h ⊢
  have hc1 : coeff 1 (multiplePolylog comp1.blocks) = (1 : ℝ) := by
    simp [comp1, multiplePolylog, multiplePolylogCoeffRev]
  have hlen : comp1.length = 1 := by simp [comp1, Composition.length]
  rw [hlen, pow_one, neg_smul, one_smul, map_neg, hc1] at h
  rw [hc1]
  linarith

/-- Helper: existence of `F, G` satisfying the hypotheses of `multiPolyBernoulliStar_duality`
for `k = [1]`, together with `coeff 1 F = -1/2` (nonzero). -/
private lemma exists_FG_comp1 :
    ∃ F G : ℝ⟦X⟧,
      (exp ℝ - 1) * F =
        subst (1 - rescale (-1 : ℝ) (exp ℝ)) (multiplePolylogStar comp1.blocks) ∧
      (1 - rescale (-1 : ℝ) (exp ℝ)) * G =
        subst (1 - rescale (-1 : ℝ) (exp ℝ))
          (multiplePolylogStar (hoffmanDual comp1.blocks)) ∧
      coeff 1 F = -(1 / 2 : ℝ) := by
  let u : ℝ⟦X⟧ := 1 - rescale (-1 : ℝ) (exp ℝ)
  let L : ℝ⟦X⟧ := subst u (multiplePolylogStar comp1.blocks)
  have hu0 : constantCoeff u = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, map_sub, coeff_zero_one, coeff_rescale]
    simp
  have hu_sub : HasSubst u := HasSubst.of_constantCoeff_zero hu0
  have hL0 : coeff 0 L = 0 := by
    have hconst : constantCoeff L = 0 := by
      dsimp only [L]
      change MvPowerSeries.constantCoeff _ = 0
      rw [PowerSeries.constantCoeff_subst hu_sub]
      apply finsum_eq_zero_of_forall_eq_zero
      intro d
      cases d with
      | zero => simp [comp1, multiplePolylogStar, multiplePolylogStarCoeffRev]
      | succ d =>
        have huc : MvPowerSeries.constantCoeff u = 0 := hu0
        simp [map_pow, huc]
    rwa [coeff_zero_eq_constantCoeff_apply]
  -- Factor `exp ℝ - 1 = X * E` and `u = X * E'` where `E, E'` are units in `ℝ⟦X⟧`:
  let E : ℝ⟦X⟧ := mk fun n => ((n + 1).factorial : ℝ)⁻¹
  let E' : ℝ⟦X⟧ := mk fun n => (-1 : ℝ) ^ n * ((n + 1).factorial : ℝ)⁻¹
  let L₁ : ℝ⟦X⟧ := mk fun n => coeff (n + 1) L
  have hE_eq : exp ℝ - 1 = X * E := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      simp only [map_sub, coeff_exp, coeff_one, Nat.succ_ne_zero, ↓reduceIte, sub_zero,
        coeff_succ_X_mul, E, coeff_mk, one_div, map_inv₀, map_natCast]
  have hE'_eq : u = X * E' := by
    ext n
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply, hu0]
      simp
    | succ n =>
      simp only [u, map_sub, coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_sub, coeff_rescale,
        coeff_exp, coeff_succ_X_mul, E', coeff_mk, one_div, map_inv₀, map_natCast]
      rw [pow_succ]
      ring
  have hL_eq : L = X * L₁ := by
    ext n
    cases n with
    | zero => simpa using hL0
    | succ n => simp [L₁, coeff_succ_X_mul]
  have hE_unit : IsUnit E := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [E]
  have hE'_unit : IsUnit E' := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [E']
  obtain ⟨uE, huE⟩ := hE_unit
  obtain ⟨uE', huE'⟩ := hE'_unit
  let F : ℝ⟦X⟧ := ((uE⁻¹ : ℝ⟦X⟧ˣ) : ℝ⟦X⟧) * L₁
  let G : ℝ⟦X⟧ := ((uE'⁻¹ : ℝ⟦X⟧ˣ) : ℝ⟦X⟧) * L₁
  have hF_eq : (exp ℝ - 1) * F = L := by
    rw [hE_eq, hL_eq, ← huE]
    calc X * (uE : ℝ⟦X⟧) * (((uE⁻¹ : ℝ⟦X⟧ˣ) : ℝ⟦X⟧) * L₁)
        = X * ((uE : ℝ⟦X⟧) * ((uE⁻¹ : ℝ⟦X⟧ˣ) : ℝ⟦X⟧)) * L₁ := by ring
      _ = X * 1 * L₁ := by rw [Units.mul_inv]
      _ = X * L₁ := by ring
  have hG_eq : u * G = L := by
    rw [hE'_eq, hL_eq, ← huE']
    calc X * (uE' : ℝ⟦X⟧) * (((uE'⁻¹ : ℝ⟦X⟧ˣ) : ℝ⟦X⟧) * L₁)
        = X * ((uE' : ℝ⟦X⟧) * ((uE'⁻¹ : ℝ⟦X⟧ˣ) : ℝ⟦X⟧)) * L₁ := by ring
      _ = X * 1 * L₁ := by rw [Units.mul_inv]
      _ = X * L₁ := by ring
  refine ⟨F, G, hF_eq, ?_, ?_⟩
  · have hhd : hoffmanDual comp1.blocks = comp1.blocks := by
      simp [comp1, hoffmanDual, hoffmanDualRev]
    rw [hhd]
    exact hG_eq
  · -- Decompose `multiplePolylogStar [1] = X + (1/2)•X^2 + X^3 * R` for `coeff 1, 2` of `L`:
    let R : ℝ⟦X⟧ := mk fun n => coeff (n + 3) (multiplePolylogStar comp1.blocks)
    have hX3 : (X : ℝ⟦X⟧) ^ 3 * R = X * (X * (X * R)) := by ring
    have hdecomp : multiplePolylogStar comp1.blocks =
        X + (1 / 2 : ℝ) • X ^ 2 + X ^ 3 * R := by
      ext n
      rcases n with _ | _ | _ | n
      · simp [comp1, multiplePolylogStar, multiplePolylogStarCoeffRev]
      · rw [hX3]
        simp [comp1, multiplePolylogStar, multiplePolylogStarCoeffRev, coeff_X_pow, coeff_X]
      · rw [hX3]
        simp [comp1, multiplePolylogStar, multiplePolylogStarCoeffRev, coeff_X_pow, coeff_X]
      · have hX2 : coeff (n + 3) ((X : ℝ⟦X⟧) ^ 2) = 0 := by
          simp [coeff_X_pow]
        have hX1 : coeff (n + 3) (X : ℝ⟦X⟧) = 0 := by
          simp [coeff_X]
        rw [map_add, map_add, map_smul, hX1, hX2, smul_zero, add_zero, zero_add, hX3,
          coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul]
        simp [R]
    have hL_decomp : L = u + (1 / 2 : ℝ) • u ^ 2 + u ^ 3 * subst u R := by
      have h := congrArg (substAlgHom hu_sub) hdecomp
      simpa only [L, map_add, map_smul, map_mul, map_pow, coe_substAlgHom, subst_X hu_sub] using h
    have hu1 : coeff 1 u = 1 := by
      simp [u, coeff_rescale, coeff_exp]
    have hu2 : coeff 2 u = -(1 / 2 : ℝ) := by
      simp [u, coeff_rescale, coeff_exp, Nat.factorial]
    have hu0' : coeff 0 u = 0 := by rwa [coeff_zero_eq_constantCoeff_apply]
    have hu2_1 : coeff 1 (u ^ 2) = 0 := by
      rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [Finset.sum_range_succ, hu0']
    have hu2_2 : coeff 2 (u ^ 2) = 1 := by
      rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [Finset.sum_range_succ, hu0', hu1]
    have hu3_1 : coeff 1 (u ^ 3 * subst u R) = 0 := by
      rw [show u ^ 3 * subst u R = X * (X * (X * (E' ^ 3 * subst u R))) by rw [hE'_eq]; ring]
      simp [coeff_succ_X_mul]
    have hu3_2 : coeff 2 (u ^ 3 * subst u R) = 0 := by
      rw [show u ^ 3 * subst u R = X * (X * (X * (E' ^ 3 * subst u R))) by rw [hE'_eq]; ring]
      simp [coeff_succ_X_mul]
    have hL1 : coeff 1 L = 1 := by
      rw [hL_decomp, map_add, map_add, map_smul, hu1, hu2_1, hu3_1]
      norm_num
    have hL2 : coeff 2 L = 0 := by
      rw [hL_decomp, map_add, map_add, map_smul, hu2, hu2_2, hu3_2]
      norm_num
    -- Now extract `coeff 0 F = 1` and `coeff 1 F = -1/2` from `(exp ℝ - 1) * F = L`:
    have hc1 := congrArg (coeff 1) hF_eq
    have hc2 := congrArg (coeff 2) hF_eq
    rw [hL1, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc1
    rw [hL2, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      map_sub, coeff_exp, coeff_one, Nat.one_ne_zero, ↓reduceIte, sub_self, zero_mul,
      sub_zero, Nat.factorial, Nat.cast_one, inv_one, one_mul,
      Nat.reduceEqDiff, Nat.cast_mul, mul_one, map_inv₀, map_natCast,
      one_div] at hc1 hc2
    linarith

/-- Nonzero positive test for `multiPolyBernoulliStar_duality` at `k = [1]` and `n = 1`:
`1! * coeff 1 F = -1/2 ≠ 0` and `multiPolyBernoulliStar_duality` yields `1! * coeff 1 G = 1/2`. -/
example :
    ∃ F G : ℝ⟦X⟧,
      (exp ℝ - 1) * F =
        subst (1 - rescale (-1 : ℝ) (exp ℝ)) (multiplePolylogStar comp1.blocks) ∧
      (1 - rescale (-1 : ℝ) (exp ℝ)) * G =
        subst (1 - rescale (-1 : ℝ) (exp ℝ))
          (multiplePolylogStar (hoffmanDual comp1.blocks)) ∧
      (Nat.factorial 1 : ℝ) * coeff 1 F = -(1 / 2 : ℝ) ∧
      (Nat.factorial 1 : ℝ) * coeff 1 G = (1 / 2 : ℝ) ∧
      (Nat.factorial 1 : ℝ) * coeff 1 F ≠ 0 := by
  obtain ⟨F, G, hF, hG, hF1⟩ := exists_FG_comp1
  have hdual := multiPolyBernoulliStar_duality comp1 F G hF hG 1
  refine ⟨F, G, hF, hG, ?_, ?_, ?_⟩
  · simp [hF1]
  · simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, hF1] at hdual ⊢
    linarith
  · simp [hF1]

/-- Negative boundary test for `multiPolyBernoulliStar_duality` at `k = [1]` and `n = 1`:
with all hypotheses satisfied, dropping the `(-1)^n` sign factor gives a false statement
(`-1/2 ≠ 1/2`). -/
example :
    ∃ F G : ℝ⟦X⟧,
      (exp ℝ - 1) * F =
        subst (1 - rescale (-1 : ℝ) (exp ℝ)) (multiplePolylogStar comp1.blocks) ∧
      (1 - rescale (-1 : ℝ) (exp ℝ)) * G =
        subst (1 - rescale (-1 : ℝ) (exp ℝ))
          (multiplePolylogStar (hoffmanDual comp1.blocks)) ∧
      (Nat.factorial 1 : ℝ) * coeff 1 F ≠ (Nat.factorial 1 : ℝ) * coeff 1 G := by
  obtain ⟨F, G, hF, hG, hF1⟩ := exists_FG_comp1
  have hdual := multiPolyBernoulliStar_duality comp1 F G hF hG 1
  refine ⟨F, G, hF, hG, ?_⟩
  simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, hF1] at hdual ⊢
  linarith

end MetaMathlibExtTest
