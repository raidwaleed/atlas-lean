/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Probability.AbsoluteSpectralGapComplete

/-!
# Tests for `MathlibExt.Probability.AbsoluteSpectralGapComplete`

Nonzero positive tests for both `meanZero_eigenvalues_iff_of_irreducible` and
`spectralGap_eq_and_lazy` on a 2-state reversible chain with negative eigenvalue `-1/2`,
plus a genuinely checked negative boundary test on the reducible identity chain where
all other hypotheses hold and `meanZero_eigenvalues_iff_of_irreducible` fails.
-/

namespace MathlibExtTest.Probability.AbsoluteSpectralGapComplete

open Matrix ProbabilityTheory MathlibExt.Probability MathlibExt.Probability.AbsoluteSpectralGap

private noncomputable def unif : Bool → ℝ := fun _ => 1 / 2

private lemma unif_pos : ∀ x : Bool, 0 < unif x := by
  intro x; simp [unif]

private lemma unif_sum : ∑ x : Bool, unif x = 1 := by
  simp [unif]

/-- A 2-state irreducible reversible Markov kernel with eigenvalues `1` and `-1/2`. -/
private noncomputable def negEigKernel : Matrix Bool Bool ℝ :=
  Matrix.of fun a b => if a = b then (1 / 4 : ℝ) else (3 / 4 : ℝ)

private lemma negEigKernel_rowStochastic : negEigKernel ∈ rowStochastic ℝ Bool := by
  refine ⟨fun a b => ?_, ?_⟩
  · by_cases h : a = b
    · simp [negEigKernel, h]
    · simp [negEigKernel, h]; norm_num
  · ext a
    cases a <;> simp [negEigKernel, Matrix.mulVec, dotProduct] <;> norm_num

private lemma negEigKernel_detailedBalance : IsDetailedBalance unif negEigKernel := by
  intro a b
  cases a <;> cases b <;> simp [unif, negEigKernel]

private lemma negEigKernel_irreducible :
    ∀ x y : Bool, ∃ n : ℕ, 0 < (negEigKernel ^ n) x y := by
  intro x y
  refine ⟨1, ?_⟩
  rw [pow_one]
  cases x <;> cases y <;> simp [negEigKernel]

/-- Nonzero positive test for `meanZero_eigenvalues_iff_of_irreducible`:
`negEigKernel` has `rootMultiplicity 1 charpoly = 1`, and `-1/2` is a nonzero mean-zero
eigenvalue while `1` is not. -/
example :
    Polynomial.rootMultiplicity 1 negEigKernel.charpoly = 1 ∧
      (∃ f : MeanZeroVector unif, negEigKernel *ᵥ f.val = (-(1 / 2 : ℝ)) • f.val) ∧
      ¬ ∃ f : MeanZeroVector unif, negEigKernel *ᵥ f.val = (1 : ℝ) • f.val := by
  have h := meanZero_eigenvalues_iff_of_irreducible unif negEigKernel
    unif_pos unif_sum negEigKernel_rowStochastic negEigKernel_detailedBalance
    negEigKernel_irreducible
  refine ⟨h.1, ?_, ?_⟩
  · rw [h.2]
    refine ⟨by norm_num, fun b => if b then (1 : ℝ) else -1, ?_, ?_⟩
    · intro h0
      have := congrFun h0 true
      norm_num at this
    · ext b
      cases b <;> simp [negEigKernel, Matrix.mulVec, dotProduct] <;> norm_num
  · rw [h.2]
    rintro ⟨hne, _⟩
    exact hne rfl

/-- Nonzero positive test for `spectralGap_eq_and_lazy`:
on `negEigKernel`, the Dirichlet gap is `γ = 3/2 ≠ 0` and the lazy chain has
`absoluteGap = DirichletForm.spectralGap = 3/4 ≠ 0`. -/
example :
    let γ := DirichletForm.spectralGap unif (fun x => (unif_pos x).le) unif_sum negEigKernel
    let lazyP : Matrix Bool Bool ℝ := (1 / 2 : ℝ) • (1 + negEigKernel)
    γ = (3 / 2 : ℝ) ∧
      absoluteGap unif lazyP = DirichletForm.spectralGap unif
        (fun x => (unif_pos x).le) unif_sum lazyP ∧
      absoluteGap unif lazyP = (3 / 4 : ℝ) ∧
      absoluteGap unif lazyP ≠ 0 := by
  intro γ lazyP
  have h := spectralGap_eq_and_lazy unif negEigKernel
    unif_pos unif_sum negEigKernel_rowStochastic negEigKernel_detailedBalance
  have hray_const : ∀ f : MeanZeroVector unif,
      weightedPairing unif f.val (negEigKernel *ᵥ f.val) / weightedPairing unif f.val f.val =
        -(1 / 2 : ℝ) := by
    intro f
    have hmean : f.val true + f.val false = 0 := by
      have hm := f.2.2
      simp only [Fintype.sum_bool, unif] at hm
      linarith
    have hf_true_ne : f.val true ≠ 0 := by
      intro h0
      apply f.2.1
      ext b
      cases b
      · simp; linarith
      · exact h0
    have hff : weightedPairing unif f.val f.val = (f.val true) ^ 2 := by
      rw [weightedPairing_eq_sum]
      simp only [Fintype.sum_bool, unif]
      have : f.val false = -f.val true := by linarith
      rw [this]; ring
    have hfPf : weightedPairing unif f.val (negEigKernel *ᵥ f.val) =
        -(1 / 2 : ℝ) * (f.val true) ^ 2 := by
      rw [weightedPairing_eq_sum]
      simp only [Fintype.sum_bool, unif, Matrix.mulVec, dotProduct, negEigKernel, Matrix.of_apply,
        ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
      have : f.val false = -f.val true := by linarith
      rw [this]; ring
    rw [hfPf, hff]
    have hsq_ne : (f.val true) ^ 2 ≠ 0 := pow_ne_zero 2 hf_true_ne
    field_simp [hsq_ne]
  have hf₀ : MeanZeroVector unif :=
    ⟨fun b => if b then (1 : ℝ) else -1,
      fun h0 => by have := congrFun h0 true; norm_num at this,
      by simp [unif]⟩
  have hsup : signedRayleighSup unif negEigKernel = -(1 / 2 : ℝ) := by
    rw [signedRayleighSup_eq_sSup]
    have hrange : (Set.range fun f : MeanZeroVector unif =>
        weightedPairing unif f.val (negEigKernel *ᵥ f.val) / weightedPairing unif f.val f.val) =
        {-(1 / 2 : ℝ)} := by
      ext y
      constructor
      · rintro ⟨f, rfl⟩
        exact Set.mem_singleton_iff.mpr (hray_const f)
      · intro hy
        rw [Set.mem_singleton_iff.mp hy]
        exact ⟨hf₀, hray_const hf₀⟩
    rw [hrange, csSup_singleton]
  have hγ_val : γ = (3 / 2 : ℝ) := by
    have h1 := h.1
    change γ = 1 - signedRayleighSup unif negEigKernel at h1
    rw [h1, hsup]
    norm_num
  have hlazy_val : absoluteGap unif lazyP = (3 / 4 : ℝ) := by
    have h3 := h.2.2
    change absoluteGap unif lazyP = γ / 2 at h3
    rw [h3, hγ_val]
    norm_num
  exact ⟨hγ_val, h.2.1, hlazy_val, by rw [hlazy_val]; norm_num⟩

/-- Negative boundary test for `meanZero_eigenvalues_iff_of_irreducible`:
on the reducible identity chain `1 : Matrix Bool Bool ℝ`, all other hypotheses hold
(`unif_pos`, `unif_sum`, `1 ∈ rowStochastic ℝ Bool`, `IsDetailedBalance unif 1`), yet
`rootMultiplicity 1 charpoly = 2 ≠ 1` and `1` is a mean-zero eigenvalue. -/
example :
    (1 : Matrix Bool Bool ℝ) ∈ rowStochastic ℝ Bool ∧
      IsDetailedBalance unif (1 : Matrix Bool Bool ℝ) ∧
      Polynomial.rootMultiplicity 1 (1 : Matrix Bool Bool ℝ).charpoly ≠ 1 ∧
      (∃ f : MeanZeroVector unif, (1 : Matrix Bool Bool ℝ) *ᵥ f.val = (1 : ℝ) • f.val) := by
  refine ⟨one_mem _, fun a b => ?_, ?_, ?_⟩
  · by_cases h : a = b
    · subst h; rfl
    · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
  · have hcp : (1 : Matrix Bool Bool ℝ).charpoly =
        (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (1 : ℝ)) := by
      rw [show (1 : Matrix Bool Bool ℝ) = Matrix.diagonal (fun _ : Bool => (1 : ℝ)) from
        Matrix.diagonal_one.symm, Matrix.charpoly_diagonal]
      simp [sq]
    rw [hcp, Polynomial.rootMultiplicity_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) (Polynomial.X_sub_C_ne_zero 1)),
      Polynomial.rootMultiplicity_X_sub_C]
    norm_num
  · refine ⟨⟨fun b => if b then (1 : ℝ) else -1,
      fun h0 => by have := congrFun h0 true; norm_num at this,
      by simp [unif]⟩, ?_⟩
    simp

end MathlibExtTest.Probability.AbsoluteSpectralGapComplete
