/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.Normed.Ring.Units
public import MathlibExt.Analysis.InnerProductSpace.CompactFiniteRankApprox
public import MathlibExt.Analysis.Normed.Operator.Compact.Calkin
public import MathlibExt.Analysis.Normed.Operator.Compact.FiniteRange

@[expose] public section

/-!
# Atkinson's compact-parametrix characterization

Let `H₀`, `H₁` be complete complex inner product spaces (Hilbert spaces) and
`T : H₀ →L[ℂ] H₁` a bounded operator. Then `T` has closed range,
finite-dimensional kernel and finite-dimensional cokernel `H₁ ⧸ range T` if and
only if some bounded `S : H₁ →L[ℂ] H₀` makes both `S ∘ T - 1` and `T ∘ S - 1`
compact. For endomorphisms of one Hilbert space, the two compactness conditions
say exactly that the classes of `S` and `T` in the Calkin algebra are inverse
to each other.

## Proof

The forward direction takes Mathlib's continuous quasi-inverse of a Fredholm
operator (`ContinuousLinearMap.IsFredholm.exists_isQuasiInverse`): its two
errors have finite rank, hence are compact
(`LinearMap.HasFiniteRange.isCompactOperator`).

For the converse, write `S ∘ T = 1 + K` with `K` compact and choose a
finite-rank `G` with `‖K - G‖ ≤ 1 / 2`
(`IsCompactOperator.exists_finiteRank_approx`). Then `1 + (K - G)` is
invertible by the Neumann series (`Units.oneSub`), and following `S` by that
inverse gives a left inverse of `T` modulo finite rank. The same
argument on `T ∘ S` gives a right inverse modulo finite rank; a left and a right
inverse modulo finite rank agree modulo finite rank, so either is a two-sided
quasi-inverse and `T` is Fredholm in Mathlib's sense
(`ContinuousLinearMap.IsFredholm.of_isQuasiInverse`).

Mathlib's `ContinuousLinearMap.IsFredholm` also asks that `T` be a strict map
and that its kernel be topologically complemented. Here both follow from the
other three conditions: the closed range of `T` is complete, so the open mapping
theorem makes `T` an open map onto its range, and the finite-dimensional kernel
is complemented (Hahn–Banach, `Submodule.ClosedComplemented.of_finiteDimensional`).
So the theorem is stated with the three conditions closed range,
finite-dimensional kernel and finite-dimensional cokernel.

## Main declarations

* `atkinson_compact_parametrix`: the characterization, together with its
  Calkin-algebra form for endomorphisms.

## References

* John B. Conway, *A Course in Functional Analysis* (not read; unverified).
-/

namespace MathlibExt.Analysis.InnerProductSpace.AtkinsonCompactParametrix

open ContinuousLinearMap LinearMap.FiniteRangeSetoid

variable {H₀ H₁ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]

/-- Between Hilbert spaces, Mathlib's Fredholm predicate is equivalent to closed range,
finite-dimensional kernel and finite-dimensional cokernel. -/
private theorem isFredholm_iff (T : H₀ →L[ℂ] H₁) :
    T.IsFredholm ↔ IsClosed (T.range : Set H₁) ∧
      FiniteDimensional ℂ T.ker ∧
      FiniteDimensional ℂ (H₁ ⧸ T.range) := by
  constructor
  · intro h
    exact ⟨h.isClosed_range, h.finite_ker, h.finite_coker⟩
  · rintro ⟨hcl, hker, hcoker⟩
    have : CompleteSpace T.range := hcl.completeSpace_coe
    refine ⟨?_, hcl, hker, hcoker, Submodule.ClosedComplemented.of_finiteDimensional _⟩
    have hsurj : Function.Surjective T.rangeRestrict := T.toLinearMap.surjective_rangeRestrict
    have hopen : IsOpenMap T.rangeRestrict := T.rangeRestrict.isOpenMap hsurj
    change Topology.IsStrictMap (T : H₀ →ₗ[ℂ] H₁)
    rw [LinearMap.isStrictMap_iff_isOpenQuotientMap_rangeRestrict]
    exact ⟨hsurj, T.rangeRestrict.continuous, hopen⟩

/-- A compact perturbation of the identity on a Hilbert space is invertible modulo finite rank,
on both sides. -/
private theorem exists_inv_modFinite {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsCompactOperator ⇑(A - 1)) :
    ∃ U V : H →L[ℂ] H, ((U * A - 1 : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange ∧
      ((A * V - 1 : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  obtain ⟨G, hGfin, hG⟩ := hA.exists_finiteRank_approx (by norm_num : (0 : ℝ) < 1 / 2)
  have ht : ‖G - (A - 1)‖ < 1 := by rw [norm_sub_rev]; linarith
  set u := Units.oneSub (G - (A - 1)) ht with hu
  have hval : (u : H →L[ℂ] H) = A - G := by simp [hu, Units.val_oneSub]; abel
  have hGr : (G : H →ₗ[ℂ] H).HasFiniteRange :=
    (Submodule.fg_iff_finiteDimensional _).mpr hGfin
  refine ⟨(u⁻¹ : (H →L[ℂ] H)ˣ), (u⁻¹ : (H →L[ℂ] H)ˣ), ?_, ?_⟩
  · have h : (u⁻¹ : (H →L[ℂ] H)ˣ) * A - 1 = (u⁻¹ : (H →L[ℂ] H)ˣ) * G := by
      have h1 : ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * (A - G) = 1 := by
        rw [← hval]; exact u.inv_mul
      rw [mul_sub] at h1
      rw [← h1]; abel
    rw [h]
    exact hGr.comp_left _
  · have h : A * (u⁻¹ : (H →L[ℂ] H)ˣ) - 1 = G * (u⁻¹ : (H →L[ℂ] H)ˣ) := by
      have h1 : (A - G) * ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) = 1 := by
        rw [← hval]; exact u.mul_inv
      rw [sub_mul] at h1
      rw [← h1]; abel
    rw [h]
    exact hGr.comp_right _

/-- If `S ∘ T - 1` and `T ∘ S - 1` are compact, then `T` is Fredholm in Mathlib's sense. -/
private theorem isFredholm_of_parametrix (T : H₀ →L[ℂ] H₁) (S : H₁ →L[ℂ] H₀)
    (h₀ : IsCompactOperator ⇑(S ∘L T - ContinuousLinearMap.id ℂ H₀))
    (h₁ : IsCompactOperator ⇑(T ∘L S - ContinuousLinearMap.id ℂ H₁)) : T.IsFredholm := by
  obtain ⟨U, -, hU, -⟩ := exists_inv_modFinite (S ∘L T) h₀
  obtain ⟨-, V, -, hV⟩ := exists_inv_modFinite (T ∘L S) h₁
  -- `L` is a left and `R` a right inverse of `T` modulo finite rank.
  set L : H₁ →L[ℂ] H₀ := U ∘L S
  set R : H₁ →L[ℂ] H₀ := S ∘L V
  have hL : (L : H₁ →ₗ[ℂ] H₀) ∘ₗ (T : H₀ →ₗ[ℂ] H₁) ≈ LinearMap.id := by
    rw [equiv_iff_hasFiniteRange]; exact hU
  have hR : (T : H₀ →ₗ[ℂ] H₁) ∘ₗ (R : H₁ →ₗ[ℂ] H₀) ≈ LinearMap.id := by
    rw [equiv_iff_hasFiniteRange]; exact hV
  have hRT : (R : H₁ →ₗ[ℂ] H₀) ∘ₗ (T : H₀ →ₗ[ℂ] H₁) ≈ LinearMap.id := by
    calc (R : H₁ →ₗ[ℂ] H₀) ∘ₗ (T : H₀ →ₗ[ℂ] H₁)
        = LinearMap.id ∘ₗ (R : H₁ →ₗ[ℂ] H₀) ∘ₗ (T : H₀ →ₗ[ℂ] H₁) := rfl
      _ ≈ ((L : H₁ →ₗ[ℂ] H₀) ∘ₗ (T : H₀ →ₗ[ℂ] H₁)) ∘ₗ (R : H₁ →ₗ[ℂ] H₀) ∘ₗ
          (T : H₀ →ₗ[ℂ] H₁) := by grw [hL]
      _ = (L : H₁ →ₗ[ℂ] H₀) ∘ₗ ((T : H₀ →ₗ[ℂ] H₁) ∘ₗ (R : H₁ →ₗ[ℂ] H₀)) ∘ₗ
          (T : H₀ →ₗ[ℂ] H₁) := rfl
      _ ≈ (L : H₁ →ₗ[ℂ] H₀) ∘ₗ LinearMap.id ∘ₗ (T : H₀ →ₗ[ℂ] H₁) := by grw [hR]
      _ = (L : H₁ →ₗ[ℂ] H₀) ∘ₗ (T : H₀ →ₗ[ℂ] H₁) := rfl
      _ ≈ LinearMap.id := hL
  exact IsFredholm.of_isQuasiInverse (v := R) ⟨hRT, hR⟩

/-- **Atkinson's compact-parametrix characterization.** Let `H₀`, `H₁` be complete complex
inner product spaces (complex Hilbert spaces; either may be zero, finite-dimensional or
nonseparable).

1. A bounded operator `T : H₀ →L[ℂ] H₁` is Fredholm, meaning that its range is closed, its
   kernel is finite-dimensional and its cokernel `H₁ ⧸ range T` is finite-dimensional, if and
   only if there is a bounded `S : H₁ →L[ℂ] H₀` with both `S ∘ T - 1` and `T ∘ S - 1` compact.
2. For bounded endomorphisms `T`, `S` of `H₀`, the two conditions `S ∘ T - 1` compact and
   `T ∘ S - 1` compact hold if and only if the class of `S` in the Calkin algebra `B(H₀)/K(H₀)`
   is a two-sided inverse of the class of `T`, the unit being the class of the identity. No
   nontriviality of the Calkin algebra is assumed, so this includes the case where it is the
   zero algebra (which happens exactly when `H₀` is finite-dimensional,
   `CalkinAlgebra.subsingleton_iff_finiteDimensional`). -/
theorem atkinson_compact_parametrix :
    (∀ T : H₀ →L[ℂ] H₁,
      (IsClosed (T.range : Set H₁) ∧ FiniteDimensional ℂ T.ker ∧
          FiniteDimensional ℂ (H₁ ⧸ T.range)) ↔
        ∃ S : H₁ →L[ℂ] H₀,
          IsCompactOperator ⇑(S ∘L T - ContinuousLinearMap.id ℂ H₀) ∧
            IsCompactOperator ⇑(T ∘L S - ContinuousLinearMap.id ℂ H₁)) ∧
    (∀ T S : H₀ →L[ℂ] H₀,
      (IsCompactOperator ⇑(S ∘L T - ContinuousLinearMap.id ℂ H₀) ∧
          IsCompactOperator ⇑(T ∘L S - ContinuousLinearMap.id ℂ H₀)) ↔
        (CalkinAlgebra.classMap (𝕜 := ℂ) (E := H₀) S *
              CalkinAlgebra.classMap (𝕜 := ℂ) (E := H₀) T = 1 ∧
          CalkinAlgebra.classMap (𝕜 := ℂ) (E := H₀) T *
              CalkinAlgebra.classMap (𝕜 := ℂ) (E := H₀) S = 1)) := by
  refine ⟨fun T => ?_, fun T S => ?_⟩
  · rw [← isFredholm_iff]
    constructor
    · intro hT
      obtain ⟨v, hvl, hvr⟩ := hT.exists_isQuasiInverse
      refine ⟨v, ?_, ?_⟩
      · exact LinearMap.HasFiniteRange.isCompactOperator
          (equiv_iff_hasFiniteRange.mp hvl.equiv)
      · exact LinearMap.HasFiniteRange.isCompactOperator
          (equiv_iff_hasFiniteRange.mp hvr.equiv)
    · rintro ⟨S, h₀, h₁⟩
      exact isFredholm_of_parametrix T S h₀ h₁
  · have key : ∀ A B : H₀ →L[ℂ] H₀,
        CalkinAlgebra.classMap (𝕜 := ℂ) (E := H₀) A *
            CalkinAlgebra.classMap (𝕜 := ℂ) (E := H₀) B = 1 ↔
          IsCompactOperator ⇑(A ∘L B - ContinuousLinearMap.id ℂ H₀) := by
      intro A B
      rw [← CalkinAlgebra.classMap_mul, ← CalkinAlgebra.classMap_one, ← sub_eq_zero, ← map_sub,
        CalkinAlgebra.classMap_eq_zero_iff]
      rfl
    rw [key, key]

end MathlibExt.Analysis.InnerProductSpace.AtkinsonCompactParametrix
