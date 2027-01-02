/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Module.Constructions

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.ToeplitzHausdorffWanted

open scoped _root_.InnerProductSpace

/-- **Numerical range.** For a bounded linear operator $A$ on a complex inner product space $E$,
the numerical range of $A$ is the set
$W(A) = \{\langle A x, x \rangle : x \in E,\ \|x\| = 1\} \subseteq \mathbb{C}$, where the inner
product $\langle \cdot, \cdot \rangle$ of $E$ is conjugate-linear in its first argument and linear
in its second. -/
noncomputable def numericalRange
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) : Set ℂ :=
  { c : ℂ | ∃ x : E, ‖x‖ = 1 ∧ inner (𝕜 := ℂ) (A x) x = c }

/-- **Membership in the numerical range.** Let $A$ be a bounded linear operator on a complex inner
product space $E$. A complex number $c$ lies in the numerical range $W(A)$ if and only if there is
a vector $x \in E$ with $\|x\| = 1$ and $\langle A x, x \rangle = c$. -/
theorem mem_numericalRange_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) (c : ℂ) :
    c ∈ numericalRange A ↔ ∃ x : E, ‖x‖ = 1 ∧ inner (𝕜 := ℂ) (A x) x = c :=
  Iff.rfl

/-- **Unit vectors give points of the numerical range.** Let $A$ be a bounded linear operator on a
complex inner product space $E$. For every $x \in E$ with $\|x\| = 1$, the number
$\langle A x, x \rangle$ lies in the numerical range $W(A)$. -/
theorem inner_mem_numericalRange
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) {x : E} (hx : ‖x‖ = 1) :
    inner (𝕜 := ℂ) (A x) x ∈ numericalRange A :=
  ⟨x, hx, rfl⟩

/-- **Toeplitz–Hausdorff theorem without completeness.** The numerical range of a bounded linear
operator on a complex inner product space is convex. Completeness of the space is not needed. -/
theorem toeplitz_hausdorff_general
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) :
    Convex ℝ (numericalRange A) := by
  rintro p ⟨x, hx, hp⟩ q ⟨y, hy, hq⟩ a b ha hb hab
  by_cases hpq : p = q
  · exact ⟨x, hx, by rw [hp, ← hpq, ← add_smul, hab, one_smul]⟩
  have hd : p - q ≠ 0 := sub_ne_zero.mpr hpq
  -- The sesquilinear form normalized so that its values at `x` and `y` are `1` and `0`.
  set B : E → E → ℂ := fun u v => (inner ℂ (A u) v - q * inner ℂ u v) / (p - q) with hB
  -- A phase `α` for which the two cross terms have a real sum `K`.
  obtain ⟨α, hα, hα'⟩ := RCLike.exists_norm_eq_mul_self (B x y - (starRingEnd ℂ) (B y x))
  set K : ℂ := (starRingEnd ℂ) α * B y x + α * B x y with hK
  have hKre : ((K.re : ℝ) : ℂ) = K := by
    refine Complex.ext rfl ?_
    have h := congrArg Complex.im hα'
    simp only [hK, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.coe_algebraMap, Complex.ofReal_im] at h ⊢
    linarith
  set z : ℝ → E := fun t => (t : ℂ) • x + ((1 - t : ℝ) : ℂ) • α • y with hz
  have hαα : (starRingEnd ℂ) α * α = 1 := by rw [RCLike.conj_mul, hα]; simp
  have hBz (t : ℝ) : B (z t) (z t) = ((t ^ 2 + t * (1 - t) * K.re : ℝ) : ℂ) := by
    have hxx : inner ℂ x x = (1 : ℂ) := by simp [inner_self_eq_norm_sq_to_K, hx]
    have hyy : inner ℂ y y = (1 : ℂ) := by simp [inner_self_eq_norm_sq_to_K, hy]
    push_cast [hKre]
    simp only [hK, hB, hz, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, hp, hq, hxx, hyy, Complex.conj_ofReal]
    field_simp
    push_cast
    ring
  -- By the intermediate value theorem the form takes the value `a * ‖z t‖ ^ 2` somewhere.
  obtain ⟨t, -, ht⟩ : (0 : ℝ) ∈ (fun t => t ^ 2 + t * (1 - t) * K.re - a * ‖z t‖ ^ 2) ''
      Set.Icc 0 1 := by
    refine intermediate_value_Icc zero_le_one (by fun_prop) ⟨?_, ?_⟩
    · simp [hz, norm_smul, hα, hy, ha]
    · simp [hz, hx]; linarith
  -- If `z t = 0`, then `x` is a unit multiple of `y`, which forces `p = q`.
  have hzt : z t ≠ 0 := by
    intro h0
    have h1 : (t : ℂ) • x = (((t - 1 : ℝ) : ℂ) * α) • y := by
      rw [← sub_eq_zero, ← h0, hz]; push_cast; module
    have h2 := congrArg norm h1
    simp only [norm_smul, hx, hy, norm_mul, hα, Complex.norm_real, Real.norm_eq_abs,
      mul_one] at h2
    obtain rfl : t = 1 / 2 := by rcases abs_eq_abs.mp h2 with h | h <;> linarith
    have h3 : x = (-α) • y := by
      calc x = (2 : ℂ) • ((1 / 2 : ℝ) : ℂ) • x := by rw [smul_smul]; norm_num
        _ = (-α) • y := by rw [h1, smul_smul]; congr 1; push_cast; ring
    rw [h3, map_smul, inner_smul_left, inner_smul_right, hq, map_neg] at hp
    exact hpq (by linear_combination -hp + q * hαα)
  refine ⟨((‖z t‖ : ℂ)⁻¹) • z t, by simp [norm_smul, hzt], ?_⟩
  have h1 : inner ℂ (A (z t)) (z t) - q * (‖z t‖ : ℂ) ^ 2 = a * (‖z t‖ : ℂ) ^ 2 * (p - q) := by
    have h2 := hBz t
    rw [sub_eq_zero.mp ht, hB, div_eq_iff hd, inner_self_eq_norm_sq_to_K] at h2
    push_cast at h2; exact h2
  have hn : (‖z t‖ : ℂ) ≠ 0 := by simpa using hzt
  obtain rfl : b = 1 - a := by linarith
  rw [map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
    eq_add_of_sub_eq h1]
  simp only [Complex.real_smul]
  push_cast
  field_simp
  ring

/--
**Toeplitz–Hausdorff theorem.** The numerical range of a bounded linear operator on a complex
Hilbert space is convex.

Proves `Wanted` entry `toeplitz_hausdorff`.

Source: O. Toeplitz, Das algebraische Analogon zu einem Satze von Fejer, Math. Z. 2 (1918), 187-197,
DOI 10.1007/BF01212904; F. Hausdorff, Der Wertvorrat einer Bilinearform, Math. Z. 3 (1919), 314-316,
DOI 10.1007/BF01292610.
It follows from `toeplitz_hausdorff_general`; the hypothesis `CompleteSpace E` is unused and keeps
the source's shape.
-/
@[nolint unusedArguments]
theorem toeplitz_hausdorff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) :
    Convex ℝ (numericalRange A) :=
  toeplitz_hausdorff_general A

end MathlibExt.Analysis.InnerProductSpace.ToeplitzHausdorffWanted
