/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CKMRVInterpolation.Internal.Growth
import MathlibExt.Analysis.CKMRVInterpolation.Internal.System

/-!
# Singular parts at the cusp

The singular part of a function on the half-strip `|Re z| ≤ 1 / 2`, `Im z ≥ 1` is a combination of
the exponentials `exp(-π i j z)`, `1 ≤ j ≤ M`, from which the function differs by a function of
moderate growth. If there is one, it is unique. It depends linearly on the function, and it involves
only the `j` with `(-1)^j = ε` if the difference `U(z + 1) - ε U(z)` is moderate.
-/

open UpperHalfPlane ModularGroup Filter Topology
open scoped Real

namespace MathlibExt.Analysis.CKMRVInterpolation.Internal

@[expose] public section

-- The combination of the exponentials `exp(-π i j z)`, `1 ≤ j ≤ M`, with the coefficients `c j`.
noncomputable def expSum (M : ℕ) (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 M, c j * Complex.exp (-(π * Complex.I * j * z))

-- The function `U` has the singular part with coefficients `c`: for `|Re z| ≤ 1 / 2` and `Im z ≥ 1`
-- it differs from `expSum M c` by at most a constant times a power of the size.
def HasSing (M : ℕ) (U : ℍ → ℂ) (c : ℕ → ℂ) : Prop :=
  ∃ B : ℝ, ∃ m : ℕ, ∀ z : ℍ, |z.re| ≤ 1 / 2 → 1 ≤ z.im → ‖U z - expSum M c z‖ ≤ B * size z ^ m

end

public section

private lemma tendsto_exp_aux (B : ℝ) (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ ↦ B * (1 + y) ^ m * Real.exp (-(a * y))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ (1 + y) ^ m * Real.exp (-(a * (1 + y)))) atTop (𝓝 0) := by
    have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
    have h3 : Tendsto (fun y : ℝ ↦ a * (1 + y)) atTop atTop :=
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id).const_mul_atTop ha
    have h4 := (h2.comp h3).const_mul ((a ^ m)⁻¹)
    rw [mul_zero] at h4
    refine h4.congr fun y ↦ ?_
    simp only [Function.comp_apply, mul_pow]
    field_simp
  have h2 := h1.const_mul (B * Real.exp a)
  rw [mul_zero] at h2
  refine h2.congr fun y ↦ ?_
  have : Real.exp (-(a * y)) = Real.exp a * Real.exp (-(a * (1 + y))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring

-- A combination of growing exponentials of moderate growth is trivial.
private lemma coeff_eq_zero {M : ℕ} {d : ℕ → ℂ} {B : ℝ} {m : ℕ}
    (h : ∀ y : ℝ, 1 ≤ y → ‖∑ j ∈ Finset.Icc 1 M, d j * Real.exp (π * j * y)‖ ≤ B * (1 + y) ^ m) :
    ∀ j ∈ Finset.Icc 1 M, d j = 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have htop : d (M + 1) = 0 := by
      have h1 : Tendsto (fun y : ℝ ↦ B * (1 + y) ^ m * Real.exp (-((π * (M + 1)) * y)) +
          ∑ j ∈ Finset.Icc 1 M, ‖d j‖ * Real.exp (-((π * (M + 1 - j)) * y))) atTop (𝓝 0) := by
        have h2 : Tendsto (fun y : ℝ ↦ ∑ j ∈ Finset.Icc 1 M,
            ‖d j‖ * Real.exp (-((π * (M + 1 - j)) * y))) atTop (𝓝 (∑ j ∈ Finset.Icc 1 M, 0)) := by
          refine tendsto_finsetSum _ fun j hj ↦ ?_
          have hj' : (j : ℝ) ≤ M := by exact_mod_cast (Finset.mem_Icc.mp hj).2
          have h3 := tendsto_exp_aux ‖d j‖ 0 (a := π * (M + 1 - j))
            (mul_pos Real.pi_pos (by linarith))
          simpa using h3
        have h3 := (tendsto_exp_aux B m (a := π * (M + 1)) (by positivity)).add h2
        simpa using h3
      have h2 : ∀ᶠ y : ℝ in atTop, ‖d (M + 1)‖ ≤ B * (1 + y) ^ m *
          Real.exp (-((π * (M + 1)) * y)) +
          ∑ j ∈ Finset.Icc 1 M, ‖d j‖ * Real.exp (-((π * (M + 1 - j)) * y)) := by
        filter_upwards [eventually_ge_atTop 1] with y hy
        have h3 := h y hy
        rw [Finset.sum_Icc_succ_top (by omega)] at h3
        have h4 : d (M + 1) * Real.exp (π * (M + 1 : ℕ) * y) =
            (∑ j ∈ Finset.Icc 1 M, d j * Real.exp (π * j * y) +
              d (M + 1) * Real.exp (π * (M + 1 : ℕ) * y)) -
              ∑ j ∈ Finset.Icc 1 M, d j * Real.exp (π * j * y) := by ring
        have h5 : ‖d (M + 1)‖ * Real.exp (π * (M + 1 : ℕ) * y) ≤ B * (1 + y) ^ m +
            ∑ j ∈ Finset.Icc 1 M, ‖d j‖ * Real.exp (π * j * y) := by
          have h6 : ‖d (M + 1) * (Real.exp (π * (M + 1 : ℕ) * y) : ℂ)‖ =
              ‖d (M + 1)‖ * Real.exp (π * (M + 1 : ℕ) * y) := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          rw [← h6, h4]
          refine (norm_sub_le _ _).trans (add_le_add h3 ((norm_sum_le _ _).trans (le_of_eq ?_)))
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have h7 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (-((π * (M + 1)) * y))).le
        have h8 : Real.exp (π * (M + 1 : ℕ) * y) * Real.exp (-((π * (M + 1)) * y)) = 1 := by
          rw [← Real.exp_add]; push_cast; simp
        rw [mul_assoc, h8, mul_one, add_mul, Finset.sum_mul] at h7
        refine h7.trans (le_of_eq ?_)
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring
      exact norm_le_zero_iff.mp (ge_of_tendsto h1 h2)
    have h4 := ih fun y hy ↦ by
      have := h y hy
      rwa [Finset.sum_Icc_succ_top (by omega), htop, zero_mul, add_zero] at this
    intro j hj
    rw [Finset.mem_Icc] at hj
    rcases Nat.lt_or_ge j (M + 1) with h5 | h5
    · exact h4 j (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩)
    · rw [show j = M + 1 by omega]; exact htop

variable {M : ℕ} {U V : ℍ → ℂ} {c d : ℕ → ℂ}

-- The point `x + i y` for `y ≥ 1`.
private noncomputable def pt (x y : ℝ) (hy : 1 ≤ y) : ℍ :=
  ⟨x + y * Complex.I, by simpa using (by linarith : (0 : ℝ) < y)⟩

private lemma pt_re (x y : ℝ) (hy : 1 ≤ y) : (pt x y hy).re = x := by
  change (x + y * Complex.I : ℂ).re = x; simp

private lemma pt_im (x y : ℝ) (hy : 1 ≤ y) : (pt x y hy).im = y := by
  change (x + y * Complex.I : ℂ).im = y; simp

private lemma size_pt_le {x y : ℝ} (hy : 1 ≤ y) (hx : |x| ≤ 1 / 2) :
    size (pt x y hy) ≤ 2 * (1 + y) := by
  refine (size_le_of_re (by rw [pt_re]; exact hx)).trans ?_
  rw [pt_im]
  have : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
  linarith

private lemma expSum_pt (M : ℕ) (c : ℕ → ℂ) (x y : ℝ) (hy : 1 ≤ y) :
    expSum M c (pt x y hy) = ∑ j ∈ Finset.Icc 1 M,
      (c j * Complex.exp (-(π * Complex.I * j * x))) * Real.exp (π * j * y) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have : ((pt x y hy : ℍ) : ℂ) = x + y * Complex.I := rfl
  rw [this, mul_assoc (c j) (Complex.exp _), Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  push_cast
  linear_combination (-(π * j * y) : ℂ) * Complex.I_sq

namespace HasSing

-- The coefficients of the singular part of a sum are the sums of the coefficients.
lemma add (hU : HasSing M U c) (hV : HasSing M V d) :
    HasSing M (fun z ↦ U z + V z) (fun j ↦ c j + d j) := by
  obtain ⟨B, m, h⟩ := hU
  obtain ⟨B', m', h'⟩ := hV
  refine ⟨|B| + |B'|, m + m', fun z hz hy ↦ ?_⟩
  have h1 : U z + V z - expSum M (fun j ↦ c j + d j) z =
      (U z - expSum M c z) + (V z - expSum M d z) := by
    simp only [expSum, add_mul, Finset.sum_add_distrib]; ring
  rw [h1]
  have h2 : size z ^ m ≤ size z ^ (m + m') := size_pow_le_size_pow z (Nat.le_add_right m m')
  have h3 : size z ^ m' ≤ size z ^ (m + m') := size_pow_le_size_pow z (Nat.le_add_left m' m)
  have h4 : 0 ≤ size z ^ m := pow_nonneg (size_nonneg z) m
  have h5 : 0 ≤ size z ^ m' := pow_nonneg (size_nonneg z) m'
  calc _ ≤ B * size z ^ m + B' * size z ^ m' := (norm_add_le _ _).trans
        (add_le_add (h z hz hy) (h' z hz hy))
    _ ≤ |B| * size z ^ (m + m') + |B'| * size z ^ (m + m') :=
        add_le_add (mul_le_mul (le_abs_self B) h2 h4 (abs_nonneg B))
          (mul_le_mul (le_abs_self B') h3 h5 (abs_nonneg B'))
    _ = _ := by ring

-- The coefficients of the singular part of a constant multiple are the multiples.
lemma const_mul (hU : HasSing M U c) (a : ℂ) :
    HasSing M (fun z ↦ a * U z) (fun j ↦ a * c j) := by
  obtain ⟨B, m, h⟩ := hU
  refine ⟨‖a‖ * B, m, fun z hz hy ↦ ?_⟩
  have h1 : a * U z - expSum M (fun j ↦ a * c j) z = a * (U z - expSum M c z) := by
    simp only [expSum, mul_assoc, ← Finset.mul_sum]; ring
  rw [h1, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h z hz hy) (norm_nonneg a)

-- The coefficients of the singular part of a difference are the differences.
lemma sub (hU : HasSing M U c) (hV : HasSing M V d) :
    HasSing M (fun z ↦ U z - V z) (fun j ↦ c j - d j) := by
  have := hU.add (hV.const_mul (-1))
  simpa [sub_eq_add_neg] using this

-- A function of moderate growth has only the trivial singular part.
private lemma eq_zero (hU : HasSing M U c) {B : ℝ} {m : ℕ}
    (h : ∀ z : ℍ, |z.re| ≤ 1 / 2 → 1 ≤ z.im → ‖U z‖ ≤ B * size z ^ m) :
    ∀ j ∈ Finset.Icc 1 M, c j = 0 := by
  obtain ⟨B', m', h'⟩ := hU
  refine coeff_eq_zero (B := |B| * 2 ^ (m + m') + |B'| * 2 ^ (m + m')) (m := m + m') fun y hy ↦ ?_
  have h1 := h (pt 0 y hy) (by rw [pt_re]; simp) (by rw [pt_im]; exact hy)
  have h2 := h' (pt 0 y hy) (by rw [pt_re]; simp) (by rw [pt_im]; exact hy)
  rw [expSum_pt] at h2
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h2
  have h3 := size_pt_le (x := 0) hy (by simp)
  have hs := size_nonneg (pt 0 y hy)
  set s := ∑ j ∈ Finset.Icc 1 M, c j * (Real.exp (π * j * y) : ℂ) with hsdef
  have hp : ∀ n ≤ m + m', size (pt 0 y hy) ^ n ≤ (2 * (1 + y)) ^ (m + m') := fun n hn ↦
    (pow_le_pow_left₀ hs h3 n).trans (pow_le_pow_right₀ (by linarith) hn)
  calc ‖s‖ = ‖U (pt 0 y hy) - (U (pt 0 y hy) - s)‖ := by ring_nf
    _ ≤ ‖U (pt 0 y hy)‖ + ‖U (pt 0 y hy) - s‖ := norm_sub_le _ _
    _ ≤ B * size (pt 0 y hy) ^ m + B' * size (pt 0 y hy) ^ m' := add_le_add h1 h2
    _ ≤ |B| * (2 * (1 + y)) ^ (m + m') + |B'| * (2 * (1 + y)) ^ (m + m') :=
        add_le_add (mul_le_mul (le_abs_self B) (hp m (by omega)) (pow_nonneg hs _) (abs_nonneg B))
          (mul_le_mul (le_abs_self B') (hp m' (by omega)) (pow_nonneg hs _) (abs_nonneg B'))
    _ = _ := by rw [mul_pow]; ring

-- The coefficients of a singular part are unique.
lemma unique (hU : HasSing M U c) (hU' : HasSing M U d) : ∀ j ∈ Finset.Icc 1 M, c j = d j := by
  intro j hj
  have h := (hU.sub hU').eq_zero (B := 0) (m := 0) (fun z _ _ ↦ by simp) j hj
  exact sub_eq_zero.mp h

-- If the difference `U(z + 1) - ε U(z)` is bounded by a power of the size for `Im z ≥ 1`, then the
-- coefficients of the singular part of `U` with `(-1) ^ j ≠ ε` vanish.
lemma parity (hU : HasSing M U c) {ε : ℂ} {B : ℝ} {m : ℕ}
    (h : ∀ z : ℍ, 1 ≤ z.im → ‖U (T • z) - ε * U z‖ ≤ B * size z ^ m) :
    ∀ j ∈ Finset.Icc 1 M, (-1 : ℂ) ^ j ≠ ε → c j = 0 := by
  obtain ⟨B', m', h'⟩ := hU
  have key := coeff_eq_zero (M := M) (m := m + m')
    (d := fun j ↦ c j * Complex.exp (-(π * Complex.I * j * (1 / 2 : ℝ))) -
      ε * (c j * Complex.exp (-(π * Complex.I * j * (-1 / 2 : ℝ)))))
    (B := |B| * 2 ^ (m + m') + (1 + ‖ε‖) * |B'| * 2 ^ (m + m')) fun y hy ↦ ?_
  · intro j hj hne
    have h1 := key j hj
    have h2 : Complex.exp (-(π * Complex.I * j * (1 / 2 : ℝ))) =
        (-1) ^ j * Complex.exp (-(π * Complex.I * j * (-1 / 2 : ℝ))) := by
      have h3 : ((-1 : ℂ)) ^ j = Complex.exp (-(π * Complex.I * j)) := by
        rw [show (-1 : ℂ) = Complex.exp (-(π * Complex.I)) by
          rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num, ← Complex.exp_nat_mul]
        congr 1; ring
      rw [h3, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [h2] at h1
    have h4 : c j * (((-1 : ℂ) ^ j - ε) *
        Complex.exp (-(π * Complex.I * j * (-1 / 2 : ℝ)))) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact h5
    · exact absurd h5 (mul_ne_zero (sub_ne_zero.mpr hne) (Complex.exp_ne_zero _))
  · have hT : T • pt (-1 / 2) y hy = pt (1 / 2) y hy := by
      ext
      rw [coe_T_smul]
      change ((-1 / 2 : ℝ) + y * Complex.I + 1 : ℂ) = ((1 / 2 : ℝ) + y * Complex.I : ℂ)
      push_cast; ring
    have h1 := h (pt (-1 / 2) y hy) (by rw [pt_im]; exact hy)
    rw [hT] at h1
    have h2 := h' (pt (-1 / 2) y hy) (by rw [pt_re, abs_le]; norm_num) (by rw [pt_im]; exact hy)
    have h3 := h' (pt (1 / 2) y hy) (by rw [pt_re, abs_le]; norm_num) (by rw [pt_im]; exact hy)
    have s2 := size_pt_le (x := -1 / 2) hy (by rw [abs_le]; norm_num)
    have s3 := size_pt_le (x := 1 / 2) hy (by rw [abs_le]; norm_num)
    have hp : ∀ x : ℝ, size (pt x y hy) ≤ 2 * (1 + y) → ∀ n ≤ m + m',
        size (pt x y hy) ^ n ≤ (2 * (1 + y)) ^ (m + m') := fun x hx n hn ↦
      (pow_le_pow_left₀ (size_nonneg _) hx n).trans (pow_le_pow_right₀ (by linarith) hn)
    have hsum : ∑ j ∈ Finset.Icc 1 M, (c j * Complex.exp (-(π * Complex.I * j * (1 / 2 : ℝ))) -
        ε * (c j * Complex.exp (-(π * Complex.I * j * (-1 / 2 : ℝ))))) *
        (Real.exp (π * j * y) : ℂ) =
        expSum M c (pt (1 / 2) y hy) - ε * expSum M c (pt (-1 / 2) y hy) := by
      rw [expSum_pt, expSum_pt, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
    set a := pt (1 / 2) y hy
    set b := pt (-1 / 2) y hy
    have hid : expSum M c a - ε * expSum M c b =
        (U a - ε * U b) - (U a - expSum M c a) + ε * (U b - expSum M c b) := by ring
    rw [hid]
    calc _ ≤ ‖U a - ε * U b‖ + ‖U a - expSum M c a‖ + ‖ε‖ * ‖U b - expSum M c b‖ := by
          refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
          rw [norm_mul]
      _ ≤ |B| * (2 * (1 + y)) ^ (m + m') + |B'| * (2 * (1 + y)) ^ (m + m') +
          ‖ε‖ * (|B'| * (2 * (1 + y)) ^ (m + m')) := by
          have e1 : ‖U a - ε * U b‖ ≤ |B| * (2 * (1 + y)) ^ (m + m') := h1.trans
            (mul_le_mul (le_abs_self B) (hp _ s2 m (by omega)) (pow_nonneg (size_nonneg _) _)
              (abs_nonneg B))
          have e2 : ‖U a - expSum M c a‖ ≤ |B'| * (2 * (1 + y)) ^ (m + m') := h3.trans
            (mul_le_mul (le_abs_self B') (hp _ s3 m' (by omega)) (pow_nonneg (size_nonneg _) _)
              (abs_nonneg B'))
          have e3 : ‖U b - expSum M c b‖ ≤ |B'| * (2 * (1 + y)) ^ (m + m') := h2.trans
            (mul_le_mul (le_abs_self B') (hp _ s2 m' (by omega)) (pow_nonneg (size_nonneg _) _)
              (abs_nonneg B'))
          gcongr
      _ = _ := by rw [mul_pow]; ring

end HasSing

end

end MathlibExt.Analysis.CKMRVInterpolation.Internal
