/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Approximation.SparseRestrictedIsometry
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Sparse recovery by ℓ₁ minimization

For `s ≥ 1`, suppose the sensing matrix has the restricted isometry property of order `2 s`
with constant `δ < √2 - 1`. For any set of at most `s` coordinates, `sum_abs_sub_le_of_hasRIP`
and `sqrt_sum_sq_sub_le_of_hasRIP` bound the ℓ₁ and ℓ₂ errors of an exact-feasible ℓ₁ minimizer
by multiples of the ℓ₁ mass outside that set. The ℓ₂ bound includes a factor `1 / √s`.
If the signal's measured residual has ℓ₂ norm at most `ε`, then
`sqrt_sum_sq_sub_le_of_hasRIP_of_noisy` gives the same ℓ₂ bound plus a multiple of `ε` for
an ℓ₁ minimizer over vectors with measured residual of ℓ₂ norm at most `ε`.

## References

* Emmanuel J. Candès, *The restricted isometry property and its implications for compressed
  sensing*, C. R. Acad. Sci. Paris, Ser. I 346 (2008), 589–592, Theorem 1.2, equations (4) and (5)
  (p. 590), and Theorem 1.3, equation (8) (p. 591). Section 2 obtains (5) by taking zero noise in
  the noisy bound.
* Emmanuel J. Candès, Justin K. Romberg, and Terence Tao, *Stable Signal Recovery from Incomplete
  and Inaccurate Measurements*, Comm. Pure Appl. Math. 59 (2006), 1207–1223, Section 2.
  Candès (2008), Section 2, credits this argument as the basis of the recovery proofs.

Source: E. J. Candès, *The restricted isometry property and its implications for compressed
sensing*, C. R. Acad. Sci. Paris, Ser. I 346 (2008) 589–592, doi:10.1016/j.crma.2008.03.014,
Theorems 1.2 and 1.3.
-/

@[expose] public section

open Finset Matrix MathlibExt.Analysis.Approximation.SparseRestrictedIsometry

namespace MathlibExt.Analysis.Approximation.SparseRecoveryRIPWanted

/-- The cone constraint obtained by comparing the ℓ₁ norms on `S` and its complement. -/
private lemma sum_abs_sub_compl_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x xhat : ι → ℝ} (hle : ∑ j, |xhat j| ≤ ∑ j, |x j|) (S : Finset ι) :
    ∑ j ∈ Sᶜ, |xhat j - x j| ≤ ∑ j ∈ S, |xhat j - x j| + 2 * ∑ j ∈ Sᶜ, |x j| := by
  have hhead := sum_le_sum (s := S) fun j _ =>
    (abs_sub_abs_le_abs_sub (x j) (xhat j)).trans_eq (abs_sub_comm _ _)
  have htail := sum_le_sum (s := Sᶜ) fun j _ => abs_sub (xhat j) (x j)
  rw [sum_sub_distrib] at hhead
  rw [sum_add_distrib] at htail
  rw [← sum_add_sum_compl S (fun j => |xhat j|), ← sum_add_sum_compl S (fun j => |x j|)] at hle
  linarith

/-- The `ℓ₂` estimate at the heart of Candès (2008), Theorems 1.2 and 1.3: with `h` split
into its `s` largest entries off `T₀`, the next block and the tail, the restricted isometry
property and Lemma 2.1 bound the first two blocks by the measurement residual `B` and the
`ℓ₁` mass off `T₀`, and every tail entry is at most the average of the first block, so the
tail contributes at most the same `ℓ₁` mass divided by `√s`. -/
private lemma sqrt_sum_sq_le_aux {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {Φ : Matrix (Fin m) ι ℝ} {s : ℕ} {δ : ℝ} (hs : 1 ≤ s) (hΦ : HasRIP Φ (2 * s) δ)
    (hδ1 : δ < 1) {h : ι → ℝ} {B : ℝ} (hB : √(∑ i, (Φ *ᵥ h) i ^ 2) ≤ B)
    {T₀ : Finset ι} (hT₀ : #T₀ ≤ s) :
    √(∑ j, h j ^ 2) ≤ √(1 + δ) / (1 - δ) * B +
      (1 + √2 * δ / (1 - δ)) * ((∑ j ∈ T₀ᶜ, |h j|) / √s) ∧
      ∑ j ∈ T₀, |h j| ≤ √s * (√(1 + δ) / (1 - δ) * B) +
        (√2 * δ / (1 - δ)) * ∑ j ∈ T₀ᶜ, |h j| := by
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  have hc : 0 ≤ √(1 + δ) / (1 - δ) * B :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by linarith)) hB0
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hT : T₀ᶜ = ∅ := Finset.eq_empty_of_isEmpty _
    have hT' : T₀ = ∅ := Finset.eq_empty_of_isEmpty _
    rw [hT, hT']
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero, zero_div, mul_zero,
      add_zero]
    exact ⟨hc, mul_nonneg (Real.sqrt_nonneg _) hc⟩
  have hδ0 : 0 ≤ δ := hΦ.nonneg (by omega)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hsq : 0 < √(s : ℝ) := Real.sqrt_pos.mpr hs0
  have hΦ' : HasRIP Φ (s + s) δ := by rwa [← two_mul]
  obtain ⟨T₁, hT₁R, hT₁card, htop⟩ := exists_subset_card_eq_min_abs_le h T₀ᶜ s
  set W := T₀ᶜ \ T₁ with hWdef
  set M := ∑ j ∈ T₁, |h j| with hMdef
  have hT₁s : #T₁ ≤ s := hT₁card.trans_le (min_le_left _ _)
  have hdisj01 : Disjoint T₀ T₁ := disjoint_of_subset_right hT₁R disjoint_compl_right
  have hdisj0W : Disjoint T₀ W := disjoint_of_subset_right sdiff_subset disjoint_compl_right
  have hdisj1W : Disjoint T₁ W := disjoint_sdiff
  have hM0 : 0 ≤ M := sum_nonneg fun j _ => abs_nonneg _
  have hbound : ∀ k ∈ W, |h k| ≤ M / s := by
    intro k hk
    have hcard : #T₁ = s := by
      have htail : 0 < #(T₀ᶜ \ T₁) := card_pos.mpr ⟨k, hk⟩
      rw [card_sdiff_of_subset hT₁R] at htail
      omega
    rw [le_div_iff₀ hs0]
    calc |h k| * s = ∑ _j ∈ T₁, |h k| := by rw [sum_const, hcard, nsmul_eq_mul, mul_comm]
      _ ≤ M := sum_le_sum fun j hj => htop j hj k hk
  set K := (M + ∑ j ∈ W, |h j|) / √s with hK
  have hKE : K = (∑ j ∈ T₀ᶜ, |h j|) / √s := by
    rw [hK, add_comm, hMdef, hWdef, sum_sdiff hT₁R]
  have hW0 : 0 ≤ ∑ j ∈ W, |h j| := sum_nonneg fun _ _ => abs_nonneg _
  have hK0 : 0 ≤ K := div_nonneg (add_nonneg hM0 hW0) hsq.le
  have hcross (T : Finset ι) (hT : #T ≤ s) (hd : Disjoint T W) :
      -(δ * √(∑ j ∈ T, h j ^ 2) * K) ≤ (Φ *ᵥ restr h T) ⬝ᵥ (Φ *ᵥ restr h W) := by
    have hb := abs_dotProduct_restr_le hΦ' h (restr h T) hT
      (fun j hj => restr_of_notMem hj) _ W le_rfl hd (M / s) M
      (div_nonneg hM0 hs0.le) hbound (by rw [mul_div_cancel₀ _ hs0.ne'])
    rw [sum_restr_sq] at hb
    exact neg_le_of_abs_le hb
  -- Treat the first two blocks as one for isometry, separately for the cross terms.
  set u := restr h (T₀ ∪ T₁)
  have hu : u = restr h T₀ + restr h T₁ := by
    funext j
    by_cases hj : j ∈ T₀
    · simp [u, restr, hj, disjoint_left.mp hdisj01 hj]
    · simp [u, restr, hj]
  have hW : W = (T₀ ∪ T₁)ᶜ := by rw [hWdef, sdiff_eq_inter_compl, compl_union]
  have hdecomp : u + restr h W = h := by
    rw [hW]
    funext j
    simp only [u, Pi.add_apply, restr, mem_compl, ite_not]
    split <;> simp
  have husp : hammingNorm u ≤ 2 * s :=
    (hammingNorm_le_card (T := T₀ ∪ T₁) fun _ hj => restr_of_notMem hj).trans
      ((card_union_le _ _).trans (by omega))
  set A := ∑ j ∈ T₀, h j ^ 2
  set Bsq := ∑ j ∈ T₁, h j ^ 2
  have hA0 : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hBsq0 : 0 ≤ Bsq := sum_nonneg fun _ _ => sq_nonneg _
  have hunorm : ∑ j, u j ^ 2 = A + Bsq := by rw [sum_restr_sq, sum_union hdisj01]
  obtain ⟨hlow, hup⟩ := hΦ u husp
  rw [hunorm] at hlow hup
  set N := √(A + Bsq) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hN2 : N ^ 2 = A + Bsq := Real.sq_sqrt (add_nonneg hA0 hBsq0)
  have hdot : (Φ *ᵥ u) ⬝ᵥ (Φ *ᵥ h) ≤ √(1 + δ) * N * B := by
    have hPu : √(∑ i, (Φ *ᵥ u) i ^ 2) ≤ √(1 + δ) * N := by
      rw [hN, ← Real.sqrt_mul (by positivity : 0 ≤ 1 + δ)]
      exact Real.sqrt_le_sqrt hup
    exact (Real.sum_mul_le_sqrt_mul_sqrt univ (Φ *ᵥ u) (Φ *ᵥ h)).trans
      (mul_le_mul hPu hB (Real.sqrt_nonneg _) (by positivity))
  have hmain : (1 - δ) * (A + Bsq) ≤ √(1 + δ) * N * B + δ * (√A + √Bsq) * K := by
    have hΦh : Φ *ᵥ h = Φ *ᵥ u + Φ *ᵥ restr h W := by rw [← mulVec_add, hdecomp]
    have heq : (Φ *ᵥ u) ⬝ᵥ (Φ *ᵥ h) = (∑ i, (Φ *ᵥ u) i ^ 2) +
        ((Φ *ᵥ restr h T₀) ⬝ᵥ (Φ *ᵥ restr h W) + (Φ *ᵥ restr h T₁) ⬝ᵥ (Φ *ᵥ restr h W)) := by
      rw [hΦh, dotProduct_add, ← add_dotProduct, ← mulVec_add, ← hu]
      simp only [dotProduct, sq]
    linarith only [hlow, heq, hdot, hcross T₀ hT₀ hdisj0W, hcross T₁ hT₁s hdisj1W]
  have hab : √A + √Bsq ≤ √2 * N := by
    rw [hN, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.le_sqrt_of_sq_le
    simpa only [Real.sq_sqrt hA0, Real.sq_sqrt hBsq0] using
      (add_sq_le (a := √A) (b := √Bsq))
  have hNle : N ≤ √(1 + δ) / (1 - δ) * B + (√2 * δ / (1 - δ)) * K := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ (sub_pos.mpr hδ1)]
    rcases hN0.eq_or_lt with hzero | hpos
    · rw [← hzero, zero_mul]
      positivity
    refine le_of_mul_le_mul_right ?_ hpos
    calc N * (1 - δ) * N = (1 - δ) * (A + Bsq) := by rw [← hN2]; ring
      _ ≤ √(1 + δ) * N * B + δ * (√A + √Bsq) * K := hmain
      _ ≤ √(1 + δ) * N * B + δ * (√2 * N) * K := by gcongr
      _ = (√(1 + δ) * B + √2 * δ * K) * N := by ring
  -- Bound the tail's squared norm by its largest possible entry times its ℓ₁ mass.
  have hWsq : ∑ j ∈ W, h j ^ 2 ≤ K ^ 2 := by
    calc ∑ j ∈ W, h j ^ 2 ≤ (M / s) * ∑ j ∈ W, |h j| := by
          rw [mul_sum]
          refine sum_le_sum fun j hj => ?_
          rw [← sq_abs, sq]
          exact mul_le_mul_of_nonneg_right (hbound j hj) (abs_nonneg _)
      _ ≤ K ^ 2 := by
          rw [hK, div_pow, Real.sq_sqrt hs0.le, div_mul_eq_mul_div, sq]
          exact div_le_div_of_nonneg_right
            (mul_le_mul (le_add_of_nonneg_right hW0) (le_add_of_nonneg_left hM0) hW0
              (add_nonneg hM0 hW0)) hs0.le
  constructor
  · have htot : ∑ j, h j ^ 2 = (A + Bsq) + ∑ j ∈ W, h j ^ 2 := by
      rw [hW, ← sum_add_sum_compl (T₀ ∪ T₁), sum_union hdisj01]
    calc √(∑ j, h j ^ 2) ≤ N + K := by
          rw [Real.sqrt_le_left (add_nonneg hN0 hK0), htot, ← hN2]
          exact (add_le_add le_rfl hWsq).trans (pow_add_pow_le hN0 hK0 (by decide))
      _ ≤ √(1 + δ) / (1 - δ) * B + (√2 * δ / (1 - δ)) * K + K := add_le_add_left hNle _
      _ = _ := by rw [hKE]; ring
  · have hcs : ∑ j ∈ T₀, |h j| ≤ √s * N := by
      rw [hN, ← Real.sqrt_mul hs0.le]
      apply Real.le_sqrt_of_sq_le
      refine sq_sum_le_card_mul_sum_sq.trans ?_
      simp only [sq_abs]
      exact mul_le_mul (by exact_mod_cast hT₀) (le_add_of_nonneg_right hBsq0) hA0 hs0.le
    refine hcs.trans ((mul_le_mul_of_nonneg_left hNle hsq.le).trans_eq ?_)
    rw [hKE, mul_add, mul_left_comm _ (√2 * δ / (1 - δ)), mul_div_cancel₀ _ hsq.ne']

/-- For real `δ < √2 - 1`, both `δ` and the ratio `√2 δ / (1 - δ)` are less than one. -/
private lemma ratio_lt_one {δ : ℝ} (hδ : δ < √2 - 1) : δ < 1 ∧ √2 * δ / (1 - δ) < 1 := by
  have hδ1 : δ < 1 := by linarith [Real.sqrt_two_lt_three_halves]
  refine ⟨hδ1, (div_lt_one (sub_pos.mpr hδ1)).mpr ?_⟩
  linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    mul_pos (sub_pos.mpr hδ) (show 0 < √(2 : ℝ) + 1 by positivity)]

/-- **Noiseless recovery, `ℓ₁` error** (E. J. Candès, *The restricted isometry property and its
implications for compressed sensing*, C. R. Acad. Sci. Paris, Ser. I 346 (2008) 589–592,
Theorem 1.2, eq. (4)): let `s ≥ 1` and let `Φ` have the restricted isometry property of order
`2 s` with a constant `δ < √2 - 1`. Let `xhat` be a solution of `min ‖x̃‖₁` subject to
`Φ x̃ = Φ x`. Then `‖xhat - x‖₁ ≤ C₀ ‖x - x_s‖₁` with `C₀ = 2 (1 + ρ) / (1 - ρ)` and
`ρ = √2 δ / (1 - δ)`; here `‖x - x_s‖₁` is replaced by `∑_{j ∉ S} |x j|` for an arbitrary set
`S` of at most `s` indices, an equivalent formulation since `x_s` is the best `s`-term
approximation of `x`. -/
theorem sum_abs_sub_le_of_hasRIP {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {Φ : Matrix (Fin m) ι ℝ} {s : ℕ} (hs : 1 ≤ s) {δ : ℝ} (hΦ : HasRIP Φ (2 * s) δ)
    (hδ : δ < √2 - 1) {x xhat : ι → ℝ} (hfeas : Φ *ᵥ xhat = Φ *ᵥ x)
    (hmin : ∀ w : ι → ℝ, Φ *ᵥ w = Φ *ᵥ x → ∑ j, |xhat j| ≤ ∑ j, |w j|)
    {S : Finset ι} (hS : #S ≤ s) :
    ∑ j, |xhat j - x j| ≤
      2 * (1 + √2 * δ / (1 - δ)) / (1 - √2 * δ / (1 - δ)) * ∑ j ∈ Sᶜ, |x j| := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Finset.univ_eq_empty, Finset.eq_empty_of_isEmpty Sᶜ]
  obtain ⟨hδ1, hρ⟩ := ratio_lt_one hδ
  set ρ := √2 * δ / (1 - δ)
  have hρ0 : 0 ≤ ρ :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hΦ.nonneg (by omega))) (sub_nonneg.mpr hδ1.le)
  have hker : Φ *ᵥ (xhat - x) = 0 := by rw [mulVec_sub, hfeas, sub_self]
  have hnull := sum_abs_le_of_mulVec_eq_zero hs hΦ hδ1 hker hS
  change ∑ j ∈ S, |xhat j - x j| ≤ ρ * ∑ j ∈ Sᶜ, |xhat j - x j| at hnull
  have hcone := sum_abs_sub_compl_le (hmin x rfl) S
  have htail : ∑ j ∈ Sᶜ, |xhat j - x j| ≤ (2 * ∑ j ∈ Sᶜ, |x j|) / (1 - ρ) := by
    apply (le_div_iff₀ (sub_pos.mpr hρ)).2
    linarith only [hcone, hnull]
  calc
    ∑ j, |xhat j - x j| = ∑ j ∈ S, |xhat j - x j| + ∑ j ∈ Sᶜ, |xhat j - x j| :=
      (sum_add_sum_compl S _).symm
    _ ≤ (1 + ρ) * ∑ j ∈ Sᶜ, |xhat j - x j| := by linarith only [hnull]
    _ ≤ (1 + ρ) * ((2 * ∑ j ∈ Sᶜ, |x j|) / (1 - ρ)) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = _ := by ring

/-- **Noisy recovery** (E. J. Candès, *The restricted isometry property and its implications for
compressed sensing*, C. R. Acad. Sci. Paris, Ser. I 346 (2008) 589–592, Theorem 1.3, eq. (8)):
let `s ≥ 1` and let `Φ` have the restricted isometry property of order `2 s` with a constant
`δ < √2 - 1`. Observe `y = Φ x + z` with `‖z‖₂ ≤ ε`, and let `xhat` be a solution of
`min ‖x̃‖₁` subject to `‖y - Φ x̃‖₂ ≤ ε` (problem (7)). Then
`‖xhat - x‖₂ ≤ C₀ s^{-1/2} ‖x - x_s‖₁ + C₁ ε` with `ρ = √2 δ / (1 - δ)`,
`α = 2 √(1 + δ) / (1 - δ)`, `C₀ = 2 (1 + ρ) / (1 - ρ)` and `C₁ = 2 α / (1 - ρ)`; here
`‖x - x_s‖₁` is replaced by `∑_{j ∉ S} |x j|` for an arbitrary set `S` of at most `s` indices,
an equivalent formulation since `x_s` is the best `s`-term approximation of `x`. -/
theorem sqrt_sum_sq_sub_le_of_hasRIP_of_noisy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {Φ : Matrix (Fin m) ι ℝ} {s : ℕ} (hs : 1 ≤ s) {δ : ℝ} (hΦ : HasRIP Φ (2 * s) δ)
    (hδ : δ < √2 - 1) {x xhat : ι → ℝ} {y z : Fin m → ℝ} (hy : y = Φ *ᵥ x + z) {ε : ℝ}
    (hz : √(∑ i, z i ^ 2) ≤ ε) (hfeas : √(∑ i, (y - Φ *ᵥ xhat) i ^ 2) ≤ ε)
    (hmin : ∀ w : ι → ℝ, √(∑ i, (y - Φ *ᵥ w) i ^ 2) ≤ ε → ∑ j, |xhat j| ≤ ∑ j, |w j|)
    {S : Finset ι} (hS : #S ≤ s) :
    √(∑ j, (xhat j - x j) ^ 2) ≤
      2 * (1 + √2 * δ / (1 - δ)) / (1 - √2 * δ / (1 - δ)) / √s * ∑ j ∈ Sᶜ, |x j| +
        2 * (2 * √(1 + δ) / (1 - δ)) / (1 - √2 * δ / (1 - δ)) * ε := by
  obtain ⟨hδ1, hρ⟩ := ratio_lt_one hδ
  have hε : 0 ≤ ε := (Real.sqrt_nonneg _).trans hz
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [Finset.univ_eq_empty, Finset.eq_empty_of_isEmpty Sᶜ, sum_empty, Real.sqrt_zero,
      mul_zero, zero_add]
    exact mul_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr hρ.le)) hε
  have hδ0 : 0 ≤ δ := hΦ.nonneg (by omega)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hsq : 0 < √(s : ℝ) := Real.sqrt_pos.mpr hs0
  set ρ := √2 * δ / (1 - δ)
  set α := 2 * √(1 + δ) / (1 - δ) with hαdef
  have hρ0 : 0 ≤ ρ := div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hδ0) (sub_nonneg.mpr hδ1.le)
  have hD : 0 < 1 - ρ := sub_pos.mpr hρ
  have hnoise : y - Φ *ᵥ x = z := by rw [hy, add_sub_cancel_left]
  have hcone := sum_abs_sub_compl_le (hmin x (by rwa [hnoise])) S
  -- The two residuals have the same bound, so the quadratic estimate suffices.
  have hres : √(∑ i, (Φ *ᵥ (xhat - x)) i ^ 2) ≤ 2 * ε := by
    have he : Φ *ᵥ (xhat - x) = z - (y - Φ *ᵥ xhat) := by
      rw [mulVec_sub, ← hnoise, sub_sub_sub_cancel_left]
    rw [he, Real.sqrt_le_left (by positivity)]
    calc
      _ ≤ ∑ i, 2 * (z i ^ 2 + (y - Φ *ᵥ xhat) i ^ 2) := by
        refine sum_le_sum fun i _ => ?_
        rw [Pi.sub_apply, sub_eq_add_neg]
        simpa only [neg_sq] using (add_sq_le (a := z i) (b := -(y - Φ *ᵥ xhat) i))
      _ ≤ (2 * ε) ^ 2 := by
        rw [← mul_sum, sum_add_distrib]
        linarith only [(Real.sqrt_le_left hε).mp hz, (Real.sqrt_le_left hε).mp hfeas]
  obtain ⟨hL2, hTbound⟩ := sqrt_sum_sq_le_aux hs hΦ hδ1 hres hS
  have hαeq : √(1 + δ) / (1 - δ) * (2 * ε) = α * ε := by rw [hαdef]; ring
  simp only [Pi.sub_apply, hαeq] at hL2 hTbound
  have htail : ∑ j ∈ Sᶜ, |xhat j - x j| ≤ (2 * ∑ j ∈ Sᶜ, |x j| + √s * (α * ε)) / (1 - ρ) := by
    apply (le_div_iff₀ hD).mpr
    linarith only [hcone, hTbound]
  calc
    _ ≤ α * ε + (1 + ρ) * ((∑ j ∈ Sᶜ, |xhat j - x j|) / √s) := hL2
    _ ≤ α * ε + (1 + ρ) * (((2 * ∑ j ∈ Sᶜ, |x j| + √s * (α * ε)) / (1 - ρ)) / √s) := by
      gcongr
    _ = _ := by field_simp; ring

/-- **Noiseless recovery, `ℓ₂` error** (E. J. Candès, *The restricted isometry property and its
implications for compressed sensing*, C. R. Acad. Sci. Paris, Ser. I 346 (2008) 589–592,
Theorem 1.2, eq. (5)): let `s ≥ 1` and let `Φ` have the restricted isometry property of order
`2 s` with a constant `δ < √2 - 1`. Let `xhat` be a solution of `min ‖x̃‖₁` subject to
`Φ x̃ = Φ x`. Then `‖xhat - x‖₂ ≤ C₀ s^{-1/2} ‖x - x_s‖₁` with `C₀ = 2 (1 + ρ) / (1 - ρ)` and
`ρ = √2 δ / (1 - δ)`; here `‖x - x_s‖₁` is replaced by `∑_{j ∉ S} |x j|` for an arbitrary set
`S` of at most `s` indices, an equivalent formulation since `x_s` is the best `s`-term
approximation of `x`. -/
theorem sqrt_sum_sq_sub_le_of_hasRIP {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {Φ : Matrix (Fin m) ι ℝ} {s : ℕ} (hs : 1 ≤ s) {δ : ℝ} (hΦ : HasRIP Φ (2 * s) δ)
    (hδ : δ < √2 - 1) {x xhat : ι → ℝ} (hfeas : Φ *ᵥ xhat = Φ *ᵥ x)
    (hmin : ∀ w : ι → ℝ, Φ *ᵥ w = Φ *ᵥ x → ∑ j, |xhat j| ≤ ∑ j, |w j|)
    {S : Finset ι} (hS : #S ≤ s) :
    √(∑ j, (xhat j - x j) ^ 2) ≤
      2 * (1 + √2 * δ / (1 - δ)) / (1 - √2 * δ / (1 - δ)) / √s * ∑ j ∈ Sᶜ, |x j| := by
  have hy : Φ *ᵥ x = Φ *ᵥ x + (0 : Fin m → ℝ) := (add_zero _).symm
  have hfeas' : √(∑ i, (Φ *ᵥ x - Φ *ᵥ xhat) i ^ 2) ≤ 0 := by simp [hfeas]
  have hmin' (w : ι → ℝ) (hw : √(∑ i, (Φ *ᵥ x - Φ *ᵥ w) i ^ 2) ≤ 0) :
      ∑ j, |xhat j| ≤ ∑ j, |w j| := by
    have hsq : (∑ i, (Φ *ᵥ x - Φ *ᵥ w) i ^ 2) ≤ 0 := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (Real.sqrt_le_left (le_refl (0 : ℝ))).mp hw
    have hsum := hsq.antisymm (sum_nonneg fun _ _ => sq_nonneg _)
    apply hmin w
    funext i
    exact (sub_eq_zero.mp ((sum_sq_eq_zero_iff univ _).mp hsum i (mem_univ i))).symm
  simpa only [mul_zero, add_zero] using
    sqrt_sum_sq_sub_le_of_hasRIP_of_noisy hs hΦ hδ hy (by simp) hfeas' hmin' hS

end MathlibExt.Analysis.Approximation.SparseRecoveryRIPWanted
