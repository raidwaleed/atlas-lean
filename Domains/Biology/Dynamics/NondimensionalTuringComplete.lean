/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.TuringPatterns
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Domains.Biology.Dynamics.PlanarStability

/-!
# Nondimensional Turing conditions and the critical diffusion ratio

The linearization of a two-species reaction-diffusion system with Jacobian sign structure
`f_u, f_v > 0`, `g_u, g_v < 0`, rescaled to `u_t = u_xx + u + v`, `v_t = D v_xx - F u - G v`
with `F, G, D > 0`: Turing's conditions `F > G > 1`, `D - G > 2 √(D (F - G))`, the unstable
band of squared wavenumbers, Neumann modes on a finite interval, and the critical diffusion
ratio `D_c = (√(F - G) + √F)²`.
-/

@[expose] public section

namespace WantedExt.Biology.NondimensionalTuringWanted

open Matrix MathlibExt.Biology.Dynamics.TuringPatterns

/-- The Jacobian `J = [[1, 1], [-F, -G]]` of the nondimensionalized kinetics
`(u + v, -F u - G v)` at the homogeneous steady state, with the convention of
`MathlibExt.Biology.Dynamics.TuringPatterns.modeMatrix` (`J i j` is the partial derivative of
the `i`-th reaction term in the `j`-th species). -/
def nondimJacobian (F G : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1; -F, -G]

private lemma trace_nondimJacobian (F G : ℝ) : (nondimJacobian F G).trace = 1 - G := by
  simp [nondimJacobian, Matrix.trace_fin_two]
  ring

private lemma det_nondimJacobian (F G : ℝ) : (nondimJacobian F G).det = F - G := by
  simp [nondimJacobian, Matrix.det_fin_two]
  ring

private lemma isHurwitz_nondimJacobian_iff (F G : ℝ) :
    (nondimJacobian F G).IsHurwitz ↔ G < F ∧ 1 < G := by
  rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos,
    trace_nondimJacobian, det_nondimJacobian]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma nondim_sum_eq (F G D : ℝ) :
    D * nondimJacobian F G 0 0 + 1 * nondimJacobian F G 1 1 = D - G := by
  simp [nondimJacobian]
  ring

private lemma nondim_bandDiscriminant_eq (F G D : ℝ) :
    bandDiscriminant (nondimJacobian F G) 1 D = (D - G) ^ 2 - 4 * D * (F - G) := by
  simp [bandDiscriminant, nondimJacobian, Matrix.det_fin_two]
  ring

private lemma nondim_bandLower_eq (F G D : ℝ) :
    bandLower (nondimJacobian F G) 1 D =
      (D - G - Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D) := by
  unfold bandLower
  rw [nondim_bandDiscriminant_eq, nondim_sum_eq]
  ring

private lemma nondim_bandUpper_eq (F G D : ℝ) :
    bandUpper (nondimJacobian F G) 1 D =
      (D - G + Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D) := by
  unfold bandUpper
  rw [nondim_bandDiscriminant_eq, nondim_sum_eq]
  ring

private lemma nondim_crit_iff {F G D : ℝ} (hF : 0 < F) (hG : 0 < G) (hD : 0 < D) (hGF : G < F) :
    2 * Real.sqrt (D * (F - G)) < D - G ↔ (Real.sqrt (F - G) + Real.sqrt F) ^ 2 < D := by
  have hFG : 0 < F - G := sub_pos.mpr hGF
  set a := Real.sqrt (F - G)
  set b := Real.sqrt F
  set x := Real.sqrt D
  have ha : 0 < a := Real.sqrt_pos.mpr hFG
  have hb : 0 < b := Real.sqrt_pos.mpr hF
  have hx : 0 < x := Real.sqrt_pos.mpr hD
  have ha2 : a ^ 2 = F - G := Real.sq_sqrt hFG.le
  have hb2 : b ^ 2 = F := Real.sq_sqrt hF.le
  have hx2 : x ^ 2 = D := Real.sq_sqrt hD.le
  have hsqrt : Real.sqrt (D * (F - G)) = x * a := Real.sqrt_mul hD.le (F - G)
  have hlt_ab : a < b := Real.sqrt_lt_sqrt hFG.le (by linarith)
  have hid : D - G - 2 * Real.sqrt (D * (F - G)) = (x - a - b) * (x - a + b) := by
    rw [hsqrt]
    nlinarith only [ha2, hb2, hx2]
  constructor
  · intro h
    have hprod : 0 < (x - a - b) * (x - a + b) := by linarith
    have hpos2 : 0 < x - a + b := by linarith
    have hpos1 : 0 < x - a - b := pos_of_mul_pos_left hprod hpos2.le
    have hab_lt : a + b < x := by linarith
    have hsq : (a + b) ^ 2 < x ^ 2 := by nlinarith
    linarith
  · intro h
    have hsq : (a + b) ^ 2 < x ^ 2 := by linarith
    have hab_lt : a + b < x := by nlinarith
    have hpos1 : 0 < x - a - b := by linarith
    have hpos2 : 0 < x - a + b := by linarith
    have hprod : 0 < (x - a - b) * (x - a + b) := mul_pos hpos1 hpos2
    linarith

/-- **Nondimensional Turing conditions and the critical diffusion ratio.** Let `F, G, D > 0`
and `J = [[1, 1], [-F, -G]]`, so that the Fourier mode of wavenumber `k` of
`u_t = u_xx + u + v`, `v_t = D v_xx - F u - G v` evolves under `J - k² diag(1, D)`
(`modeMatrix J 1 D k`); a mode is unstable when this matrix has an eigenvalue with positive
real part (`IsUnstableMode`), and stability without diffusion means `J` is Hurwitz.

1. *Continuous wavenumbers.* `J` is Hurwitz and some real `k` gives an unstable mode iff
   `F > G > 1` and `D - G > 2 √(D (F - G))`.
2. `h(k²) = det (J - k² diag(1, D)) = D k⁴ - (D - G) k² + (F - G)`.
3. Under these conditions the unstable wavenumbers are exactly those with
   `k₋² < k² < k₊²`, `k_±² = (D - G ± √((D - G)² - 4 D (F - G))) / (2 D)`.
4. *Finite domain.* For `L > 0`, `J` is Hurwitz and some Neumann mode `k = n π / L`,
   `n ≥ 1`, of `[0, L]` is unstable iff `F > G > 1`, `D - G > 2 √(D (F - G))` and
   `k₋² < (n π / L)² < k₊²` for some `n ≥ 1`.
5. On every short enough interval no Neumann mode `n ≥ 1` is unstable.
6. Given `F > G > 1`, `D - G > 2 √(D (F - G))` iff `D > D_c = (√(F - G) + √F)²`.
7. Given `F > G > 1` (`F' = F - 1 > G' = G - 1 > 0`) and `D > D_c`, the band is nonempty
   (`k₋² < k₊²`) and every long enough interval has an unstable Neumann mode `n ≥ 1`.

Source: T. E. Woolley, A. L. Krause and E. A. Gaffney, *Bespoke Turing systems*,
Bull. Math. Biol. 83 (2021), 41, Section 2.1, Equations (4)–(19). -/
public theorem nondimensional_turing_conditions {F G D : ℝ} (hF : 0 < F) (hG : 0 < G)
    (hD : 0 < D) :
    (((nondimJacobian F G).IsHurwitz ∧ ∃ k : ℝ, IsUnstableMode (nondimJacobian F G) 1 D k) ↔
        G < F ∧ 1 < G ∧ 2 * Real.sqrt (D * (F - G)) < D - G) ∧
    (∀ k : ℝ, (modeMatrix (nondimJacobian F G) 1 D k).det =
        D * k ^ 4 - (D - G) * k ^ 2 + (F - G)) ∧
    (G < F → 1 < G → 2 * Real.sqrt (D * (F - G)) < D - G →
      ∀ k : ℝ, IsUnstableMode (nondimJacobian F G) 1 D k ↔
        (D - G - Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D) < k ^ 2 ∧
          k ^ 2 < (D - G + Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D)) ∧
    (∀ L : ℝ, 0 < L →
      (((nondimJacobian F G).IsHurwitz ∧ ∃ n : ℕ, 1 ≤ n ∧
          IsUnstableMode (nondimJacobian F G) 1 D (neumannWavenumber L n)) ↔
        G < F ∧ 1 < G ∧ 2 * Real.sqrt (D * (F - G)) < D - G ∧
          ∃ n : ℕ, 1 ≤ n ∧
            (D - G - Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D) <
              (n * Real.pi / L) ^ 2 ∧
            (n * Real.pi / L) ^ 2 <
              (D - G + Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D))) ∧
    (∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, 0 < L → L ≤ L₀ → ∀ n : ℕ, 1 ≤ n →
      ¬ IsUnstableMode (nondimJacobian F G) 1 D (neumannWavenumber L n)) ∧
    (G < F → 1 < G →
      (2 * Real.sqrt (D * (F - G)) < D - G ↔ (Real.sqrt (F - G) + Real.sqrt F) ^ 2 < D)) ∧
    (G < F → 1 < G → (Real.sqrt (F - G) + Real.sqrt F) ^ 2 < D →
      (D - G - Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D) <
          (D - G + Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D) ∧
        ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∃ n : ℕ, 1 ≤ n ∧
          IsUnstableMode (nondimJacobian F G) 1 D (neumannWavenumber L n)) := by
  have h1 : ((nondimJacobian F G).IsHurwitz ∧
        ∃ k : ℝ, IsUnstableMode (nondimJacobian F G) 1 D k) ↔
      G < F ∧ 1 < G ∧ 2 * Real.sqrt (D * (F - G)) < D - G := by
    rw [isHurwitz_nondimJacobian_iff]
    constructor
    · rintro ⟨⟨hGF, h1G⟩, hk⟩
      have htr : (nondimJacobian F G).trace < 0 := by rw [trace_nondimJacobian]; linarith
      have hdet : 0 < (nondimJacobian F G).det := by rw [det_nondimJacobian]; linarith
      have ht := (exists_isUnstableMode_iff (by norm_num : (0 : ℝ) < 1) hD htr hdet).mp hk
      rw [one_mul, det_nondimJacobian, nondim_sum_eq] at ht
      exact ⟨hGF, h1G, ht⟩
    · rintro ⟨hGF, h1G, ht⟩
      have htr : (nondimJacobian F G).trace < 0 := by rw [trace_nondimJacobian]; linarith
      have hdet : 0 < (nondimJacobian F G).det := by rw [det_nondimJacobian]; linarith
      refine ⟨⟨hGF, h1G⟩,
        (exists_isUnstableMode_iff (by norm_num : (0 : ℝ) < 1) hD htr hdet).mpr ?_⟩
      rwa [one_mul, det_nondimJacobian, nondim_sum_eq]
  have h2 : ∀ k : ℝ, (modeMatrix (nondimJacobian F G) 1 D k).det =
      D * k ^ 4 - (D - G) * k ^ 2 + (F - G) := by
    intro k
    rw [det_modeMatrix]
    simp [dispersionDet, nondimJacobian, Matrix.det_fin_two]
    ring
  have h3 : G < F → 1 < G → 2 * Real.sqrt (D * (F - G)) < D - G →
      ∀ k : ℝ, IsUnstableMode (nondimJacobian F G) 1 D k ↔
        (D - G - Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D) < k ^ 2 ∧
          k ^ 2 < (D - G + Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D) := by
    intro hGF h1G ht k
    have htr : (nondimJacobian F G).trace < 0 := by rw [trace_nondimJacobian]; linarith
    rw [isUnstableMode_iff_dispersionDet_neg htr (by norm_num) hD.le,
      dispersionDet_neg_iff (by norm_num) hD, nondim_bandDiscriminant_eq,
      nondim_bandLower_eq, nondim_bandUpper_eq]
    have ht' : 2 * Real.sqrt (1 * D * (nondimJacobian F G).det) <
        D * nondimJacobian F G 0 0 + 1 * nondimJacobian F G 1 1 := by
      rwa [one_mul, det_nondimJacobian, nondim_sum_eq]
    have hΔ : 0 < (D - G) ^ 2 - 4 * D * (F - G) := by
      obtain ⟨_, hsq⟩ := two_mul_sqrt_lt_iff.mp ht'
      rw [det_nondimJacobian, nondim_sum_eq] at hsq
      linarith
    exact ⟨fun ⟨_, hlo, hhi⟩ => ⟨hlo, hhi⟩, fun ⟨hlo, hhi⟩ => ⟨hΔ, hlo, hhi⟩⟩
  have h4 : ∀ L : ℝ, 0 < L →
      (((nondimJacobian F G).IsHurwitz ∧ ∃ n : ℕ, 1 ≤ n ∧
          IsUnstableMode (nondimJacobian F G) 1 D (neumannWavenumber L n)) ↔
        G < F ∧ 1 < G ∧ 2 * Real.sqrt (D * (F - G)) < D - G ∧
          ∃ n : ℕ, 1 ≤ n ∧
            (D - G - Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D) <
              (n * Real.pi / L) ^ 2 ∧
            (n * Real.pi / L) ^ 2 <
              (D - G + Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D)) := by
    intro L _
    constructor
    · rintro ⟨hH, n, hn1, hmode⟩
      obtain ⟨hGF, h1G, ht⟩ := h1.mp ⟨hH, neumannWavenumber L n, hmode⟩
      obtain ⟨hlo, hhi⟩ := (h3 hGF h1G ht (neumannWavenumber L n)).mp hmode
      exact ⟨hGF, h1G, ht, n, hn1, hlo, hhi⟩
    · rintro ⟨hGF, h1G, ht, n, hn1, hlo, hhi⟩
      refine ⟨(isHurwitz_nondimJacobian_iff F G).mpr ⟨hGF, h1G⟩, n, hn1,
        (h3 hGF h1G ht (neumannWavenumber L n)).mpr ⟨hlo, hhi⟩⟩
  have h5 : ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, 0 < L → L ≤ L₀ → ∀ n : ℕ, 1 ≤ n →
      ¬ IsUnstableMode (nondimJacobian F G) 1 D (neumannWavenumber L n) := by
    let Q : ℝ := |1 - G| / (1 + D) + (|D - G| + |F - G|) / D + 1
    have hQ1 : 1 ≤ Q := by
      have : 0 ≤ |1 - G| / (1 + D) := by positivity
      have : 0 ≤ (|D - G| + |F - G|) / D := by positivity
      linarith
    have hQpos : 0 < Q := by linarith
    have hsqrtQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQpos
    refine ⟨Real.pi / Real.sqrt Q, div_pos Real.pi_pos hsqrtQ, fun L hL hLL0 n hn1 hmode => ?_⟩
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hpi_le : Real.sqrt Q ≤ Real.pi / L := by
      have h1' : L * Real.sqrt Q ≤ Real.pi := by
        have := (le_div_iff₀ hsqrtQ).mp hLL0
        linarith
      exact (le_div_iff₀ hL).mpr (by linarith)
    have hk_le : Real.sqrt Q ≤ neumannWavenumber L n := by
      unfold neumannWavenumber
      have hpiL : 0 < Real.pi / L := div_pos Real.pi_pos hL
      have : Real.pi / L ≤ n * Real.pi / L := by
        rw [mul_div_assoc]
        nlinarith
      linarith
    set q := (neumannWavenumber L n) ^ 2
    have hq_ge : Q ≤ q := by
      have hsq := pow_le_pow_left₀ hsqrtQ.le hk_le 2
      rwa [Real.sq_sqrt hQpos.le] at hsq
    have hq1 : 1 ≤ q := le_trans hQ1 hq_ge
    have htr : (modeMatrix (nondimJacobian F G) 1 D (neumannWavenumber L n)).trace ≤ 0 := by
      rw [trace_modeMatrix, trace_nondimJacobian]
      have h1' : |1 - G| / (1 + D) ≤ q := by
        have : 0 ≤ (|D - G| + |F - G|) / D := by positivity
        linarith
      rw [div_le_iff₀ (by positivity)] at h1'
      nlinarith [le_abs_self (1 - G)]
    have hdet : 0 ≤ (modeMatrix (nondimJacobian F G) 1 D (neumannWavenumber L n)).det := by
      rw [h2]
      have h1' : (|D - G| + |F - G|) / D ≤ q := by
        have : 0 ≤ |1 - G| / (1 + D) := by positivity
        linarith
      rw [div_le_iff₀ hD] at h1'
      have hq4 : (neumannWavenumber L n) ^ 4 = q ^ 2 := by dsimp [q]; ring
      rw [hq4]
      nlinarith [le_abs_self (D - G), neg_abs_le (F - G), abs_nonneg (D - G), abs_nonneg (F - G)]
    rw [isUnstableMode_iff] at hmode
    rcases hmode with htr_pos | hdet_neg <;> linarith
  have h6 : G < F → 1 < G →
      (2 * Real.sqrt (D * (F - G)) < D - G ↔ (Real.sqrt (F - G) + Real.sqrt F) ^ 2 < D) :=
    fun hGF _ => nondim_crit_iff hF hG hD hGF
  have h7 : G < F → 1 < G → (Real.sqrt (F - G) + Real.sqrt F) ^ 2 < D →
      (D - G - Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D) <
          (D - G + Real.sqrt ((D - G) ^ 2 - 4 * D * (F - G))) / (2 * D) ∧
        ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∃ n : ℕ, 1 ≤ n ∧
          IsUnstableMode (nondimJacobian F G) 1 D (neumannWavenumber L n) := by
    intro hGF h1G hDc
    have ht : 2 * Real.sqrt (D * (F - G)) < D - G := (h6 hGF h1G).mpr hDc
    have htr : (nondimJacobian F G).trace < 0 := by rw [trace_nondimJacobian]; linarith
    have hdet : 0 < (nondimJacobian F G).det := by rw [det_nondimJacobian]; linarith
    have ht' : 2 * Real.sqrt (1 * D * (nondimJacobian F G).det) <
        D * nondimJacobian F G 0 0 + 1 * nondimJacobian F G 1 1 := by
      rwa [one_mul, det_nondimJacobian, nondim_sum_eq]
    have hΔ : 0 < (D - G) ^ 2 - 4 * D * (F - G) := by
      obtain ⟨_, hsq⟩ := two_mul_sqrt_lt_iff.mp ht'
      rw [det_nondimJacobian, nondim_sum_eq] at hsq
      linarith
    refine ⟨div_lt_div_of_pos_right (by linarith [Real.sqrt_pos.mpr hΔ]) (by positivity), ?_⟩
    obtain ⟨L₀, hL₀, hL⟩ := exists_isUnstableMode_neumannWavenumber
      (by norm_num : (0 : ℝ) < 1) hD htr hdet ht'
    refine ⟨L₀, hL₀, fun L hLL0 => ?_⟩
    obtain ⟨n, hmode⟩ := hL L hLL0
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exfalso
      exact not_isUnstableMode_zero htr hdet 1 D (by simpa [neumannWavenumber] using hmode)
    · exact ⟨n, hn_pos, hmode⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

end WantedExt.Biology.NondimensionalTuringWanted
