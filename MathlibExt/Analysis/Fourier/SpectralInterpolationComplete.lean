/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import MathlibExt.Analysis.Fourier.SpectralConventions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Periodic Fourier aliasing, orthogonal $L^2$ splitting, and spectral differentiation

This module proves `spectralInterpolationAliasingIdentity`, establishing the fundamental
identities of periodic Fourier collocation and spectral differentiation (Canuto–Hussaini–
Quarteroni–Zang, §§2.1.2–2.1.3; Trefethen, Ch. 3):

1. **Aliasing identity**: for $N = 2M$ ($M \ge 1$) and any continuous $2\pi$-periodic function
   $u$ with absolutely convergent Fourier series,
   $\tilde{u}_k = \hat{u}_k + \sum_{m \in \mathbb{Z} \setminus \{0\}} \hat{u}_{k + mN}$.
2. **Orthogonal $L^2$ error splitting**:
   $\|u - I_N u\|_2^2 = \|u - P_N u\|_2^2 + \|P_N u - I_N u\|_2^2$.
3. **Spectral differentiation**: termwise differentiation of $I_N u$, Fourier coefficients of the
   symmetric derivative (zeroing the Nyquist mode $-M$), agreement at grid nodes with the
   derivative of the Nyquist-split interpolant, and real-valuedness for real-valued $u$.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Analysis.SpectralInterpolationWanted

open MeasureTheory
open scoped BigOperators
open MathlibExt.Analysis.Fourier.SpectralConventions

instance : Fact (0 < 2 * Real.pi) := ⟨by have h := Real.pi_pos; positivity⟩

noncomputable def gridNode (N : ℕ) (j : ZMod N) : ℝ :=
  2 * Real.pi * (j.val : ℝ) / (N : ℝ)

noncomputable def samples (N : ℕ) [NeZero N]
    (u : C(AddCircle (2 * Real.pi), ℂ)) : ZMod N → ℂ :=
  fun j => u (↑(gridNode N j) : AddCircle (2 * Real.pi))

noncomputable def discreteCoeff (N : ℕ) [NeZero N]
    (u : C(AddCircle (2 * Real.pi), ℂ)) (k : ℤ) : ℂ :=
  normalizedDft (samples N u) (k : ZMod N)

noncomputable def truncation (M : ℕ)
    (u : C(AddCircle (2 * Real.pi), ℂ)) : AddCircle (2 * Real.pi) → ℂ :=
  fun x => ∑ k ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1),
    fourierCoeff (⇑u) k • (fourier k) x

noncomputable def sampledFourierSum (N M : ℕ) [NeZero N]
    (u : C(AddCircle (2 * Real.pi), ℂ)) : AddCircle (2 * Real.pi) → ℂ :=
  fun x => ∑ k ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1),
    discreteCoeff N u k • (fourier k) x

noncomputable def symmetricDeriv (N M : ℕ) [NeZero N]
    (u : C(AddCircle (2 * Real.pi), ℂ)) : AddCircle (2 * Real.pi) → ℂ :=
  fun x => ∑ k ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
    (Complex.I * (k : ℂ) * discreteCoeff N u k) • (fourier k) x

noncomputable def symmetricSampledFourierSum (N M : ℕ) [NeZero N]
    (u : C(AddCircle (2 * Real.pi), ℂ)) : AddCircle (2 * Real.pi) → ℂ :=
  fun x => (∑ k ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
      discreteCoeff N u k • (fourier k) x) +
    (((1 / 2 : ℂ) * discreteCoeff N u (-(M : ℤ))) •
      ((fourier (-(M : ℤ))) x + (fourier (M : ℤ)) x))

/-! ### Helper lemmas for discrete characters and Fourier modes -/

private lemma fourier_coe_two_pi (k : ℤ) (y : ℝ) :
    (fourier k (↑y : AddCircle (2 * Real.pi)) : ℂ) =
      Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

private lemma fourier_gridNode {N : ℕ} [NeZero N] (n : ℤ) (j : ZMod N) :
    (fourier n (↑(gridNode N j) : AddCircle (2 * Real.pi)) : ℂ) =
      ZMod.stdAddChar (j * (n : ZMod N)) := by
  have hcast : (((j.val : ℤ) * n : ℤ) : ZMod N) = j * (n : ZMod N) := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.stdAddChar_coe, fourier_coe_two_pi]
  congr 1
  simp only [gridNode]
  push_cast
  ring

private lemma sum_stdAddChar_mul {N : ℕ} [NeZero N] (r : ZMod N) :
    (∑ j : ZMod N, ZMod.stdAddChar (j * r)) = if r = 0 then (N : ℂ) else 0 := by
  split_ifs with hr
  · simp only [hr, mul_zero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]
  · have hcomm : (∑ j : ZMod N, ZMod.stdAddChar (j * r)) =
        ∑ j : ZMod N, ZMod.stdAddChar (r * j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
    rw [hcomm]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hr)

private lemma inv_N_mul_sum_stdAddChar_mul {N : ℕ} [NeZero N] (r : ZMod N) :
    (N : ℂ)⁻¹ * (∑ j : ZMod N, ZMod.stdAddChar (j * r)) = if r = 0 then 1 else 0 := by
  rw [sum_stdAddChar_mul]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  split_ifs
  · exact inv_mul_cancel₀ hN
  · simp

private lemma star_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, Complex.star_def,
    ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]

private lemma integrable_finset_sum' {ι : Type*} (S : Finset ι)
    (f : ι → AddCircle (2 * Real.pi) → ℂ)
    (hf : ∀ i ∈ S, Integrable (f i) AddCircle.haarAddCircle) :
    Integrable (fun t => ∑ i ∈ S, f i t) AddCircle.haarAddCircle := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      have hia : Integrable (f a) AddCircle.haarAddCircle := hf a (Finset.mem_insert_self a s)
      have his : Integrable (fun t => ∑ i ∈ s, f i t) AddCircle.haarAddCircle :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hadd : Integrable (fun t => f a t + ∑ i ∈ s, f i t) AddCircle.haarAddCircle :=
        hia.add his
      simpa only [Finset.sum_insert ha] using hadd

private lemma integral_finset_sum' {ι : Type*} (S : Finset ι)
    (f : ι → AddCircle (2 * Real.pi) → ℂ)
    (hf : ∀ i ∈ S, Integrable (f i) AddCircle.haarAddCircle) :
    (∫ t : AddCircle (2 * Real.pi), ∑ i ∈ S, f i t ∂AddCircle.haarAddCircle) =
      ∑ i ∈ S, ∫ t : AddCircle (2 * Real.pi), f i t ∂AddCircle.haarAddCircle := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      have hia : Integrable (f a) AddCircle.haarAddCircle := hf a (Finset.mem_insert_self a s)
      have his : ∀ i ∈ s, Integrable (f i) AddCircle.haarAddCircle :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hsum_int : Integrable (fun t => ∑ i ∈ s, f i t) AddCircle.haarAddCircle :=
        integrable_finset_sum' s f his
      simp_rw [Finset.sum_insert ha]
      rw [integral_add hia hsum_int, ih his]

/-! ### Part 1: Periodic Fourier aliasing identity -/

private lemma discreteCoeff_aliasing {N : ℕ} [NeZero N]
    (u : C(AddCircle (2 * Real.pi), ℂ))
    (hsum : Summable (fun k : ℤ => ‖fourierCoeff (⇑u) k‖))
    (hpoint : ∀ x : AddCircle (2 * Real.pi),
      HasSum (fun k : ℤ => fourierCoeff (⇑u) k • (fourier k) x) (u x))
    (k : ℤ) :
    discreteCoeff N u k = fourierCoeff (⇑u) k +
      ∑' (m : { m : ℤ // m ≠ 0 }), fourierCoeff (⇑u) (k + (m : ℤ) * (N : ℤ)) := by
  have hsum_j : ∀ j : ZMod N,
      HasSum (fun n : ℤ =>
        ZMod.stdAddChar (-(j * (k : ZMod N))) *
          (fourierCoeff (⇑u) n • (fourier n) (↑(gridNode N j) : AddCircle (2 * Real.pi))))
        (ZMod.stdAddChar (-(j * (k : ZMod N))) * samples N u j) :=
    fun j => (hpoint (↑(gridNode N j) : AddCircle (2 * Real.pi))).mul_left _
  have hhasSum_dft :
      HasSum (fun n : ℤ =>
        ∑ j : ZMod N,
          ZMod.stdAddChar (-(j * (k : ZMod N))) *
            (fourierCoeff (⇑u) n • (fourier n) (↑(gridNode N j) : AddCircle (2 * Real.pi))))
        (∑ j : ZMod N, ZMod.stdAddChar (-(j * (k : ZMod N))) * samples N u j) :=
    hasSum_sum fun j _ => hsum_j j
  have hhasSum_norm :
      HasSum (fun n : ℤ =>
        (N : ℂ)⁻¹ * ∑ j : ZMod N,
          ZMod.stdAddChar (-(j * (k : ZMod N))) *
            (fourierCoeff (⇑u) n • (fourier n) (↑(gridNode N j) : AddCircle (2 * Real.pi))))
        (discreteCoeff N u k) := by
    simpa only [discreteCoeff, normalizedDft, ZMod.dft_apply, smul_eq_mul] using
      hhasSum_dft.mul_left (N : ℂ)⁻¹
  have hterm : ∀ n : ℤ,
      (N : ℂ)⁻¹ * ∑ j : ZMod N,
        ZMod.stdAddChar (-(j * (k : ZMod N))) *
          (fourierCoeff (⇑u) n • (fourier n) (↑(gridNode N j) : AddCircle (2 * Real.pi))) =
      if ((n : ZMod N) - (k : ZMod N)) = 0 then fourierCoeff (⇑u) n else 0 := by
    intro n
    have hinner :
        (∑ j : ZMod N,
          ZMod.stdAddChar (-(j * (k : ZMod N))) *
            (fourierCoeff (⇑u) n • (fourier n) (↑(gridNode N j) : AddCircle (2 * Real.pi)))) =
        fourierCoeff (⇑u) n *
          ∑ j : ZMod N, ZMod.stdAddChar (j * ((n : ZMod N) - (k : ZMod N))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [fourier_gridNode, smul_eq_mul]
      have hmul : ZMod.stdAddChar (-(j * (k : ZMod N))) * ZMod.stdAddChar (j * (n : ZMod N)) =
          ZMod.stdAddChar (j * ((n : ZMod N) - (k : ZMod N))) := by
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      calc
        ZMod.stdAddChar (-(j * (k : ZMod N))) *
            (fourierCoeff (⇑u) n * ZMod.stdAddChar (j * (n : ZMod N)))
          = fourierCoeff (⇑u) n *
              (ZMod.stdAddChar (-(j * (k : ZMod N))) * ZMod.stdAddChar (j * (n : ZMod N))) := by
              ring
        _ = fourierCoeff (⇑u) n * ZMod.stdAddChar (j * ((n : ZMod N) - (k : ZMod N))) := by
              rw [hmul]
    rw [hinner]
    calc
      (N : ℂ)⁻¹ * (fourierCoeff (⇑u) n *
          ∑ j : ZMod N, ZMod.stdAddChar (j * ((n : ZMod N) - (k : ZMod N))))
        = fourierCoeff (⇑u) n *
            ((N : ℂ)⁻¹ * ∑ j : ZMod N, ZMod.stdAddChar (j * ((n : ZMod N) - (k : ZMod N)))) := by
            ring
      _ = fourierCoeff (⇑u) n * (if ((n : ZMod N) - (k : ZMod N)) = 0 then 1 else 0) := by
            rw [inv_N_mul_sum_stdAddChar_mul]
      _ = if ((n : ZMod N) - (k : ZMod N)) = 0 then fourierCoeff (⇑u) n else 0 := by
            split_ifs <;> simp
  have hdisc_eq :
      discreteCoeff N u k =
        ∑' n : ℤ, if ((n : ZMod N) - (k : ZMod N)) = 0 then fourierCoeff (⇑u) n else 0 := by
    rw [← hhasSum_norm.tsum_eq]
    congr 1
    ext n
    exact hterm n
  -- Reindex the nonzero terms `n = k + m * N` along `m : ℤ`
  have hinj : Function.Injective (fun m : ℤ => k + m * (N : ℤ)) := by
    intro m₁ m₂ hm
    have hN : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    exact mul_right_cancel₀ hN (add_left_cancel hm)
  have hsum_Z : Summable (fun m : ℤ => fourierCoeff (⇑u) (k + m * (N : ℤ))) :=
    (Summable.of_norm hsum).comp_injective hinj
  have htsum_eq :
      (∑' n : ℤ, if ((n : ZMod N) - (k : ZMod N)) = 0 then fourierCoeff (⇑u) n else 0) =
      ∑' m : ℤ, fourierCoeff (⇑u) (k + m * (N : ℤ)) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun m => k + (m : ℤ) * (N : ℤ)) ?_ ?_ ?_
    · intro ⟨m₁, _⟩ ⟨m₂, _⟩ hm
      exact Subtype.ext (hinj hm)
    · intro n hn
      simp only [Function.mem_support, ne_eq] at hn
      have hsub : (n : ZMod N) - (k : ZMod N) = 0 := by
        by_contra hne
        simp [hne] at hn
      have hdiv : ((N : ℤ)) ∣ (n - k) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa using hsub
      rcases hdiv with ⟨m, hm⟩
      have hnm : k + m * (N : ℤ) = n := by linarith
      refine ⟨⟨m, ?_⟩, hnm⟩
      simp only [Function.mem_support, ne_eq, hnm]
      simpa [hsub] using hn
    · intro ⟨m, _⟩
      simp
  rw [hdisc_eq, htsum_eq]
  have hsplit := hsum_Z.tsum_eq_add_tsum_ite (0 : ℤ)
  rw [hsplit]
  simp only [zero_mul, add_zero]
  congr 1
  rw [← tsum_subtype_eq_of_support_subset (s := {m : ℤ | m ≠ 0})]
  · refine tsum_congr fun ⟨m, hm⟩ => ?_
    have hm' : m ≠ 0 := hm
    simp [hm']
  · intro m hm
    simp only [Function.mem_support, ne_eq] at hm
    intro h0
    simp [h0] at hm

/-! ### Part 2: Fourier coefficients of trigonometric polynomials and $L^2$ orthogonality -/

private lemma fourierCoeff_trigPoly (S : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    fourierCoeff (fun x : AddCircle (2 * Real.pi) => ∑ n ∈ S, c n • (fourier n) x) k =
      if k ∈ S then c k else 0 := by
  have hint : ∀ n ∈ S,
      Integrable (fun t : AddCircle (2 * Real.pi) =>
        fourier (-k) t • (c n • (fourier n) t)) AddCircle.haarAddCircle := by
    intro n _
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    fun_prop
  simp only [fourierCoeff, Finset.smul_sum]
  rw [integral_finset_sum' S _ hint]
  have hterm : ∀ n ∈ S,
      (∫ t : AddCircle (2 * Real.pi),
        fourier (-k) t • (c n • (fourier n) t) ∂AddCircle.haarAddCircle) =
      if n = k then c n else 0 := by
    intro n _
    have hcomm : ∀ t : AddCircle (2 * Real.pi),
        fourier (-k) t • (c n • (fourier n) t) = c n • (fourier (-k) t • (fourier n) t) := by
      intro t
      simp only [smul_eq_mul]
      ring
    simp_rw [hcomm]
    rw [integral_smul]
    have hfc : (∫ t : AddCircle (2 * Real.pi),
        fourier (-k) t • (fourier n) t ∂AddCircle.haarAddCircle) =
        fourierCoeff (T := 2 * Real.pi) (fourier n) k := rfl
    rw [hfc, fourierCoeff_fourier]
    by_cases hnk : n = k
    · subst hnk; simp
    · simp [hnk]
  rw [Finset.sum_congr rfl hterm]
  simp

private lemma fourierCoeff_sub_truncation (M : ℕ)
    (u : C(AddCircle (2 * Real.pi), ℂ)) {k : ℤ}
    (hk : k ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1)) :
    fourierCoeff (fun t : AddCircle (2 * Real.pi) => u t - truncation M u t) k = 0 := by
  have hcu : Continuous (fun t : AddCircle (2 * Real.pi) => fourier (-k) t • u t) := by
    fun_prop
  have hcp : Continuous (fun t : AddCircle (2 * Real.pi) =>
      fourier (-k) t • truncation M u t) := by
    unfold truncation
    fun_prop
  have hiu : Integrable (fun t : AddCircle (2 * Real.pi) => fourier (-k) t • u t)
      AddCircle.haarAddCircle :=
    hcu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hip : Integrable (fun t : AddCircle (2 * Real.pi) => fourier (-k) t • truncation M u t)
      AddCircle.haarAddCircle :=
    hcp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : fourierCoeff (fun t => u t - truncation M u t) k =
      fourierCoeff (⇑u) k - fourierCoeff (truncation M u) k := by
    simp only [fourierCoeff, smul_sub]
    exact integral_sub hiu hip
  rw [hsub]
  have htrunc : fourierCoeff (truncation M u) k = fourierCoeff (⇑u) k := by
    unfold truncation
    rw [fourierCoeff_trigPoly]
    simp [hk]
  rw [htrunc, sub_self]

private lemma l2_orthogonal_splitting {N M : ℕ} [NeZero N]
    (u : C(AddCircle (2 * Real.pi), ℂ)) :
    (∫ t, ‖⇑u t - sampledFourierSum N M u t‖ ^ 2 ∂AddCircle.haarAddCircle) =
      (∫ t, ‖⇑u t - truncation M u t‖ ^ 2 ∂AddCircle.haarAddCircle) +
      (∫ t, ‖truncation M u t - sampledFourierSum N M u t‖ ^ 2 ∂AddCircle.haarAddCircle) := by
  let S : Finset ℤ := Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1)
  let f : AddCircle (2 * Real.pi) → ℂ := fun t => u t - truncation M u t
  let g : AddCircle (2 * Real.pi) → ℂ := fun t => truncation M u t - sampledFourierSum N M u t
  have hcf : Continuous f := by
    dsimp only [f, truncation]
    fun_prop
  have hcg : Continuous g := by
    dsimp only [g, truncation, sampledFourierSum]
    fun_prop
  have hif2 : Integrable (fun t => ‖f t‖ ^ 2) AddCircle.haarAddCircle :=
    (by fun_prop : Continuous fun t => ‖f t‖ ^ 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hig2 : Integrable (fun t => ‖g t‖ ^ 2) AddCircle.haarAddCircle :=
    (by fun_prop : Continuous fun t => ‖g t‖ ^ 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfg2 : Integrable (fun t => ‖f t‖ ^ 2 + ‖g t‖ ^ 2) AddCircle.haarAddCircle :=
    hif2.add hig2
  have hcross_int : Integrable (fun t => 2 * (f t * star (g t)).re) AddCircle.haarAddCircle :=
    (by fun_prop : Continuous fun t => 2 * (f t * star (g t)).re).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpw : ∀ t : AddCircle (2 * Real.pi),
      ‖u t - sampledFourierSum N M u t‖ ^ 2 =
        ‖f t‖ ^ 2 + ‖g t‖ ^ 2 + 2 * (f t * star (g t)).re := by
    intro t
    have hsum_fg : u t - sampledFourierSum N M u t = f t + g t := by
      dsimp only [f, g]; ring
    rw [hsum_fg]
    have hns : ∀ z : ℂ, ‖z‖ ^ 2 = Complex.normSq z := fun z => by
      rw [Complex.normSq_eq_norm_sq]
    rw [hns, hns, hns, Complex.normSq_add]
    simp only [Complex.star_def]
  have hcross_zero : (∫ t, f t * star (g t) ∂AddCircle.haarAddCircle) = 0 := by
    have hg_eq : ∀ t : AddCircle (2 * Real.pi),
        f t * star (g t) =
          ∑ k ∈ S, star (fourierCoeff (⇑u) k - discreteCoeff N u k) *
            (fourier (-k) t • f t) := by
      intro t
      have hgt : g t = ∑ k ∈ S, (fourierCoeff (⇑u) k - discreteCoeff N u k) • (fourier k) t := by
        dsimp only [g, truncation, sampledFourierSum, S]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sub_smul]
      rw [hgt, star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_eq_mul, star_mul', Complex.star_def, ← fourier_neg, smul_eq_mul]
      ring
    simp_rw [hg_eq]
    rw [integral_finset_sum' S]
    · refine Finset.sum_eq_zero fun k hk => ?_
      rw [integral_const_mul]
      have hfc : (∫ t, fourier (-k) t • f t ∂AddCircle.haarAddCircle) = 0 :=
        fourierCoeff_sub_truncation M u hk
      rw [hfc, mul_zero]
    · intro k _
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      fun_prop
  have hre_zero : (∫ t, 2 * (f t * star (g t)).re ∂AddCircle.haarAddCircle) = 0 := by
    rw [integral_const_mul]
    have hre_comm : (∫ t, (f t * star (g t)).re ∂AddCircle.haarAddCircle) =
        (∫ t, f t * star (g t) ∂AddCircle.haarAddCircle).re := by
      have hint_fg : Integrable (fun t => f t * star (g t)) AddCircle.haarAddCircle :=
        (by fun_prop : Continuous fun t => f t * star (g t)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      exact Complex.reCLM.integral_comp_comm hint_fg
    rw [hre_comm, hcross_zero]
    simp
  simp_rw [hpw]
  rw [integral_add hfg2 hcross_int, integral_add hif2 hig2, hre_zero, add_zero]

/-! ### Part 3: Spectral differentiation, Nyquist splitting, and real-valuedness -/

private lemma hasDerivAt_fourier_two_pi (k : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (fourier k (↑y : AddCircle (2 * Real.pi)) : ℂ))
      (Complex.I * (k : ℂ) * (fourier k (↑x : AddCircle (2 * Real.pi)) : ℂ)) x := by
  have h := hasDerivAt_fourier (2 * Real.pi) k x
  have hcoeff : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) =
      Complex.I * (k : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
  simpa only [hcoeff] using h

private lemma hasDerivAt_trigPoly (S : Finset ℤ) (c : ℤ → ℂ) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ => ∑ k ∈ S, c k • (fourier k (↑y : AddCircle (2 * Real.pi)) : ℂ))
      (∑ k ∈ S, (Complex.I * (k : ℂ) * c k) •
        (fourier k (↑x : AddCircle (2 * Real.pi)) : ℂ)) x := by
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h := (hasDerivAt_fourier_two_pi k x).const_mul (c k)
  have heq : c k * (Complex.I * (k : ℂ) * (fourier k (↑x : AddCircle (2 * Real.pi)) : ℂ)) =
      (Complex.I * (k : ℂ) * c k) • (fourier k (↑x : AddCircle (2 * Real.pi)) : ℂ) := by
    simp only [smul_eq_mul]
    ring
  rw [heq] at h
  simpa only [smul_eq_mul] using h

private lemma nyquist_modes_eq_at_gridNode {N M : ℕ} [NeZero N] (hN : N = 2 * M) (j : ZMod N) :
    (fourier (M : ℤ) (↑(gridNode N j) : AddCircle (2 * Real.pi)) : ℂ) =
      (fourier (-(M : ℤ)) (↑(gridNode N j) : AddCircle (2 * Real.pi)) : ℂ) := by
  rw [fourier_gridNode, fourier_gridNode]
  congr 1
  have h2M : (2 * (M : ZMod N)) = 0 := by
    have : ((2 * M : ℕ) : ZMod N) = 0 := by rw [← hN, ZMod.natCast_self]
    simpa [Nat.cast_mul, Nat.cast_ofNat] using this
  have hneg : (-(M : ZMod N)) = (M : ZMod N) := by
    have : (M : ZMod N) + (M : ZMod N) = 0 := by
      rw [← two_mul, h2M]
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; linear_combination -this)
  simp [hneg]

private lemma discreteCoeff_conj_of_real {N : ℕ} [NeZero N]
    (u : C(AddCircle (2 * Real.pi), ℂ))
    (hreal : ∀ x : AddCircle (2 * Real.pi), (u x).im = 0) (k : ℤ) :
    star (discreteCoeff N u k) = discreteCoeff N u (-k) := by
  simp only [discreteCoeff, normalizedDft, ZMod.dft_apply, smul_eq_mul, star_mul', star_inv₀,
    star_natCast, star_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_stdAddChar]
  have hu : star (samples N u j) = samples N u j :=
    Complex.conj_eq_iff_im.mpr (hreal (↑(gridNode N j) : AddCircle (2 * Real.pi)))
  rw [hu]
  congr 2
  push_cast
  ring

private lemma symmetricDeriv_im_eq_zero {N M : ℕ} [NeZero N]
    (u : C(AddCircle (2 * Real.pi), ℂ))
    (hreal : ∀ x : AddCircle (2 * Real.pi), (u x).im = 0)
    (x : AddCircle (2 * Real.pi)) :
    (symmetricDeriv N M u x).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← Complex.star_def]
  simp only [symmetricDeriv, star_sum]
  refine Finset.sum_nbij (fun k : ℤ => -k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k₁ _ k₂ _ h
    exact neg_inj.mp h
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk
    exact ⟨-k, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, neg_neg k⟩
  · intro k _
    rw [smul_eq_mul, star_mul', star_mul', star_mul', Complex.star_def, ← fourier_neg,
      ← Complex.star_def, discreteCoeff_conj_of_real u hreal k, Complex.star_def, Complex.conj_I,
      map_intCast, smul_eq_mul]
    push_cast
    ring

/-! ### Main theorem -/

/-- **Periodic Fourier aliasing, orthogonal error splitting and spectral differentiation.**

Let $N=2M$ with $M\ge1$, and let $u$ be a continuous complex-valued $2\pi$-periodic function
whose absolutely convergent Fourier series sums to $u$ at every point. On the modes
$-M\le k<M$, the projection $P_Nu$ uses the continuous Fourier coefficients $\hat u_k$,
whereas the interpolant $I_Nu$ uses the coefficients $\tilde u_k$ of the $1/N$-normalised
forward DFT of the samples at $x_j=2\pi j/N$, with kernel $e^{-ikx_j}$.

For each retained mode, $\tilde u_k=\hat u_k+\sum_{m\in\mathbb Z,\,m\ne0}\hat u_{k+mN}$.
For the $L^2$ norm with normalised Haar measure,
$\|u-I_Nu\|_2^2=\|u-P_Nu\|_2^2+\|P_Nu-I_Nu\|_2^2$. The derivative of $I_Nu$ is the
trigonometric polynomial with coefficients $ik\tilde u_k$ on the retained modes. The
symmetric derivative keeps these multipliers for $-M<k<M$ and sets the coefficient at
$-M$ to zero. At the grid nodes it agrees with differentiating the interpolant that splits
$\tilde u_{-M}$ equally between modes $-M$ and $M$. For real-valued $u$, this symmetric
derivative is real-valued everywhere.

Source: C. Canuto, M. Y. Hussaini, A. Quarteroni and T. A. Zang, *Spectral Methods:
Fundamentals in Single Domains* (2006), §§2.1.2–2.1.3.

Source: L. N. Trefethen, *Spectral Methods in MATLAB* (2000), chapter 3. -/
theorem spectralInterpolationAliasingIdentity
    {N M : ℕ} [NeZero N]
    (hN : N = 2 * M) (hM : 1 ≤ M)
    (u : C(AddCircle (2 * Real.pi), ℂ))
    (hsum : Summable (fun k : ℤ => ‖fourierCoeff (⇑u) k‖))
    (hpoint : ∀ x : AddCircle (2 * Real.pi),
      HasSum (fun k : ℤ => fourierCoeff (⇑u) k • (fourier k) x) (u x)) :
    (∀ k : ℤ, k ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1) →
      discreteCoeff N u k = fourierCoeff (⇑u) k +
        ∑' (m : { m : ℤ // m ≠ 0 }), fourierCoeff (⇑u) (k + (m : ℤ) * (N : ℤ)))
    ∧ ((∫ t, ‖⇑u t - sampledFourierSum N M u t‖ ^ 2 ∂AddCircle.haarAddCircle) =
        (∫ t, ‖⇑u t - truncation M u t‖ ^ 2 ∂AddCircle.haarAddCircle) +
        (∫ t, ‖truncation M u t - sampledFourierSum N M u t‖ ^ 2 ∂AddCircle.haarAddCircle))
    ∧ ((∀ x : ℝ, deriv (fun y : ℝ => sampledFourierSum N M u (↑y : AddCircle (2 * Real.pi))) x =
          ∑ k ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1),
            (Complex.I * (k : ℂ) * discreteCoeff N u k) • (fourier k) (↑x : AddCircle (2 *
              Real.pi)))
        ∧ (∀ k : ℤ, k ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1) → k ≠ -(M : ℤ) →
            fourierCoeff (symmetricDeriv N M u) k =
              Complex.I * (k : ℂ) * discreteCoeff N u k)
        ∧ fourierCoeff (symmetricDeriv N M u) (-(M : ℤ)) = 0
        ∧ (∀ j : ZMod N, symmetricDeriv N M u (↑(gridNode N j) : AddCircle (2 * Real.pi)) =
            deriv (fun y : ℝ => symmetricSampledFourierSum N M u (↑y : AddCircle (2 * Real.pi)))
              (gridNode N j))
        ∧ ((∀ x : AddCircle (2 * Real.pi), (u x).im = 0) →
            ∀ x : AddCircle (2 * Real.pi), (symmetricDeriv N M u x).im = 0)) := by
  have _ := hM
  refine ⟨fun k _ => discreteCoeff_aliasing u hsum hpoint k,
    l2_orthogonal_splitting u, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (hasDerivAt_trigPoly (Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1))
      (discreteCoeff N u) x).deriv
  · intro k hk hkne
    unfold symmetricDeriv
    rw [fourierCoeff_trigPoly]
    have hk' : k ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1) := by
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    simp [hk']
  · unfold symmetricDeriv
    rw [fourierCoeff_trigPoly]
    have hnot : -(M : ℤ) ∉ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1) := by
      simp only [Finset.mem_Icc]
      omega
    simp [hnot]
  · intro j
    have h1 := hasDerivAt_trigPoly (Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1))
      (discreteCoeff N u) (gridNode N j)
    have h2 := ((hasDerivAt_fourier_two_pi (-(M : ℤ)) (gridNode N j)).fun_add
      (hasDerivAt_fourier_two_pi (M : ℤ) (gridNode N j))).const_mul
      ((1 / 2 : ℂ) * discreteCoeff N u (-(M : ℤ)))
    have htot : HasDerivAt
        (fun y : ℝ => symmetricSampledFourierSum N M u (↑y : AddCircle (2 * Real.pi)))
        (symmetricDeriv N M u (↑(gridNode N j) : AddCircle (2 * Real.pi)) +
          ((1 / 2 : ℂ) * discreteCoeff N u (-(M : ℤ))) *
            (Complex.I * ((-(M : ℤ) : ℤ) : ℂ) *
                (fourier (-(M : ℤ)) (↑(gridNode N j) : AddCircle (2 * Real.pi)) : ℂ) +
              Complex.I * ((M : ℤ) : ℂ) *
                (fourier (M : ℤ) (↑(gridNode N j) : AddCircle (2 * Real.pi)) : ℂ)))
        (gridNode N j) := by
      simpa only [symmetricSampledFourierSum, symmetricDeriv, smul_eq_mul] using h1.fun_add h2
    rw [htot.deriv, nyquist_modes_eq_at_gridNode hN j]
    push_cast
    ring
  · exact fun hreal x => symmetricDeriv_im_eq_zero u hreal x

end WantedExt.Analysis.SpectralInterpolationWanted
