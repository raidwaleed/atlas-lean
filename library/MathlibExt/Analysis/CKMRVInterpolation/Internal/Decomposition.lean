/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CKMRVInterpolation.Internal.CuspData
import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.Analysis.CKMRVInterpolation.Internal.CuspCorrection
import MathlibExt.Analysis.CKMRVInterpolation.Internal.FourierSeries
import MathlibExt.Analysis.CKMRVInterpolation.Internal.Uniqueness

/-!
# Decomposition of functions of moderate growth

Let `(k, n₀)` be `(4, 1)` or `(12, 2)`. Every holomorphic function of moderate growth on the upper
half-plane is, in exactly one way, a combination with polynomially bounded coefficients of the
functions `qⁿ`, `z qⁿ`, `n ≥ n₀`, and of their transforms of weight `k` under the inversion. The
bounds are uniform in families of uniformly moderate growth.
-/

open UpperHalfPlane ModularGroup Filter Topology
open scoped Real

namespace MathlibExt.Analysis.CKMRVInterpolation.Internal

@[expose] public section

-- For `4 ∣ k`, these are the values at the radius `√(2n)` of the Gaussian `exp(π i z |x|²)` in
-- dimension `2 k` and of its Fourier transform, and the radial derivatives there of both
-- (`samp_gsum`).
noncomputable def gs (k : ℕ) {n₀ : ℕ} (z : ℍ) (j : Set.Ici n₀ × Fin 4) : ℂ :=
  ![qq z ^ (j.1 : ℕ), ((z : ℂ) ^ k)⁻¹ * qq (S • z) ^ (j.1 : ℕ),
    2 * π * Complex.I * √(2 * (j.1 : ℕ)) * z * qq z ^ (j.1 : ℕ),
    ((z : ℂ) ^ k)⁻¹ * (2 * π * Complex.I * √(2 * (j.1 : ℕ)) * (S • z : ℍ) *
      qq (S • z) ^ (j.1 : ℕ))] j.2

end

section Index

variable {n₀ : ℕ}

-- A sum over the index set is the sum of four sums over the natural numbers.
private lemma hasSum_index {f : Set.Ici n₀ × Fin 4 → ℂ} {g : Fin 4 → ℕ → ℂ} {s : Fin 4 → ℂ}
    (hg : ∀ i, ∀ n < n₀, g i n = 0) (hf : ∀ i (n : Set.Ici n₀), f (n, i) = g i n)
    (h : ∀ i, HasSum (g i) (s i)) : HasSum f (∑ i, s i) := by
  have h1 : ∀ i, HasSum (fun j : Set.Ici n₀ × Fin 4 ↦ if j.2 = i then g i j.1 else 0) (s i) := by
    intro i
    have hinj : Function.Injective fun n : Set.Ici n₀ ↦ (n, i) :=
      fun a b hab ↦ congrArg Prod.fst hab
    rw [← hinj.hasSum_iff]
    · have h2 : ((fun j : Set.Ici n₀ × Fin 4 ↦ if j.2 = i then g i j.1 else 0) ∘
          fun n : Set.Ici n₀ ↦ (n, i)) = g i ∘ ((↑) : Set.Ici n₀ → ℕ) := by
        funext n; simp
      rw [h2, Subtype.val_injective.hasSum_iff]
      · exact h i
      · intro n hn
        exact hg i n (by simpa using hn)
    · intro j hj
      have : j.2 ≠ i := fun h2 ↦ hj ⟨j.1, by rw [← h2]⟩
      simp [this]
  have h2 := hasSum_sum (s := Finset.univ) fun i _ ↦ h1 i
  refine h2.congr_fun fun j ↦ ?_
  rw [Finset.sum_ite_eq Finset.univ j.2 fun i ↦ g i j.1]
  simp [← hf]

end Index

public section

/-! ### Existence -/

private lemma one_le_norm_sqrt {k n₀ : ℕ} (hk : IsPair k n₀) (n : Set.Ici n₀) :
    1 ≤ ‖(2 * π * Complex.I * √(2 * (n : ℕ)) : ℂ)‖ := by
  have h1 : 1 ≤ n₀ := by rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have h2 : (n₀ : ℕ) ≤ n := n.2
  have h3 : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast h1.trans h2
  have h4 : 1 ≤ √(2 * (n : ℕ)) := Real.one_le_sqrt.mpr (by linarith)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [Real.pi_gt_three]

-- Let `(k, n₀)` be `(4, 1)` or `(12, 2)`. The functions of a moderate family of holomorphic
-- functions are series in the functions `gs k z j`, with coefficients bounded by one polynomial for
-- the whole family.
theorem exists_interpolation {ι : Type*} {k n₀ : ℕ} (hk : IsPair k n₀) {G : ι → ℍ → ℂ}
    (hh : ∀ i, Hol (G i)) (hG : UMod G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∃ a : ι → Set.Ici n₀ × Fin 4 → ℂ,
      (∀ i j, ‖a i j‖ ≤ C * ((j.1 : ℕ) + 1) ^ m) ∧
      ∀ i z, HasSum (fun j ↦ a i j * gs k z j) (G i z) := by
  have hke := hk.even
  -- the right-hand sides of the functional equations
  set g : ℂ → ι → ℍ → ℂ := fun ε i z ↦ ((z : ℂ) ^ k)⁻¹ * G i (S • z) + ε * G i z with hg
  have hgh : ∀ ε i, Hol (g ε i) := fun ε i ↦
    ((Hol.inv_coe_pow k).mul (hh i).comp_S).add ((hh i).const_mul ε)
  have hgU : ∀ ε, UMod (g ε) := fun ε ↦
    ((UMod.inv_coe_pow k).mul hG.comp_S).add (hG.const_mul ε)
  have hgc : ∀ ε : ℂ, ε ^ 2 = 1 → ∀ i, Compat k ε (g ε i) := by
    intro ε hε i z
    have hz : (z : ℂ) ^ k ≠ 0 := pow_ne_zero k (ne_zero z)
    simp only [hg]
    rw [S_smul_S_smul, coe_pow_S hke, inv_inv]
    field_simp
    linear_combination -((z : ℂ) ^ k * G i z) * hε
  obtain ⟨F₁, h₁h, h₁U, h₁s, h₁v⟩ := exists_moderate_solution hk (ε := 1) (by norm_num)
    (hgh 1) (hgc 1 (by norm_num)) (hgU 1)
  obtain ⟨F₂, h₂h, h₂U, h₂s, h₂v⟩ := exists_moderate_solution hk (ε := -1) (by norm_num)
    (hgh (-1)) (hgc (-1) (by norm_num)) (hgU (-1))
  set φ : ι → ℍ → ℂ := fun i z ↦ 1 / 2 * (F₁ i z + F₂ i z) with hφ
  set ψ : ι → ℍ → ℂ := fun i z ↦ 1 / 2 * (F₁ i z - F₂ i z) with hψ
  have hφh : ∀ i, Hol (φ i) := fun i ↦ ((h₁h i).add (h₂h i)).const_mul _
  have hψh : ∀ i, Hol (ψ i) := fun i ↦ ((h₁h i).sub (h₂h i)).const_mul _
  have hφU : UMod φ := (h₁U.add h₂U).const_mul _
  have hψU : UMod ψ := (h₁U.sub h₂U).const_mul _
  have hφs : ∀ i z, φ i (T • T • z) - 2 * φ i (T • z) + φ i z = 0 := fun i z ↦ by
    simp only [hφ]; linear_combination 1 / 2 * (h₁s i z).shift + 1 / 2 * (h₂s i z).shift
  have hψs : ∀ i z, ψ i (T • T • z) - 2 * ψ i (T • z) + ψ i z = 0 := fun i z ↦ by
    simp only [hψ]; linear_combination 1 / 2 * (h₁s i z).shift - 1 / 2 * (h₂s i z).shift
  have hrec : ∀ i z, G i z = φ i z + ((z : ℂ) ^ k)⁻¹ * ψ i (S • z) := by
    intro i z
    have hz : (z : ℂ) ^ k ≠ 0 := pow_ne_zero k (ne_zero z)
    simp only [hφ, hψ]
    rw [(h₁s i z).inv, (h₂s i z).inv]
    simp only [hg]
    field_simp
    ring
  -- vanishing of the first coefficients
  have p₁ : ∀ i, PerHol (gr (F₁ i)) ∧ PerHol (ct (F₁ i)) := fun i ↦
    ⟨h₁U.gr.perHol (fun i ↦ (h₁h i).gr) (fun i ↦ gr_T_smul fun z ↦ (h₁s i z).shift) i,
      h₁U.ct.perHol (fun i ↦ (h₁h i).ct) (fun i ↦ ct_T_smul fun z ↦ (h₁s i z).shift) i⟩
  have p₂ : ∀ i, PerHol (gr (F₂ i)) ∧ PerHol (ct (F₂ i)) := fun i ↦
    ⟨h₂U.gr.perHol (fun i ↦ (h₂h i).gr) (fun i ↦ gr_T_smul fun z ↦ (h₂s i z).shift) i,
      h₂U.ct.perHol (fun i ↦ (h₂h i).ct) (fun i ↦ ct_T_smul fun z ↦ (h₂s i z).shift) i⟩
  have hφv : ∀ i, ∀ n < n₀, qc n (gr (φ i)) = 0 ∧ qc n (ct (φ i)) = 0 := by
    intro i n hn
    obtain ⟨e1, e2⟩ := h₁v i n hn
    obtain ⟨e3, e4⟩ := h₂v i n hn
    simp only [hφ, gr_const_mul, ct_const_mul, gr_add, ct_add]
    rw [((p₁ i).1.add (p₂ i).1).qc_const_mul, ((p₁ i).2.add (p₂ i).2).qc_const_mul,
      (p₁ i).1.qc_add (p₂ i).1, (p₁ i).2.qc_add (p₂ i).2, e1, e2, e3, e4]
    simp
  have hψv : ∀ i, ∀ n < n₀, qc n (gr (ψ i)) = 0 ∧ qc n (ct (ψ i)) = 0 := by
    intro i n hn
    obtain ⟨e1, e2⟩ := h₁v i n hn
    obtain ⟨e3, e4⟩ := h₂v i n hn
    simp only [hψ, gr_const_mul, ct_const_mul, gr_sub, ct_sub]
    rw [((p₁ i).1.sub (p₂ i).1).qc_const_mul, ((p₁ i).2.sub (p₂ i).2).qc_const_mul,
      (p₁ i).1.qc_sub (p₂ i).1, (p₁ i).2.qc_sub (p₂ i).2, e1, e2, e3, e4]
    simp
  -- the bounds of the coefficients
  have q₁ : ∀ i z, gr (φ i) (T • z) = gr (φ i) z := fun i ↦ gr_T_smul (hφs i)
  have q₂ : ∀ i z, ct (φ i) (T • z) = ct (φ i) z := fun i ↦ ct_T_smul (hφs i)
  have q₃ : ∀ i z, gr (ψ i) (T • z) = gr (ψ i) z := fun i ↦ gr_T_smul (hψs i)
  have q₄ : ∀ i z, ct (ψ i) (T • z) = ct (ψ i) z := fun i ↦ ct_T_smul (hψs i)
  obtain ⟨C₁, hC₁, m₁, hb₁⟩ := hφU.gr.exists_qc_bound (fun i ↦ (hφh i).gr) q₁
  obtain ⟨C₂, hC₂, m₂, hb₂⟩ := hφU.ct.exists_qc_bound (fun i ↦ (hφh i).ct) q₂
  obtain ⟨C₃, hC₃, m₃, hb₃⟩ := hψU.gr.exists_qc_bound (fun i ↦ (hψh i).gr) q₃
  obtain ⟨C₄, hC₄, m₄, hb₄⟩ := hψU.ct.exists_qc_bound (fun i ↦ (hψh i).ct) q₄
  have r₁ := fun i ↦ hφU.gr.perHol (fun i ↦ (hφh i).gr) q₁ i
  have r₂ := fun i ↦ hφU.ct.perHol (fun i ↦ (hφh i).ct) q₂ i
  have r₃ := fun i ↦ hψU.gr.perHol (fun i ↦ (hψh i).gr) q₃ i
  have r₄ := fun i ↦ hψU.ct.perHol (fun i ↦ (hψh i).ct) q₄ i
  set κ : Set.Ici n₀ → ℂ := fun n ↦ 2 * π * Complex.I * √(2 * (n : ℕ)) with hκ
  refine ⟨C₁ + C₂ + C₃ + C₄, by positivity, m₁ + m₂ + m₃ + m₄, fun i j ↦
    ![qc j.1 (ct (φ i)), qc j.1 (ct (ψ i)), qc j.1 (gr (φ i)) / κ j.1,
      qc j.1 (gr (ψ i)) / κ j.1] j.2, ?_, fun i z ↦ ?_⟩
  · have hmono : ∀ (n : ℕ) {C : ℝ} {m : ℕ}, 0 ≤ C → C ≤ C₁ + C₂ + C₃ + C₄ →
        m ≤ m₁ + m₂ + m₃ + m₄ → C * ((n : ℝ) + 1) ^ m ≤
          (C₁ + C₂ + C₃ + C₄) * ((n : ℝ) + 1) ^ (m₁ + m₂ + m₃ + m₄) := by
      intro n C m h0 h1 h2
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by have : (0 : ℝ) ≤ n := by positivity
                                         linarith
      gcongr
    have hdiv : ∀ (n : Set.Ici n₀) (c : ℂ), ‖c / κ n‖ ≤ ‖c‖ := fun n c ↦ by
      rw [norm_div]; exact div_le_self (norm_nonneg c) (one_le_norm_sqrt hk n)
    rintro i ⟨n, l⟩
    fin_cases l
    · exact (hb₂ i n).trans (hmono n hC₂ (by linarith) (by omega))
    · exact (hb₄ i n).trans (hmono n hC₄ (by linarith) (by omega))
    · exact ((hdiv n _).trans (hb₁ i n)).trans (hmono n hC₁ (by linarith) (by omega))
    · exact ((hdiv n _).trans (hb₃ i n)).trans (hmono n hC₃ (by linarith) (by omega))
  · have h1 := hasSum_index (n₀ := n₀)
      (f := fun j ↦ ![qc j.1 (ct (φ i)), qc j.1 (ct (ψ i)), qc j.1 (gr (φ i)) / κ j.1,
        qc j.1 (gr (ψ i)) / κ j.1] j.2 * gs k z j)
      (g := ![fun n ↦ qc n (ct (φ i)) * qq z ^ n,
        fun n ↦ ((z : ℂ) ^ k)⁻¹ * (qc n (ct (ψ i)) * qq (S • z) ^ n),
        fun n ↦ z * (qc n (gr (φ i)) * qq z ^ n),
        fun n ↦ ((z : ℂ) ^ k)⁻¹ * ((S • z : ℍ) * (qc n (gr (ψ i)) * qq (S • z) ^ n))])
      (s := ![ct (φ i) z, ((z : ℂ) ^ k)⁻¹ * ct (ψ i) (S • z), z * gr (φ i) z,
        ((z : ℂ) ^ k)⁻¹ * ((S • z : ℍ) * gr (ψ i) (S • z))]) ?_ ?_ ?_
    · have h2 : ∑ l, ![ct (φ i) z, ((z : ℂ) ^ k)⁻¹ * ct (ψ i) (S • z), z * gr (φ i) z,
          ((z : ℂ) ^ k)⁻¹ * ((S • z : ℍ) * gr (ψ i) (S • z))] l = G i z := by
        rw [Fin.sum_univ_four, hrec, eq_ct_add (φ i) z, eq_ct_add (ψ i) (S • z)]
        simp only [Matrix.cons_val]
        ring
      rw [← h2]; exact h1
    · intro l n hn
      obtain ⟨e1, e2⟩ := hφv i n hn
      obtain ⟨e3, e4⟩ := hψv i n hn
      fin_cases l <;> simp [-ModularFormClass.qCoeff_eq, e1, e2, e3, e4]
    · intro l n
      have h2 : κ n ≠ 0 := norm_pos_iff.mp (one_pos.trans_le (one_le_norm_sqrt hk n))
      have h3 : (2 * π * Complex.I * √(2 * (n : ℕ)) : ℂ) = κ n := rfl
      fin_cases l
      · simp [gs]
      · simp only [gs, Fin.mk_one, Matrix.cons_val]; ring
      · simp only [gs, Fin.reduceFinMk, Matrix.cons_val, h3]; field_simp
      · simp only [gs, Fin.reduceFinMk, Matrix.cons_val, h3]; field_simp
    · intro l
      fin_cases l
      · exact (r₂ i).hasSum z
      · exact ((r₄ i).hasSum (S • z)).mul_left _
      · exact ((r₁ i).hasSum z).mul_left _
      · exact (((r₃ i).hasSum (S • z)).mul_left _).mul_left _

/-! ### Uniqueness -/

-- Let `(k, n₀)` be `(4, 1)` or `(12, 2)`. A series in the functions `gs k z j` with polynomially
-- bounded coefficients which vanishes for all `z` has only zero coefficients.
theorem eq_zero_of_interpolation {k n₀ : ℕ} (hk : IsPair k n₀) {a : Set.Ici n₀ × Fin 4 → ℂ}
    {C : ℝ} {m : ℕ} (ha : ∀ j, ‖a j‖ ≤ C * ((j.1 : ℕ) + 1) ^ m)
    (h : ∀ z, HasSum (fun j ↦ a j * gs k z j) 0) : ∀ j, a j = 0 := by
  have hke := hk.even
  set κ : ℕ → ℂ := fun n ↦ 2 * π * Complex.I * √(2 * (n : ℕ)) with hκ
  set w : Fin 4 → ℕ → ℂ := ![fun _ ↦ 1, fun _ ↦ 1, κ, κ] with hw
  have hwb : ∀ i n, ‖w i n‖ ≤ 20 * ((n : ℝ) + 1) := by
    have h1 : ∀ n : ℕ, ‖(1 : ℂ)‖ ≤ 20 * ((n : ℝ) + 1) := fun n ↦ by
      rw [norm_one]; have : (0 : ℝ) ≤ n := by positivity
      linarith
    have h2 : ∀ n : ℕ, ‖κ n‖ ≤ 20 * ((n : ℝ) + 1) := by
      intro n
      have h3 : √(2 * (n : ℕ)) ≤ 2 * (n : ℝ) + 1 := by
        rw [Real.sqrt_le_left (by positivity)]
        have : (0 : ℝ) ≤ n := by positivity
        nlinarith
      simp only [hκ]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h4 := Real.pi_lt_four
      have h5 : (0 : ℝ) ≤ n := by positivity
      calc 2 * π * √(2 * (n : ℕ)) ≤ 2 * 4 * (2 * (n : ℝ) + 1) := by gcongr
        _ ≤ _ := by linarith
    intro i n
    fin_cases i
    · exact h1 n
    · exact h1 n
    · exact h2 n
    · exact h2 n
  -- the coefficients of the four series
  set b : Fin 4 → ℕ → ℂ := fun i n ↦ if hn : n₀ ≤ n then a (⟨n, hn⟩, i) * w i n else 0 with hb
  have hbb : ∀ i, PolyBdd (b i) := by
    intro i
    refine ⟨|C| * 20, m + 1, fun n ↦ ?_⟩
    simp only [hb]
    split_ifs with hn
    · rw [norm_mul]
      calc _ ≤ (|C| * ((n : ℝ) + 1) ^ m) * (20 * ((n : ℝ) + 1)) := by
            gcongr
            · refine (ha (⟨n, hn⟩, i)).trans ?_
              gcongr
              exact le_abs_self C
            · exact hwb i n
        _ = _ := by ring
    · rw [norm_zero]; positivity
  have hb0 : ∀ i, ∀ n < n₀, b i n = 0 := fun i n hn ↦ by
    simp only [hb]; rw [dite_eq_right_iff]; intro h1; omega
  set φ : ℍ → ℂ := fun z ↦ qser (b 0) z + z * qser (b 2) z with hφ
  set ψ : ℍ → ℂ := fun z ↦ qser (b 1) z + z * qser (b 3) z with hψ
  have hrel : ∀ z : ℍ, φ z + ((z : ℂ) ^ k)⁻¹ * ψ (S • z) = 0 := by
    intro z
    have h1 := hasSum_index (n₀ := n₀) (f := fun j ↦ a j * gs k z j)
      (g := ![fun n ↦ b 0 n * qq z ^ n,
        fun n ↦ ((z : ℂ) ^ k)⁻¹ * (b 1 n * qq (S • z) ^ n),
        fun n ↦ z * (b 2 n * qq z ^ n),
        fun n ↦ ((z : ℂ) ^ k)⁻¹ * ((S • z : ℍ) * (b 3 n * qq (S • z) ^ n))])
      (s := ![qser (b 0) z, ((z : ℂ) ^ k)⁻¹ * qser (b 1) (S • z), z * qser (b 2) z,
        ((z : ℂ) ^ k)⁻¹ * ((S • z : ℍ) * qser (b 3) (S • z))]) ?_ ?_ ?_
    · have h2 := h1.unique (h z)
      rw [Fin.sum_univ_four] at h2
      simp only [Matrix.cons_val] at h2
      simp only [hφ, hψ]
      linear_combination h2
    · intro l n hn
      fin_cases l <;> simp [hb0 _ n hn]
    · rintro l ⟨n, hn⟩
      have h3 : n₀ ≤ n := hn
      have h4 : ∀ i, b i n = a (⟨n, hn⟩, i) * w i n := fun i ↦ by
        simp only [hb]; rw [dite_eq_left h3]
      fin_cases l
      · simp [gs, h4, hw]
      · simp only [gs, Fin.mk_one, Matrix.cons_val, h4, hw]; ring
      · simp only [gs, Fin.reduceFinMk, Matrix.cons_val, h4, hw, hκ]; ring
      · simp only [gs, Fin.reduceFinMk, Matrix.cons_val, h4, hw, hκ]; ring
    · intro l
      fin_cases l
      · exact (hbb 0).hasSum z
      · exact ((hbb 1).hasSum (S • z)).mul_left _
      · exact ((hbb 2).hasSum z).mul_left _
      · exact (((hbb 3).hasSum (S • z)).mul_left _).mul_left _
  have hψS : ∀ z : ℍ, ψ (S • z) = -((z : ℂ) ^ k * φ z) := by
    intro z
    have hz : (z : ℂ) ^ k ≠ 0 := pow_ne_zero k (ne_zero z)
    have h1 := hrel z
    field_simp at h1
    linear_combination h1
  have hφS : ∀ z : ℍ, φ (S • z) = -((z : ℂ) ^ k * ψ z) := by
    intro z
    have hz : (z : ℂ) ^ k ≠ 0 := pow_ne_zero k (ne_zero z)
    have h1 := hrel (S • z)
    rw [S_smul_S_smul, coe_pow_S hke, inv_inv] at h1
    linear_combination h1
  -- decay at the cusp
  have hdec : ∀ i, ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      ‖qser (b i) z‖ ≤ D * Real.exp (-2 * π * n₀ * z.im) := by
    intro i
    obtain ⟨D, hD, h1⟩ := (hbb i).umod.exists_exp_decay (fun _ ↦ (hbb i).hol)
      (fun _ ↦ PolyBdd.qser_T (b i)) (p := n₀) fun _ n hn ↦ by rw [(hbb i).qc_qser, hb0 i n hn]
    exact ⟨D, hD, fun z hz ↦ h1 () z hz⟩
  choose D hD hDb using hdec
  have key : ∀ ε : ℂ, ε ^ 2 = 1 → ∀ z, φ z + ε * ψ z = 0 := by
    intro ε hε
    have hε1 : ‖ε‖ = 1 := by
      have h1 : ‖ε‖ ^ 2 = 1 := by rw [← norm_pow, hε, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg ε) two_ne_zero).mp h1
    set F : ℍ → ℂ := fun z ↦ φ z + ε * ψ z with hF
    have hbh := fun i ↦ (hbb i).hol
    have hFh : Hol F := ((hbh 0).add (Hol.id.mul (hbh 2))).add
      (((hbh 1).add (Hol.id.mul (hbh 3))).const_mul ε)
    have hbU := fun i ↦ (hbb i).umod
    have hFU : UMod fun _ : Unit ↦ F := ((hbU 0).add (UMod.id.mul (hbU 2))).add
      (((hbU 1).add (UMod.id.mul (hbU 3))).const_mul ε)
    obtain ⟨C₃, hC₃, m₃, h₃⟩ := ((UMod.inv_coe_pow k).mul hFU.comp_T.comp_S).exists_nonneg
    set E := D 0 + D 1 + D 2 + D 3 with hE
    have hE0 : 0 ≤ E := by have := hD 0; have := hD 1; have := hD 2; have := hD 3; positivity
    refine eq_zero_of_decay hk hε hFh (fun z ↦ ⟨?_, ?_⟩) (A := 2 * E + C₃) (m := m₃ + 1)
      fun z hz ↦ ?_
    · simp only [hφ, hψ, PolyBdd.qser_T, coe_T_smul]; ring
    · rw [hφS, hψS]
      linear_combination ((z : ℂ) ^ k * ψ z) * hε
    · set e := Real.exp (-2 * π * n₀ * z.im) with he
      have he0 : 0 < e := Real.exp_pos _
      have hs1 := one_le_size z
      have hz2 : 1 / 2 ≤ z.im := by linarith
      have d0 := hDb 0 z hz2
      have d1 := hDb 1 z hz2
      have d2 := hDb 2 z hz2
      have d3 := hDb 3 z hz2
      have hgen : ∀ x : ℂ, ‖x‖ ≤ 2 * size z → ‖(qser (b 0) z + x * qser (b 2) z) +
          ε * (qser (b 1) z + x * qser (b 3) z)‖ ≤ (2 * E + C₃) * size z ^ (m₃ + 1) * e := by
        intro x hx
        have hx0 := norm_nonneg x
        calc _ ≤ (‖qser (b 0) z‖ + ‖x‖ * ‖qser (b 2) z‖) +
              (‖qser (b 1) z‖ + ‖x‖ * ‖qser (b 3) z‖) := by
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · exact (norm_add_le _ _).trans (by rw [norm_mul])
              · rw [norm_mul, hε1, one_mul]
                exact (norm_add_le _ _).trans (by rw [norm_mul])
          _ ≤ (D 0 * e + 2 * size z * (D 2 * e)) + (D 1 * e + 2 * size z * (D 3 * e)) := by gcongr
          _ ≤ 2 * E * size z * e := by
              have t0 : D 0 * e ≤ 2 * size z * (D 0 * e) :=
                le_mul_of_one_le_left (mul_nonneg (hD 0) he0.le) (by linarith)
              have t1 : D 1 * e ≤ 2 * size z * (D 1 * e) :=
                le_mul_of_one_le_left (mul_nonneg (hD 1) he0.le) (by linarith)
              rw [hE]; linarith
          _ ≤ 2 * E * size z ^ (m₃ + 1) * e := by
              have : size z ≤ size z ^ (m₃ + 1) := le_self_pow₀ hs1 (by omega)
              gcongr
          _ ≤ _ := by
              have := pow_nonneg (size_nonneg z) (m₃ + 1)
              gcongr
              linarith
      refine ⟨hgen z ((norm_le_size z).trans (by linarith)), ?_, fun _ ↦ ?_⟩
      · have h1 := hgen (z + 1) (by
          refine (norm_add_le _ _).trans ?_
          rw [norm_one]; linarith [norm_le_size z])
        simpa only [hF, hφ, hψ, PolyBdd.qser_T, coe_T_smul] using h1
      · refine (h₃ () z).trans ?_
        have : size z ^ m₃ ≤ size z ^ (m₃ + 1) := size_pow_le_size_pow z (by omega)
        have h5 := pow_nonneg (size_nonneg z) m₃
        gcongr
        linarith
  have hφ0 : ∀ z, φ z = 0 := fun z ↦ by
    linear_combination 1 / 2 * key 1 (by norm_num) z + 1 / 2 * key (-1) (by norm_num) z
  have hψ0 : ∀ z, ψ z = 0 := fun z ↦ by
    linear_combination 1 / 2 * key 1 (by norm_num) z - 1 / 2 * key (-1) (by norm_num) z
  -- all four series vanish
  have hsplit : ∀ {c d : ℕ → ℂ}, (∀ z : ℍ, qser c z + z * qser d z = 0) →
      (∀ z, qser c z = 0) ∧ ∀ z, qser d z = 0 := by
    intro c d h1
    have h2 : ∀ z, qser d z = 0 := fun z ↦ by
      have h3 := h1 (T • z)
      rw [PolyBdd.qser_T, PolyBdd.qser_T, coe_T_smul] at h3
      linear_combination h3 - h1 z
    exact ⟨fun z ↦ by have := h1 z; rwa [h2, mul_zero, add_zero] at this, h2⟩
  have hq : ∀ i z, qser (b i) z = 0 := by
    obtain ⟨h0, h2⟩ := hsplit hφ0
    obtain ⟨h1, h3⟩ := hsplit hψ0
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hzero : ∀ i n, b i n = 0 := by
    intro i n
    have h0 : PolyBdd fun _ ↦ 0 := ⟨0, 0, fun n ↦ by simp⟩
    have h1 : qser (b i) = qser fun _ ↦ 0 := by
      funext z; rw [hq]; simp [qser, MetaMathlibExt.qSeries]
    rw [← (hbb i).qc_qser n, h1, h0.qc_qser]
  rintro ⟨⟨n, hn⟩, i⟩
  have h1 := hzero i n
  have h2 : n₀ ≤ n := hn
  simp only [hb] at h1
  rw [dite_eq_left h2] at h1
  refine (mul_eq_zero.mp h1).resolve_right ?_
  have h3 : κ n ≠ 0 := norm_pos_iff.mp (one_pos.trans_le (one_le_norm_sqrt hk ⟨n, hn⟩))
  fin_cases i
  · exact one_ne_zero
  · exact one_ne_zero
  · exact h3
  · exact h3

end

end MathlibExt.Analysis.CKMRVInterpolation.Internal
