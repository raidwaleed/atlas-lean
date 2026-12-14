/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MatrixPowersDecay
public import MathlibExt.LinearAlgebra.Matrix.SplittingIteration
public import Mathlib.Analysis.Normed.Unbundled.AlgebraNorm
public import Mathlib.Logic.Function.Iterate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Convergence of Stationary Linear Iterations

This file proves `stationary_iteration_convergence` (Saad 2003, Theorem 4.1 & Corollary 4.2;
Demmel 2024, Lecture 12; Li, Chapter 5): for a finite square complex matrix $G$, stationary
iteration $x_{k+1} = G x_k + f$ converges for every $f$ and $x_0$ if and only if
$\rho(G) < 1$ (with unique fixed point $x^* = (I - G)^{-1} f$ and exact error propagation
$x_k - x^* = G^k (x_0 - x^*)$). It also establishes the splitting criterion
$\rho(M^{-1} N) < 1$ for $A = M - N$ and the spectral-radius bound $\rho(G) \le p(G)$ for
every submultiplicative complex matrix norm $p$.
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.Operator Topology

namespace WantedExt.Analysis.StationaryIterationConvergenceWanted

section Helpers

private lemma isUnit_one_sub_det_of_spectralRadius_lt_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ}
    (hρ : spectralRadius ℂ G < 1) : IsUnit (1 - G).det := by
  by_contra hnot
  have hnot_unit : ¬ IsUnit (1 - G) := by
    rwa [Matrix.isUnit_iff_isUnit_det]
  have hmem : (1 : ℂ) ∈ spectrum ℂ G := by
    rw [spectrum.mem_iff]
    simpa [Algebra.algebraMap_eq_smul_one] using hnot_unit
  have hle : (1 : ENNReal) ≤ spectralRadius ℂ G := by
    rw [spectralRadius]
    have hq : (1 : ℂ) ∈ quasispectrum ℂ G := by
      rw [quasispectrum_eq_spectrum_union_zero]
      exact Or.inl hmem
    exact le_iSup₂_of_le (1 : ℂ) hq (by simp)
  exact not_lt_of_ge hle hρ

private lemma iterate_sub_fixedPt
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ)
    {f xstar : ι → ℂ} (hfix : xstar = G.mulVec xstar + f) (x₀ : ι → ℂ) (k : ℕ) :
    (fun x ↦ G.mulVec x + f)^[k] x₀ - xstar = (G ^ k).mulVec (x₀ - xstar) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    conv_lhs => rw [hfix]
    rw [Matrix.mulVec_sub]
    abel

private lemma tendsto_finset_sum_zero {α : Type*} (s : Finset α)
    {f : α → ℕ → ℝ} (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ∑ a ∈ s, f a k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma tendsto_mulVec_zero_of_tendsto_pow_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ}
    (hpow : Tendsto (fun k : ℕ ↦ G ^ k) atTop (𝓝 0)) (v : ι → ℂ) :
    Tendsto (fun k : ℕ ↦ (G ^ k).mulVec v) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun k : ℕ ↦ ‖G ^ k‖) atTop (𝓝 0) := by
    have hentry : ∀ i j : ι, Tendsto (fun k : ℕ ↦ ‖(G ^ k) i j‖) atTop (𝓝 0) := fun i j ↦ by
      have h1 : Tendsto (fun k : ℕ ↦ (G ^ k) i j) atTop (𝓝 0) := by
        have hc : Continuous (fun M : Matrix ι ι ℂ ↦ M i j) := by fun_prop
        simpa [Function.comp_def] using (hc.tendsto 0).comp hpow
      exact tendsto_zero_iff_norm_tendsto_zero.mp h1
    have hrow : ∀ i : ι, Tendsto (fun k : ℕ ↦ ∑ j : ι, ‖(G ^ k) i j‖) atTop (𝓝 0) := fun i ↦
      tendsto_finset_sum_zero Finset.univ (fun j _ ↦ hentry i j)
    refine squeeze_zero (g := fun k : ℕ ↦ ∑ i : ι, ∑ j : ι, ‖(G ^ k) i j‖)
      (fun k ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · rw [Matrix.linfty_opNorm_def]
      calc (↑(Finset.univ.sup fun i : ι ↦ ∑ j : ι, ‖(G ^ k) i j‖₊) : ℝ)
          ≤ ↑(∑ i : ι, ∑ j : ι, ‖(G ^ k) i j‖₊) := by
            exact_mod_cast Finset.sup_le fun i _ ↦
              Finset.single_le_sum (f := fun r ↦ ∑ j : ι, ‖(G ^ k) r j‖₊)
                (fun _ _ ↦ zero_le) (Finset.mem_univ i)
        _ = ∑ i : ι, ∑ j : ι, ‖(G ^ k) i j‖ := by push_cast; rfl
    · exact tendsto_finset_sum_zero Finset.univ (fun i _ ↦ hrow i)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg _)
    (fun k ↦ Matrix.linfty_opNorm_mulVec (G ^ k) v) ?_
  simpa using hnorm.mul_const ‖v‖

private lemma tendsto_pow_zero_of_all_converge
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ)
    (hconv : ∀ (f x₀ : ι → ℂ), ∃ l : ι → ℂ,
      Tendsto (fun k : ℕ ↦ (fun x ↦ G.mulVec x + f)^[k] x₀) atTop (𝓝 l)) :
    Tendsto (fun k : ℕ ↦ G ^ k) atTop (𝓝 0) := by
  have hcont : Continuous (fun x : ι → ℂ ↦ G.mulVec x) := by
    refine continuous_pi fun i ↦ ?_
    change Continuous fun x : ι → ℂ ↦ ∑ j : ι, G i j * x j
    have hsum : ∀ s : Finset ι, Continuous fun x : ι → ℂ ↦ ∑ j ∈ s, G i j * x j := by
      intro s
      induction s using Finset.induction with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | @insert j s hj ih =>
        have hterm : Continuous fun x : ι → ℂ ↦ G i j * x j :=
          continuous_const.mul (continuous_apply j)
        have hadd : Continuous fun x : ι → ℂ ↦ G i j * x j + ∑ k ∈ s, G i k * x k :=
          hterm.add ih
        simpa only [Finset.sum_insert hj] using hadd
    exact hsum Finset.univ
  have hsurj : Function.Surjective (Matrix.mulVecLin (1 - G)) := by
    intro f
    obtain ⟨l, hl⟩ := hconv f 0
    have hl1 : Tendsto (fun k : ℕ ↦ G.mulVec ((fun x ↦ G.mulVec x + f)^[k] 0) + f)
        atTop (𝓝 (G.mulVec l + f)) :=
      (hcont.tendsto l |>.comp hl).add tendsto_const_nhds
    have hl2 : Tendsto (fun k : ℕ ↦ G.mulVec ((fun x ↦ G.mulVec x + f)^[k] 0) + f)
        atTop (𝓝 l) := by
      have hshift := (tendsto_add_atTop_iff_nat 1).mpr hl
      simpa only [Function.iterate_succ_apply'] using hshift
    have hfix : G.mulVec l + f = l := tendsto_nhds_unique hl1 hl2
    refine ⟨l, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
    exact sub_eq_of_eq_add' hfix.symm
  have hinj : Function.Injective (Matrix.mulVecLin (1 - G)) :=
    LinearMap.injective_iff_surjective.mpr hsurj
  have hcol : ∀ j : ι, Tendsto (fun k : ℕ ↦ (G ^ k).mulVec (Pi.single j 1)) atTop (𝓝 0) := by
    intro j
    obtain ⟨l, hl⟩ := hconv 0 (Pi.single j 1)
    have hiter : ∀ k : ℕ, (fun x ↦ G.mulVec x + 0)^[k] (Pi.single j 1) =
        (G ^ k).mulVec (Pi.single j 1) := by
      intro k
      induction k with
      | zero => simp only [Function.iterate_zero_apply, pow_zero, Matrix.one_mulVec]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, add_zero, pow_succ', ← Matrix.mulVec_mulVec]
    simp only [hiter] at hl
    have hl1 : Tendsto (fun k : ℕ ↦ G.mulVec ((G ^ k).mulVec (Pi.single j 1)))
        atTop (𝓝 (G.mulVec l)) := hcont.tendsto l |>.comp hl
    have hl2 : Tendsto (fun k : ℕ ↦ G.mulVec ((G ^ k).mulVec (Pi.single j 1))) atTop (𝓝 l) := by
      have hshift := (tendsto_add_atTop_iff_nat 1).mpr hl
      simpa only [pow_succ', ← Matrix.mulVec_mulVec] using hshift
    have hGl : G.mulVec l = l := tendsto_nhds_unique hl1 hl2
    have hl0 : l = 0 := by
      apply hinj
      simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, hGl, sub_self,
        map_zero]
    rwa [hl0] at hl
  have hentry : ∀ i j : ι, Tendsto (fun k : ℕ ↦ (G ^ k) i j) atTop (𝓝 0) := by
    intro i j
    have hi := (continuous_apply i).tendsto 0 |>.comp (hcol j)
    have hmul : ∀ k : ℕ, ((G ^ k).mulVec (Pi.single j 1)) i = (G ^ k) i j := by
      intro k
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    simpa only [Function.comp_def, hmul, Pi.zero_apply] using hi
  have hpi : Tendsto (fun k : ℕ ↦ (fun i j : ι ↦ (G ^ k) i j)) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    exact hentry i j
  have hof : Continuous (Matrix.of : (ι → ι → ℂ) → Matrix ι ι ℂ) := by fun_prop
  exact ((hof.tendsto 0).comp hpi).congr fun k ↦ by ext i j; rfl

private lemma spectralRadius_le_algebraNorm
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ)
    (p : AlgebraNorm ℂ (Matrix ι ι ℂ)) :
    spectralRadius ℂ G ≤ ENNReal.ofReal (p G) := by
  rw [spectralRadius]
  refine iSup₂_le fun μ hμ ↦ ?_
  by_cases hμ0 : μ = 0
  · subst hμ0; simp
  have hspec : μ ∈ spectrum ℂ G := by
    rw [quasispectrum_eq_spectrum_union_zero] at hμ
    exact hμ.resolve_right hμ0
  have hnot_unit : ¬ IsUnit (μ • (1 : Matrix ι ι ℂ) - G) := by
    rw [spectrum.mem_iff] at hspec
    simpa [Algebra.algebraMap_eq_smul_one] using hspec
  have hdet : (μ • (1 : Matrix ι ι ℂ) - G).det = 0 := by
    by_contra hne
    exact hnot_unit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hGv : G.mulVec v = μ • v := by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq
    exact hv_eq.symm
  let V : Matrix ι ι ℂ := Matrix.of fun i _ ↦ v i
  have hV_ne : V ≠ 0 := by
    intro h0
    apply hv_ne
    ext i
    have := congrFun (congrFun h0 i) i
    simpa [V] using this
  have hGV : G * V = μ • V := by
    ext i j
    have hi := congrFun hGv i
    simpa [V, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi
  have hpV : 0 < p V := (map_pos_of_ne_zero p hV_ne)
  have hle : ‖μ‖ * p V ≤ p G * p V := by
    calc ‖μ‖ * p V = p (μ • V) := (map_smul_eq_mul p μ V).symm
      _ = p (G * V) := by rw [hGV]
      _ ≤ p G * p V := map_mul_le_mul p G V
  have hμ_le : ‖μ‖ ≤ p G := le_of_mul_le_mul_right hle hpV
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  exact ENNReal.ofReal_le_ofReal hμ_le

end Helpers

/-- **Convergence of stationary iterations.** Let $G$ be a finite square complex matrix.
If its spectral radius is less than one, then $I-G$ is invertible. For every vector $f$,
the map $x\mapsto Gx+f$ has a unique fixed point $x^*$. For every initial vector $x_0$,
its iterates converge to $x^*$, and $x_k-x^*=G^k(x_0-x^*)$ for every natural number $k$.
Conversely, if the iterates converge for every $f$ and $x_0$, the spectral radius is less than one.

For a splitting $A=M-N$ with $M$ invertible, the iteration converges for every right-hand side
and initial vector if and only if the spectral radius of $M^{-1}N$ is less than one.
For any submultiplicative complex matrix norm $p$, the spectral radius of $G$ is at most $p(G)$;
thus $p(G)<1$ for some such norm suffices. Limits use the usual finite-dimensional topology.
The matrix index set may be empty.

Source: Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003,
§4.2.1, equation (4.30), Theorem 4.1 and Corollary 4.2.
<https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>

Source: J. W. Demmel, *Math 221: Applied Numerical Linear Algebra*, Berkeley, Fall 2024,
Lecture 12, *Splitting Methods*, 12 November 2024, splitting criterion and operator-norm lemmas.
<https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_12.txt>

Source: Chi-Kwong Li, *Math 408: Advanced Linear Algebra*, Chapter 5, “Norms on matrices”,
spectral-radius theorem (a), for all submultiplicative matrix norms.
<https://www.math.wm.edu/~ckli/Courses/408/408note-5.pdf> -/
theorem stationary_iteration_convergence
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) :
    (spectralRadius ℂ G < 1 →
      IsUnit (1 - G).det ∧
      ∀ f : ι → ℂ, ∃ xstar : ι → ℂ,
        (xstar = G.mulVec xstar + f ∧
          ∀ y : ι → ℂ, y = G.mulVec y + f → y = xstar) ∧
        ∀ x₀ : ι → ℂ,
          Tendsto (fun k : ℕ ↦ (fun x ↦ G.mulVec x + f)^[k] x₀)
            atTop (𝓝 xstar) ∧
          ∀ k : ℕ, (fun x ↦ G.mulVec x + f)^[k] x₀ - xstar =
            (G ^ k).mulVec (x₀ - xstar)) ∧
    ((∀ (f x₀ : ι → ℂ), ∃ l : ι → ℂ,
        Tendsto (fun k : ℕ ↦ (fun x ↦ G.mulVec x + f)^[k] x₀) atTop (𝓝 l)) →
      spectralRadius ℂ G < 1) ∧
    (∀ (A : Matrix ι ι ℂ) (s : Matrix.Splitting A),
      (∀ (b x₀ : ι → ℂ), ∃ l : ι → ℂ,
        Tendsto (fun k : ℕ ↦ (s.step b)^[k] x₀) atTop (𝓝 l)) ↔
      spectralRadius ℂ s.iterationMatrix < 1) ∧
    (∀ p : AlgebraNorm ℂ (Matrix ι ι ℂ),
      spectralRadius ℂ G ≤ ENNReal.ofReal (p G)) ∧
    ((∃ p : AlgebraNorm ℂ (Matrix ι ι ℂ), p G < 1) → spectralRadius ℂ G < 1) := by
  have hfwd : ∀ (H : Matrix ι ι ℂ), spectralRadius ℂ H < 1 →
      IsUnit (1 - H).det ∧
      ∀ f : ι → ℂ, ∃ xstar : ι → ℂ,
        (xstar = H.mulVec xstar + f ∧
          ∀ y : ι → ℂ, y = H.mulVec y + f → y = xstar) ∧
        ∀ x₀ : ι → ℂ,
          Tendsto (fun k : ℕ ↦ (fun x ↦ H.mulVec x + f)^[k] x₀)
            atTop (𝓝 xstar) ∧
          ∀ k : ℕ, (fun x ↦ H.mulVec x + f)^[k] x₀ - xstar =
            (H ^ k).mulVec (x₀ - xstar) := by
    intro H hρ
    have hdet : IsUnit (1 - H).det := isUnit_one_sub_det_of_spectralRadius_lt_one hρ
    have hpow : Tendsto (fun k : ℕ ↦ H ^ k) atTop (𝓝 0) :=
      (Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one H).mpr hρ
    refine ⟨hdet, fun f ↦ ?_⟩
    refine ⟨(1 - H)⁻¹.mulVec f, ⟨?_, ?_⟩, fun x₀ ↦ ?_⟩
    · have h1 : (1 - H).mulVec ((1 - H)⁻¹.mulVec f) = f := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (1 - H) hdet, Matrix.one_mulVec]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
      exact eq_add_of_sub_eq' h1
    · intro y hy
      have h1 : (1 - H).mulVec y = f := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        exact sub_eq_of_eq_add' hy
      calc y = (1 : Matrix ι ι ℂ).mulVec y := (Matrix.one_mulVec y).symm
        _ = ((1 - H)⁻¹ * (1 - H)).mulVec y := by rw [Matrix.nonsing_inv_mul (1 - H) hdet]
        _ = (1 - H)⁻¹.mulVec f := by rw [← Matrix.mulVec_mulVec, h1]
    · have hfix : (1 - H)⁻¹.mulVec f = H.mulVec ((1 - H)⁻¹.mulVec f) + f := by
        have h1 : (1 - H).mulVec ((1 - H)⁻¹.mulVec f) = f := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (1 - H) hdet, Matrix.one_mulVec]
        rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
        exact eq_add_of_sub_eq' h1
      have herr := iterate_sub_fixedPt H hfix x₀
      refine ⟨?_, herr⟩
      have h0 := tendsto_mulVec_zero_of_tendsto_pow_zero hpow (x₀ - (1 - H)⁻¹.mulVec f)
      have hsub : Tendsto (fun k ↦ (fun x ↦ H.mulVec x + f)^[k] x₀ - (1 - H)⁻¹.mulVec f)
          atTop (𝓝 0) := by
        simpa only [herr] using h0
      have hadd := hsub.add_const ((1 - H)⁻¹.mulVec f)
      simpa only [sub_add_cancel, zero_add] using hadd
  have hbwd : ∀ (H : Matrix ι ι ℂ),
      (∀ (f x₀ : ι → ℂ), ∃ l : ι → ℂ,
        Tendsto (fun k : ℕ ↦ (fun x ↦ H.mulVec x + f)^[k] x₀) atTop (𝓝 l)) →
      spectralRadius ℂ H < 1 := by
    intro H hconv
    exact (Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one H).mp
      (tendsto_pow_zero_of_all_converge H hconv)
  refine ⟨hfwd G, hbwd G, ?_, spectralRadius_le_algebraNorm G, ?_⟩
  · intro A s
    have hstep_eq : ∀ b : ι → ℂ,
        s.step b = fun x ↦ s.iterationMatrix.mulVec x + s.left⁻¹.mulVec b := by
      intro b
      funext x
      simp only [Matrix.Splitting.step, Matrix.splittingStep, Matrix.Splitting.iterationMatrix]
    constructor
    · intro hconv
      apply hbwd s.iterationMatrix
      intro f x₀
      obtain ⟨l, hl⟩ := hconv (s.left.mulVec f) x₀
      have hinv : s.left⁻¹.mulVec (s.left.mulVec f) = f := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul s.left s.isUnit_left_det,
          Matrix.one_mulVec]
      refine ⟨l, ?_⟩
      simpa only [hstep_eq, hinv] using hl
    · intro hρ b x₀
      obtain ⟨_, hsol⟩ := hfwd s.iterationMatrix hρ
      obtain ⟨xstar, _, hconv⟩ := hsol (s.left⁻¹.mulVec b)
      refine ⟨xstar, ?_⟩
      simpa only [hstep_eq] using (hconv x₀).1
  · rintro ⟨p, hp⟩
    calc spectralRadius ℂ G ≤ ENNReal.ofReal (p G) := spectralRadius_le_algebraNorm G p
      _ < ENNReal.ofReal 1 := ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hp
      _ = 1 := ENNReal.ofReal_one

end WantedExt.Analysis.StationaryIterationConvergenceWanted
