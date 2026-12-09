/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius
public import Mathlib.Analysis.ODE.Basic
import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! # Global stability of the SIS patch endemic equilibrium with equal migration rates -/

@[expose] public section

namespace WantedExt.Biology.SISPatchGlobalStabilityWanted

open Filter Topology Matrix

/-- The migration matrix: off-diagonal entries are `a_jk`, and each diagonal entry
is the negative sum of the other entries in its row. -/
noncomputable def migrationMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun j k => if j = k then -∑ r ∈ Finset.univ.erase j, A j r else A j k

/-- The vector field with components
`-β_j s_j i_j / (s_j + i_j) + γ_j i_j + ν ∑_{k ≠ j} (a_kj s_k - a_jk s_j)` for `s_j` and
`β_j s_j i_j / (s_j + i_j) - γ_j i_j + ν ∑_{k ≠ j} (a_kj i_k - a_jk i_j)` for `i_j`.
At an empty patch, `s_j = i_j = 0`, division by zero gives the continuous extension
of the incidence term on nonnegative states, namely zero. -/
noncomputable def field {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β γ : ι → ℝ) (ν : ℝ) (A : Matrix ι ι ℝ)
    (z : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (fun j => -(β j * z.1 j * z.2 j / (z.1 j + z.2 j)) + γ j * z.2 j +
      ν * ∑ k ∈ Finset.univ.erase j, (A k j * z.1 k - A j k * z.1 j),
    fun j => β j * z.1 j * z.2 j / (z.1 j + z.2 j) - γ j * z.2 j +
      ν * ∑ k ∈ Finset.univ.erase j, (A k j * z.2 k - A j k * z.2 j))

/-- Nonnegative susceptible and infectious populations with total population one. -/
def Feasible {ι : Type*} [Fintype ι] (z : (ι → ℝ) × (ι → ℝ)) : Prop :=
  (∀ j, 0 ≤ z.1 j ∧ 0 ≤ z.2 j) ∧ ∑ j, (z.1 j + z.2 j) = 1

/-- A forward SIS trajectory in the normalized feasible state space. -/
def IsSolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β γ : ι → ℝ) (ν : ℝ) (A : Matrix ι ι ℝ)
    (z : ℝ → (ι → ℝ) × (ι → ℝ)) : Prop :=
  IsIntegralCurveOn z (fun _ => field β γ ν A) (Set.Ici 0) ∧
    ∀ t, 0 ≤ t → Feasible (z t)

section Helpers

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Section 1: Migration matrix, M-matrix, and Perron–Frobenius -/

private lemma migrationMatrix_mulVec_eq (A : Matrix ι ι ℝ) (hsymm : A.transpose = A)
    (x : ι → ℝ) (j : ι) :
    (migrationMatrix A *ᵥ x) j =
      ∑ k ∈ Finset.univ.erase j, (A k j * x k - A j k * x j) := by
  have hsym : ∀ r c, A c r = A r c := fun r c => congr_fun (congr_fun hsymm r) c
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [migrationMatrix, ↓reduceIte]
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  have h1 : ∑ k ∈ Finset.univ.erase j,
      (if j = k then -∑ r ∈ Finset.univ.erase j, A j r else A j k) * x k =
      ∑ k ∈ Finset.univ.erase j, A k j * x k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
    simp only [hjk, ↓reduceIte, hsym j k]
  rw [h1, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma sum_migrationMatrix_mulVec (A : Matrix ι ι ℝ) (hsymm : A.transpose = A)
    (x : ι → ℝ) : ∑ j, (migrationMatrix A *ᵥ x) j = 0 := by
  have hsym : ∀ r c, A c r = A r c := fun r c => congr_fun (congr_fun hsymm r) c
  calc ∑ j, (migrationMatrix A *ᵥ x) j
      = ∑ j, ∑ k ∈ Finset.univ.erase j, (A j k * x k - A j k * x j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [migrationMatrix_mulVec_eq A hsymm x j]
        exact Finset.sum_congr rfl fun k _ => by rw [hsym j k]
    _ = ∑ j, ∑ k, (A j k * x k - A j k * x j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        ring
    _ = (∑ j, ∑ k, A j k * x k) - (∑ j, ∑ k, A j k * x j) := by
        simp only [Finset.sum_sub_distrib]
    _ = 0 := by
        rw [Finset.sum_comm (f := fun j k => A j k * x k)]
        have : ∑ k, ∑ j, A j k * x k = ∑ j, ∑ k, A j k * x j :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by rw [hsym k j]
        linarith

private lemma migrationMatrix_mulVec_const (A : Matrix ι ι ℝ) (hsymm : A.transpose = A)
    (c : ℝ) : migrationMatrix A *ᵥ (fun _ => c) = 0 := by
  have hsym : ∀ r c', A c' r = A r c' := fun r c' => congr_fun (congr_fun hsymm r) c'
  ext j
  rw [migrationMatrix_mulVec_eq A hsymm _ j, Pi.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [hsym j k]; ring

private lemma migrationMatrix_quadForm (A : Matrix ι ι ℝ) (hsymm : A.transpose = A)
    (w : ι → ℝ) :
    2 * ∑ j, w j * (migrationMatrix A *ᵥ w) j =
      -∑ j, ∑ k, A j k * (w j - w k) ^ 2 := by
  have hsym : ∀ r c, A c r = A r c := fun r c => congr_fun (congr_fun hsymm r) c
  have h1 : ∑ j, w j * (migrationMatrix A *ᵥ w) j =
      ∑ j, ∑ k, A j k * w j * (w k - w j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [migrationMatrix_mulVec_eq A hsymm w j, Finset.mul_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [sub_self, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsym j k]; ring
  have h2 : ∑ j, ∑ k, A j k * w j * (w k - w j) =
      ∑ j, ∑ k, A j k * w k * (w j - w k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hsym j k]
  calc 2 * ∑ j, w j * (migrationMatrix A *ᵥ w) j
      = (∑ j, ∑ k, A j k * w j * (w k - w j)) +
          (∑ j, ∑ k, A j k * w k * (w j - w k)) := by linarith [h1, h2]
    _ = ∑ j, ∑ k, (A j k * w j * (w k - w j) + A j k * w k * (w j - w k)) := by
        simp only [Finset.sum_add_distrib]
    _ = -∑ j, ∑ k, A j k * (w j - w k) ^ 2 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring

private lemma eq_of_pow_pos_of_adj_eq {A : Matrix ι ι ℝ} (hnn : ∀ i j, 0 ≤ A i j)
    {w : ι → ℝ} (hadj : ∀ j k, 0 < A j k → w j = w k) :
    ∀ m : ℕ, ∀ j k, 0 < (A ^ m) j k → w j = w k := by
  intro m
  induction m with
  | zero =>
    intro j k h
    by_cases hjk : j = k
    · rw [hjk]
    · simp [Matrix.one_apply_ne hjk] at h
  | succ m ih =>
    intro j k h
    rw [pow_succ', Matrix.mul_apply] at h
    have hAm : ∀ r c, 0 ≤ (A ^ m) r c := Matrix.pow_apply_nonneg hnn m
    obtain ⟨r, _, hr⟩ : ∃ r ∈ Finset.univ, 0 < A j r * (A ^ m) r k := by
      by_contra hno
      push Not at hno
      have hle : ∑ r, A j r * (A ^ m) r k ≤ 0 :=
        Finset.sum_nonpos fun r hr => hno r hr
      linarith
    have h1 : 0 < A j r := by
      by_contra hle
      push Not at hle
      have : A j r = 0 := le_antisymm hle (hnn j r)
      simp [this] at hr
    have h2 : 0 < (A ^ m) r k := by
      by_contra hle
      push Not at hle
      have : (A ^ m) r k = 0 := le_antisymm hle (hAm r k)
      simp [this] at hr
    exact (hadj j r h1).trans (ih r k h2)

omit [DecidableEq ι] in
private lemma eq_const_of_quadForm_eq_zero {A : Matrix ι ι ℝ} (hirr : A.IsIrreducible)
    {w : ι → ℝ} (hQ : ∑ j, ∑ k, A j k * (w j - w k) ^ 2 = 0) :
    ∀ j k, w j = w k := by
  have hnn := hirr.nonneg
  have hterm : ∀ j k, A j k * (w j - w k) ^ 2 = 0 := by
    intro j k
    have hrow : ∑ r, A j r * (w j - w r) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
        Finset.sum_nonneg fun s _ => mul_nonneg (hnn r s) (sq_nonneg _)).mp hQ j (Finset.mem_univ j)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
      mul_nonneg (hnn j r) (sq_nonneg _)).mp hrow k (Finset.mem_univ k)
  have hadj : ∀ j k, 0 < A j k → w j = w k := by
    intro j k hpos
    have hsq : (w j - w k) ^ 2 = 0 :=
      (mul_eq_zero.mp (hterm j k)).resolve_left hpos.ne'
    linarith [sq_eq_zero_iff.mp hsq]
  intro j k
  classical
  obtain ⟨m, _, hm⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hnn).mp hirr j k
  exact eq_of_pow_pos_of_adj_eq hnn hadj m j k hm

omit [DecidableEq ι] in
private lemma exists_poincare_const [Nonempty ι] {A : Matrix ι ι ℝ} (hirr : A.IsIrreducible) :
    ∃ κ > 0, ∀ w : ι → ℝ, ∑ j, w j = 0 →
      κ * ∑ j, (w j) ^ 2 ≤ ∑ j, ∑ k, A j k * (w j - w k) ^ 2 := by
  let S : Set (ι → ℝ) := {w | ∑ j, w j = 0 ∧ ∑ j, (w j) ^ 2 = 1}
  by_cases hS : S.Nonempty
  · have hclosed : IsClosed S := by
      have h1 : IsClosed {w : ι → ℝ | ∑ j, w j = 0} :=
        isClosed_eq (by fun_prop) continuous_const
      have h2 : IsClosed {w : ι → ℝ | ∑ j, (w j) ^ 2 = 1} :=
        isClosed_eq (by fun_prop) continuous_const
      exact h1.inter h2
    have hbdd : Bornology.IsBounded S := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)]
      refine ⟨1, fun w hw => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      rw [Real.norm_eq_abs]
      have hsq : (w j) ^ 2 ≤ 1 := by
        have hle : (w j) ^ 2 ≤ ∑ r, (w r) ^ 2 :=
          Finset.single_le_sum (f := fun r => (w r) ^ 2) (fun r _ => sq_nonneg _)
            (Finset.mem_univ j)
        linarith [hw.2]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hcomp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
    let Q : (ι → ℝ) → ℝ := fun w => ∑ j, ∑ k, A j k * (w j - w k) ^ 2
    have hQcont : Continuous Q := by fun_prop
    obtain ⟨w₀, hw₀S, hw₀min⟩ := hcomp.exists_isMinOn hS hQcont.continuousOn
    have hκpos : 0 < Q w₀ := by
      have hnn : 0 ≤ Q w₀ :=
        Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
          mul_nonneg (hirr.nonneg j k) (sq_nonneg _)
      refine lt_of_le_of_ne hnn fun heq => ?_
      have hconst := eq_const_of_quadForm_eq_zero hirr heq.symm
      obtain ⟨j₀⟩ := ‹Nonempty ι›
      have hsum : ∑ j : ι, w₀ j = (Fintype.card ι : ℝ) * w₀ j₀ := by
        calc ∑ j : ι, w₀ j = ∑ _j : ι, w₀ j₀ :=
              Finset.sum_congr rfl fun j _ => hconst j j₀
          _ = (Fintype.card ι : ℝ) * w₀ j₀ := by simp
      have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hw0 : w₀ j₀ = 0 := by
        have := hw₀S.1
        rw [hsum] at this
        exact (mul_eq_zero.mp this).resolve_left hcard
      have hsq0 : ∑ j : ι, (w₀ j) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hconst j j₀, hw0]; ring
      linarith [hw₀S.2]
    refine ⟨Q w₀, hκpos, fun w hw => ?_⟩
    by_cases hnorm : ∑ j, (w j) ^ 2 = 0
    · rw [hnorm, mul_zero]
      exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (hirr.nonneg j k) (sq_nonneg _)
    · have hnorm_pos : 0 < ∑ j, (w j) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (Ne.symm hnorm)
      let r : ℝ := Real.sqrt (∑ j, (w j) ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr hnorm_pos
      have hr2 : r ^ 2 = ∑ j, (w j) ^ 2 := Real.sq_sqrt hnorm_pos.le
      let u : ι → ℝ := fun j => w j / r
      have huS : u ∈ S := by
        refine ⟨?_, ?_⟩
        · simp only [u, ← Finset.sum_div, hw, zero_div]
        · simp only [u, div_pow, ← Finset.sum_div, hr2, div_self hnorm]
      have hmin : Q w₀ ≤ Q u := hw₀min huS
      have hQu : Q u = Q w / r ^ 2 := by
        simp only [Q, u, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        field_simp
      rw [hQu, le_div_iff₀ (by positivity)] at hmin
      rwa [hr2] at hmin
  · refine ⟨1, zero_lt_one, fun w hw => ?_⟩
    have hnorm : ∑ j, (w j) ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < ∑ j, (w j) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (Ne.symm hne)
      let r := Real.sqrt (∑ j, (w j) ^ 2)
      have hr2 : r ^ 2 = ∑ j, (w j) ^ 2 := Real.sq_sqrt hpos.le
      refine hS ⟨fun j => w j / r, ?_, ?_⟩
      · simp only [← Finset.sum_div, hw, zero_div]
      · simp only [div_pow, ← Finset.sum_div, hr2, div_self hne]
    rw [hnorm, mul_zero]
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (hirr.nonneg j k) (sq_nonneg _)

private lemma transferMatrix_isNonsingularMMatrix [Nonempty ι] (γ : ι → ℝ) (ν : ℝ)
    (A : Matrix ι ι ℝ) (hγ : ∀ j, 0 < γ j) (hν : 0 < ν) (hirr : A.IsIrreducible) :
    (Matrix.diagonal γ - ν • migrationMatrix A).IsNonsingularMMatrix := by
  set V := Matrix.diagonal γ - ν • migrationMatrix A
  refine ⟨fun i j hij => ?_, fun μ hμ => ?_⟩
  · simp only [V, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply,
      smul_eq_mul, migrationMatrix, hij, ↓reduceIte, zero_sub, neg_nonpos]
    exact mul_nonneg hν.le (hirr.nonneg i j)
  · rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have hxne : x ≠ 0 := hx.2
    have heig : (-V).map (algebraMap ℝ ℂ) *ᵥ x = μ • x := by
      simpa [Module.End.mem_eigenspace_iff] using hx.1
    obtain ⟨j, _, hjmax⟩ :=
      Finset.exists_max_image Finset.univ (fun k => ‖x k‖) Finset.univ_nonempty
    have hxjpos : 0 < ‖x j‖ := by
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hxne
      exact lt_of_lt_of_le (norm_pos_iff.mpr hk) (hjmax k (Finset.mem_univ k))
    have hrow := congr_fun heig j
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hrow
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hrow
    have hdiag : (-V) j j = -γ j - ν * ∑ r ∈ Finset.univ.erase j, A j r := by
      simp only [V, Matrix.neg_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Matrix.smul_apply, smul_eq_mul, migrationMatrix, ↓reduceIte]
      ring
    have hoff : ∀ k ∈ Finset.univ.erase j, (-V) j k = ν * A j k := by
      intro k hk
      have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
      simp only [V, Matrix.neg_apply, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hjk,
        Matrix.smul_apply, smul_eq_mul, migrationMatrix, hjk, ↓reduceIte]
      ring
    set S : ℝ := ν * ∑ r ∈ Finset.univ.erase j, A j r
    have hSnn : 0 ≤ S := mul_nonneg hν.le (Finset.sum_nonneg fun r _ => hirr.nonneg j r)
    have heq : (μ + (γ j : ℂ) + (S : ℂ)) * x j =
        ∑ k ∈ Finset.univ.erase j, ((ν * A j k : ℝ) : ℂ) * x k := by
      have hsum : ∑ k ∈ Finset.univ.erase j, (algebraMap ℝ ℂ) ((-V) j k) * x k =
          ∑ k ∈ Finset.univ.erase j, ((ν * A j k : ℝ) : ℂ) * x k :=
        Finset.sum_congr rfl fun k hk => by rw [hoff k hk]; rfl
      rw [hsum, hdiag] at hrow
      have hcast : (algebraMap ℝ ℂ) (-γ j - S) = -(γ j : ℂ) - (S : ℂ) := by
        simp [S]
      rw [hcast] at hrow
      linear_combination -hrow
    have hnorm : ‖μ + (γ j : ℂ) + (S : ℂ)‖ * ‖x j‖ ≤ S * ‖x j‖ := by
      calc ‖μ + (γ j : ℂ) + (S : ℂ)‖ * ‖x j‖
          = ‖(μ + (γ j : ℂ) + (S : ℂ)) * x j‖ := (norm_mul _ _).symm
        _ = ‖∑ k ∈ Finset.univ.erase j, ((ν * A j k : ℝ) : ℂ) * x k‖ := by rw [heq]
        _ ≤ ∑ k ∈ Finset.univ.erase j, ‖((ν * A j k : ℝ) : ℂ) * x k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.univ.erase j, (ν * A j k) * ‖x j‖ := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg hν.le (hirr.nonneg j k))]
            exact mul_le_mul_of_nonneg_left (hjmax k (Finset.mem_univ k))
              (mul_nonneg hν.le (hirr.nonneg j k))
        _ = S * ‖x j‖ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hre : μ.re + γ j + S ≤ S := by
      have hle : ‖μ + (γ j : ℂ) + (S : ℂ)‖ ≤ S := le_of_mul_le_mul_right hnorm hxjpos
      have hre_le : (μ + (γ j : ℂ) + (S : ℂ)).re ≤ ‖μ + (γ j : ℂ) + (S : ℂ)‖ :=
        Complex.re_le_norm _
      simp only [Complex.add_re, Complex.ofReal_re] at hre_le
      linarith
    linarith [hγ j]

private lemma exists_pos_eigenvector_linOp [Nonempty ι] (β γ : ι → ℝ) (ν : ℝ)
    (A : Matrix ι ι ℝ) (hβ : ∀ j, 0 < β j) (hγ : ∀ j, 0 < γ j) (hν : 0 < ν)
    (hirr : A.IsIrreducible)
    (hR0 : 1 < MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
      (Matrix.diagonal β) (Matrix.diagonal γ - ν • migrationMatrix A)) :
    let M := Matrix.diagonal β - (Matrix.diagonal γ - ν • migrationMatrix A)
    ∃ lam : ℝ, 0 < lam ∧ ∃ v : ι → ℝ, (∀ j, 0 < v j) ∧ M *ᵥ v = lam • v := by
  intro M
  have hF : ∀ i j, 0 ≤ (Matrix.diagonal β) i j := fun i j => by
    by_cases h : i = j
    · subst h; simp [(hβ i).le]
    · simp [Matrix.diagonal_apply_ne _ h]
  have hV := transferMatrix_isNonsingularMMatrix γ ν A hγ hν hirr
  obtain ⟨μ, hμspec, hμre⟩ :=
    (MathlibExt.Biology.Epidemiology.NextGenerationMatrix.exists_re_pos_iff_one_lt_R0 hF hV).mpr hR0
  let c : ℝ := 1 + ∑ j, (|β j - γ j| + ν * ∑ k, A j k)
  have hcpos : 0 < c := by
    have : 0 ≤ ∑ j, (|β j - γ j| + ν * ∑ k, A j k) :=
      Finset.sum_nonneg fun j _ => add_nonneg (abs_nonneg _)
        (mul_nonneg hν.le (Finset.sum_nonneg fun k _ => hirr.nonneg j k))
    linarith
  let P : Matrix ι ι ℝ := M + c • 1
  have hPge : ∀ i j, ν * A i j ≤ P i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hterm : |β i - γ i| + ν * ∑ k, A i k ≤ ∑ r, (|β r - γ r| + ν * ∑ k, A r k) :=
        Finset.single_le_sum (f := fun r => |β r - γ r| + ν * ∑ k, A r k)
          (fun r _ => add_nonneg (abs_nonneg _)
            (mul_nonneg hν.le (Finset.sum_nonneg fun k _ => hirr.nonneg r k)))
          (Finset.mem_univ i)
      have hsum_eq : ∑ k, A i k = A i i + ∑ k ∈ Finset.univ.erase i, A i k :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      have habs : -(β i - γ i) ≤ |β i - γ i| := neg_le_abs _
      simp only [P, M, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Matrix.smul_apply, smul_eq_mul, migrationMatrix, ↓reduceIte, Matrix.one_apply_eq, mul_one]
      nlinarith [hν, hterm, hsum_eq, habs]
    · simp only [P, M, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.smul_apply, smul_eq_mul, migrationMatrix, hij, ↓reduceIte, Matrix.one_apply_ne hij,
        mul_zero, add_zero, zero_sub, neg_neg, le_refl]
  have hPnn : ∀ i j, 0 ≤ P i j := fun i j =>
    le_trans (mul_nonneg hν.le (hirr.nonneg i j)) (hPge i j)
  have hPpow : ∀ m : ℕ, ∀ i j, ν ^ m * (A ^ m) i j ≤ (P ^ m) i j := by
    intro m
    induction m with
    | zero =>
      intro i j
      simp only [pow_zero, one_mul, le_refl]
    | succ m ih =>
      intro i j
      rw [pow_succ ν, pow_succ A, pow_succ P, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : ν ^ m * (A ^ m) i k * (ν * A k j) ≤ (P ^ m) i k * P k j :=
        mul_le_mul (ih i k) (hPge k j) (mul_nonneg hν.le (hirr.nonneg k j))
          (Matrix.pow_apply_nonneg hPnn m i k)
      linarith
  have hPirr : P.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hPnn]
    intro i j
    obtain ⟨m, hmpos, hm⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hirr.nonneg).mp hirr i j
    exact ⟨m, hmpos, lt_of_lt_of_le (mul_pos (pow_pos hν m) hm) (hPpow m i j)⟩
  obtain ⟨r, v, hrpos, hvpos, hPv, hrmax⟩ := hPirr.perron_frobenius
  have hdet : Matrix.det ((μ + (c : ℂ)) • (1 : Matrix ι ι ℂ) - P.map Complex.ofReal) = 0 := by
    have hshift : (μ + (c : ℂ)) • (1 : Matrix ι ι ℂ) - P.map Complex.ofReal =
        algebraMap ℂ (Matrix ι ι ℂ) μ - M.map (algebraMap ℝ ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [P, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one, Matrix.map_apply, Matrix.add_apply, Matrix.algebraMap_matrix_apply,
          ↓reduceIte, Complex.ofReal_add, Algebra.algebraMap_self, RingHom.id_apply]
        change μ + (c : ℂ) - ((M i i : ℂ) + (c : ℂ)) = μ - (M i i : ℂ)
        ring
      · simp only [P, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
          mul_zero, Matrix.map_apply, Matrix.add_apply, Matrix.algebraMap_matrix_apply,
          hij, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_zero]
        change 0 - ((M i j : ℂ) + 0) = 0 - (M i j : ℂ)
        ring
    rw [hshift]
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμspec
    exact hμspec
  have hμle : ‖μ + (c : ℂ)‖ ≤ r := hrmax (μ + (c : ℂ)) hdet
  have hlampos : 0 < r - c := by
    have hre : μ.re + c ≤ ‖μ + (c : ℂ)‖ := by
      simpa [Complex.add_re, Complex.ofReal_re] using Complex.re_le_norm (μ + (c : ℂ))
    linarith
  refine ⟨r - c, hlampos, v, hvpos, ?_⟩
  ext j
  have hPvj := congr_fun hPv j
  simp only [P, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at hPvj ⊢
  linarith

/-! ### Section 2: Reduced endemic equilibrium (existence and uniqueness) -/

private noncomputable def reducedField (β γ : ι → ℝ) (ν : ℝ) (A : Matrix ι ι ℝ)
    (u : ι → ℝ) : ι → ℝ :=
  fun j => β j * u j * (1 - u j) - γ j * u j + ν * (migrationMatrix A *ᵥ u) j

private lemma reducedField_eq_lin_sub_sq (β γ : ι → ℝ) (ν : ℝ) (A : Matrix ι ι ℝ)
    (u : ι → ℝ) (j : ι) :
    reducedField β γ ν A u j =
      ((Matrix.diagonal β - (Matrix.diagonal γ - ν • migrationMatrix A)) *ᵥ u) j -
        β j * (u j) ^ 2 := by
  simp only [reducedField, Matrix.sub_mulVec, Matrix.mulVec_diagonal,
    Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma exists_reduced_equilibrium [Nonempty ι] (β γ : ι → ℝ) (ν : ℝ) (A : Matrix ι ι ℝ)
    (hβ : ∀ j, 0 < β j) (hγ : ∀ j, 0 < γ j) (hν : 0 < ν) (hsymm : A.transpose = A)
    (hirr : A.IsIrreducible)
    (hR0 : 1 < MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
      (Matrix.diagonal β) (Matrix.diagonal γ - ν • migrationMatrix A)) :
    ∃ u : ι → ℝ, (∀ j, 0 < u j ∧ u j < 1) ∧ reducedField β γ ν A u = 0 := by
  obtain ⟨lam, hlam, v, hvpos, hMv⟩ :=
    exists_pos_eigenvector_linOp β γ ν A hβ hγ hν hirr hR0
  -- Choose small ε > 0 so that ε * v ≤ 1 and ε * β j * v j < lam
  let B : ℝ := 1 + ∑ j, (v j + β j * v j)
  have hBpos : 0 < B := by
    have : 0 ≤ ∑ j, (v j + β j * v j) :=
      Finset.sum_nonneg fun j _ => add_nonneg (hvpos j).le (mul_nonneg (hβ j).le (hvpos j).le)
    linarith
  let ε : ℝ := min (1 / B) (lam / (2 * B))
  have hεpos : 0 < ε := lt_min (div_pos zero_lt_one hBpos) (div_pos hlam (by positivity))
  have hεv_le : ∀ j, ε * v j ≤ 1 := by
    intro j
    have hvle : v j ≤ B := by
      have : v j ≤ ∑ r, (v r + β r * v r) := by
        calc v j ≤ v j + β j * v j := le_add_of_nonneg_right (mul_nonneg (hβ j).le (hvpos j).le)
          _ ≤ ∑ r, (v r + β r * v r) := Finset.single_le_sum
              (f := fun r => v r + β r * v r)
              (fun r _ => add_nonneg (hvpos r).le (mul_nonneg (hβ r).le (hvpos r).le))
              (Finset.mem_univ j)
      linarith
    have hεle : ε ≤ 1 / B := min_le_left _ _
    calc ε * v j ≤ (1 / B) * B :=
          mul_le_mul hεle hvle (hvpos j).le (div_nonneg zero_le_one hBpos.le)
      _ = 1 := by field_simp
  have hεsub : ∀ j, 0 < reducedField β γ ν A (ε • v) j := by
    intro j
    rw [reducedField_eq_lin_sub_sq, Matrix.mulVec_smul, hMv]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hbv : β j * v j ≤ B := by
      have : β j * v j ≤ ∑ r, (v r + β r * v r) := by
        calc β j * v j ≤ v j + β j * v j := le_add_of_nonneg_left (hvpos j).le
          _ ≤ ∑ r, (v r + β r * v r) := Finset.single_le_sum
              (f := fun r => v r + β r * v r)
              (fun r _ => add_nonneg (hvpos r).le (mul_nonneg (hβ r).le (hvpos r).le))
              (Finset.mem_univ j)
      linarith
    have hεle : ε ≤ lam / (2 * B) := min_le_right _ _
    have hlt : ε * (β j * v j) < lam := by
      calc ε * (β j * v j) ≤ (lam / (2 * B)) * B :=
            mul_le_mul hεle hbv (mul_nonneg (hβ j).le (hvpos j).le) (by positivity)
        _ = lam / 2 := by field_simp
        _ < lam := half_lt_self hlam
    have : ε * (lam * v j) - β j * (ε * v j) ^ 2 = ε * v j * (lam - ε * (β j * v j)) := by ring
    rw [this]
    exact mul_pos (mul_pos hεpos (hvpos j)) (sub_pos.mpr hlt)
  -- Choose step size h > 0 so T(u) = u + h • g(u) is monotone on [0, 1]^ι
  let C : ℝ := 1 + ∑ j, (β j + γ j + ν * ∑ k, A j k)
  have hCpos : 0 < C := by
    have : 0 ≤ ∑ j, (β j + γ j + ν * ∑ k, A j k) :=
      Finset.sum_nonneg fun j _ => add_nonneg (add_nonneg (hβ j).le (hγ j).le)
        (mul_nonneg hν.le (Finset.sum_nonneg fun k _ => hirr.nonneg j k))
    linarith
  let h : ℝ := 1 / C
  have hhpos : 0 < h := div_pos zero_lt_one hCpos
  let T : (ι → ℝ) → (ι → ℝ) := fun u j => u j + h * reducedField β γ ν A u j
  have hTmono : ∀ u w : ι → ℝ, (∀ j, 0 ≤ u j) → (∀ j, w j ≤ 1) → (∀ j, u j ≤ w j) →
      ∀ j, T u j ≤ T w j := by
    intro u w _ hw1 huw j
    have hsym : ∀ r c, A c r = A r c := fun r c => congr_fun (congr_fun hsymm r) c
    have hdiff : T w j - T u j =
        (w j - u j) * (1 + h * (β j * (1 - u j - w j) - γ j -
          ν * ∑ k ∈ Finset.univ.erase j, A j k)) +
        h * ν * ∑ k ∈ Finset.univ.erase j, A j k * (w k - u k) := by
      simp only [T, reducedField]
      rw [migrationMatrix_mulVec_eq A hsymm w j, migrationMatrix_mulVec_eq A hsymm u j]
      have hsum : ∑ k ∈ Finset.univ.erase j, (A k j * w k - A j k * w j) -
          ∑ k ∈ Finset.univ.erase j, (A k j * u k - A j k * u j) =
          (∑ k ∈ Finset.univ.erase j, A j k * (w k - u k)) -
          (w j - u j) * ∑ k ∈ Finset.univ.erase j, A j k := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hsym j k]; ring
      linear_combination h * ν * hsum
    have hcoeff : 0 ≤ 1 + h * (β j * (1 - u j - w j) - γ j -
        ν * ∑ k ∈ Finset.univ.erase j, A j k) := by
      have h1uw : -1 ≤ 1 - u j - w j := by linarith [hw1 j, huw j]
      have hterm : β j + γ j + ν * ∑ k ∈ Finset.univ.erase j, A j k ≤ C := by
        have hsub : ∑ k ∈ Finset.univ.erase j, A j k ≤ ∑ k, A j k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j Finset.univ)
            fun k _ _ => hirr.nonneg j k
        have hle : β j + γ j + ν * ∑ k, A j k ≤ ∑ r, (β r + γ r + ν * ∑ k, A r k) :=
          Finset.single_le_sum (f := fun r => β r + γ r + ν * ∑ k, A r k)
            (fun r _ => add_nonneg (add_nonneg (hβ r).le (hγ r).le)
              (mul_nonneg hν.le (Finset.sum_nonneg fun k _ => hirr.nonneg r k)))
            (Finset.mem_univ j)
        nlinarith [hν]
      have hlow : -(β j + γ j + ν * ∑ k ∈ Finset.univ.erase j, A j k) ≤
          β j * (1 - u j - w j) - γ j - ν * ∑ k ∈ Finset.univ.erase j, A j k := by
        nlinarith [hβ j]
      have hmul : h * (β j + γ j + ν * ∑ k ∈ Finset.univ.erase j, A j k) ≤ 1 := by
        calc h * (β j + γ j + ν * ∑ k ∈ Finset.univ.erase j, A j k)
            ≤ h * C := mul_le_mul_of_nonneg_left hterm hhpos.le
          _ = 1 := by simp only [h]; exact one_div_mul_cancel hCpos.ne'
      nlinarith
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.erase j, A j k * (w k - u k) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hirr.nonneg j k) (sub_nonneg.mpr (huw k))
    have : 0 ≤ T w j - T u j := by
      rw [hdiff]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr (huw j)) hcoeff)
        (mul_nonneg (mul_nonneg hhpos.le hν.le) hsum_nn)
    linarith
  have hT1 : ∀ j, T (fun _ => 1) j ≤ 1 := by
    intro j
    simp only [T, reducedField, migrationMatrix_mulVec_const A hsymm 1, Pi.zero_apply,
      sub_self, mul_zero, zero_sub, add_zero, mul_one]
    nlinarith [hhpos, hγ j]
  let seq : ℕ → (ι → ℝ) := fun k => T^[k] (ε • v)
  have hseq_bounds : ∀ k, (∀ j, ε * v j ≤ seq k j) ∧ (∀ j, seq k j ≤ 1) ∧
      (∀ j, seq k j ≤ seq (k + 1) j) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun j => le_rfl, hεv_le, fun j => ?_⟩
      change (ε • v) j ≤ (ε • v) j + h * reducedField β γ ν A (ε • v) j
      linarith [mul_pos hhpos (hεsub j)]
    | succ k ih =>
      obtain ⟨hlow, hup, hstep⟩ := ih
      have hsucc : ∀ m, seq (m + 1) = T (seq m) := fun m =>
        Function.iterate_succ_apply' T m (ε • v)
      have hnn : ∀ j, 0 ≤ seq k j := fun j => le_trans (mul_pos hεpos (hvpos j)).le (hlow j)
      have hup1 : ∀ j, seq (k + 1) j ≤ 1 := fun j => by
        rw [hsucc k]
        exact (hTmono (seq k) (fun _ => 1) hnn (fun _ => le_rfl) hup j).trans (hT1 j)
      have hlow1 : ∀ j, ε * v j ≤ seq (k + 1) j := fun j => (hlow j).trans (hstep j)
      have hstep1 : ∀ j, seq (k + 1) j ≤ seq (k + 2) j := fun j => by
        rw [hsucc k, hsucc (k + 1)]
        exact hTmono (seq k) (seq (k + 1)) hnn hup1 hstep j
      exact ⟨hlow1, hup1, hstep1⟩
  have hconv : ∀ j, ∃ u_j : ℝ, Tendsto (fun k => seq k j) atTop (𝓝 u_j) := by
    intro j
    have hmono : Monotone (fun k => seq k j) :=
      monotone_nat_of_le_succ fun k => (hseq_bounds k).2.2 j
    have hbdd : BddAbove (Set.range fun k => seq k j) :=
      ⟨1, by rintro _ ⟨k, rfl⟩; exact (hseq_bounds k).2.1 j⟩
    exact ⟨_, tendsto_atTop_ciSup hmono hbdd⟩
  choose u hu using hconv
  have hu_tendsto : Tendsto seq atTop (𝓝 u) := tendsto_pi_nhds.mpr hu
  have hTcont : Continuous T := by
    refine continuous_pi fun j => (continuous_apply j).add (continuous_const.mul ?_)
    have hmul : Continuous (fun w : ι → ℝ => (migrationMatrix A *ᵥ w) j) := by
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    exact (((continuous_const.mul (continuous_apply j)).mul
      (continuous_const.sub (continuous_apply j))).sub
      (continuous_const.mul (continuous_apply j))).add (continuous_const.mul hmul)
  have hTu : T u = u := by
    have h1 : Tendsto (fun k => T (seq k)) atTop (𝓝 (T u)) := (hTcont.tendsto u).comp hu_tendsto
    have h2 : Tendsto (fun k => seq (k + 1)) atTop (𝓝 u) :=
      hu_tendsto.comp (tendsto_add_atTop_nat 1)
    have hseq_eq : (fun k => T (seq k)) = (fun k => seq (k + 1)) := by
      ext k j; simp [seq, Function.iterate_succ_apply']
    rw [hseq_eq] at h1
    exact tendsto_nhds_unique h1 h2
  have hgu : reducedField β γ ν A u = 0 := by
    ext j
    have hTj := congr_fun hTu j
    simp only [T] at hTj
    have : h * reducedField β γ ν A u j = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hhpos.ne'
  have hu_pos : ∀ j, 0 < u j := fun j =>
    lt_of_lt_of_le (mul_pos hεpos (hvpos j))
      (ge_of_tendsto' (hu j) fun k => (hseq_bounds k).1 j)
  have hu_le1 : ∀ j, u j ≤ 1 := fun j =>
    le_of_tendsto' (hu j) fun k => (hseq_bounds k).2.1 j
  have hu_lt1 : ∀ j, u j < 1 := by
    intro j
    refine lt_of_le_of_ne (hu_le1 j) fun heq => ?_
    have hgj := congr_fun hgu j
    simp only [reducedField, Pi.zero_apply] at hgj
    rw [migrationMatrix_mulVec_eq A hsymm u j] at hgj
    simp only [heq, sub_self, mul_zero, zero_sub, mul_one] at hgj
    have hsym : ∀ r c, A c r = A r c := fun r c => congr_fun (congr_fun hsymm r) c
    have hsum_np : ∑ k ∈ Finset.univ.erase j, (A k j * u k - A j k) ≤ 0 := by
      refine Finset.sum_nonpos fun k _ => ?_
      rw [hsym j k]
      nlinarith [hirr.nonneg j k, hu_le1 k]
    nlinarith [hγ j, hν]
  exact ⟨u, fun j => ⟨hu_pos j, hu_lt1 j⟩, hgu⟩

private lemma reduced_eq_pos_of_ne_zero (β γ : ι → ℝ) (ν : ℝ) (A : Matrix ι ι ℝ)
    (hν : 0 < ν) (hsymm : A.transpose = A) (hirr : A.IsIrreducible)
    {u : ι → ℝ} (hu_nn : ∀ j, 0 ≤ u j) (hu_ne : u ≠ 0)
    (hgu : reducedField β γ ν A u = 0) : ∀ j, 0 < u j := by
  have hsym : ∀ r c, A c r = A r c := fun r c => congr_fun (congr_fun hsymm r) c
  have hstep : ∀ j, u j = 0 → ∀ k, 0 < A j k → u k = 0 := by
    intro j hj k hAjk
    by_cases hjk : j = k
    · rwa [← hjk]
    · have hgj := congr_fun hgu j
      simp only [reducedField, Pi.zero_apply] at hgj
      rw [migrationMatrix_mulVec_eq A hsymm u j] at hgj
      simp only [hj, mul_zero, zero_mul, sub_zero, zero_add] at hgj
      have hsum0 : ∑ r ∈ Finset.univ.erase j, A j r * u r = 0 := by
        have h1 : ∑ r ∈ Finset.univ.erase j, A r j * u r =
            ∑ r ∈ Finset.univ.erase j, A j r * u r :=
          Finset.sum_congr rfl fun r _ => by rw [hsym j r]
        rw [h1] at hgj
        exact (mul_eq_zero.mp hgj).resolve_left hν.ne'
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
        mul_nonneg (hirr.nonneg j r) (hu_nn r)).mp hsum0 k
        (Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩)
      exact (mul_eq_zero.mp hterm0).resolve_left hAjk.ne'
  have hpow : ∀ m : ℕ, ∀ j k, u j = 0 → 0 < (A ^ m) j k → u k = 0 := by
    intro m
    induction m with
    | zero =>
      intro j k hj h
      by_cases hjk : j = k
      · rwa [← hjk]
      · simp [Matrix.one_apply_ne hjk] at h
    | succ m ih =>
      intro j k hj h
      rw [pow_succ', Matrix.mul_apply] at h
      have hAm : ∀ r c, 0 ≤ (A ^ m) r c := Matrix.pow_apply_nonneg hirr.nonneg m
      obtain ⟨r, _, hr⟩ : ∃ r ∈ Finset.univ, 0 < A j r * (A ^ m) r k := by
        by_contra hno
        push Not at hno
        linarith [Finset.sum_nonpos fun r hr => hno r hr]
      have h1 : 0 < A j r := lt_of_le_of_ne (hirr.nonneg j r) fun h0 => by simp [← h0] at hr
      have h2 : 0 < (A ^ m) r k := lt_of_le_of_ne (hAm r k) fun h0 => by simp [← h0] at hr
      exact ih r k (hstep j hj r h1) h2
  intro j
  refine lt_of_le_of_ne (hu_nn j) fun hj0 => hu_ne ?_
  ext k
  obtain ⟨m, _, hm⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hirr.nonneg).mp hirr j k
  exact hpow m j k hj0.symm hm

private lemma reduced_eq_le_of_pos [Nonempty ι] (β γ : ι → ℝ) (ν : ℝ) (A : Matrix ι ι ℝ)
    (hβ : ∀ j, 0 < β j) (hν : 0 < ν) (hsymm : A.transpose = A) (hirr : A.IsIrreducible)
    {u w : ι → ℝ} (_hu : ∀ j, 0 < u j) (hw : ∀ j, 0 < w j)
    (hgu : reducedField β γ ν A u = 0) (hgw : reducedField β γ ν A w = 0) :
    ∀ j, u j ≤ w j := by
  have hsym : ∀ r c, A c r = A r c := fun r c => congr_fun (congr_fun hsymm r) c
  obtain ⟨j₀, _, hj₀max⟩ :=
    Finset.exists_max_image Finset.univ (fun j => u j / w j) Finset.univ_nonempty
  set m : ℝ := u j₀ / w j₀
  have hm_le : m ≤ 1 := by
    by_contra hm_gt
    push Not at hm_gt
    have hu_eq : u j₀ = m * w j₀ := (div_mul_cancel₀ (u j₀) (hw j₀).ne').symm
    have hu_le : ∀ k, u k ≤ m * w k := fun k =>
      (div_le_iff₀ (hw k)).mp (hj₀max k (Finset.mem_univ k))
    have h0 : reducedField β γ ν A u j₀ - m * reducedField β γ ν A w j₀ = 0 := by
      rw [congr_fun hgu j₀, congr_fun hgw j₀]; simp
    have hcalc : reducedField β γ ν A u j₀ - m * reducedField β γ ν A w j₀ =
        ν * ∑ k ∈ Finset.univ.erase j₀, A j₀ k * (u k - m * w k) -
          β j₀ * m * (m - 1) * (w j₀) ^ 2 := by
      simp only [reducedField]
      rw [migrationMatrix_mulVec_eq A hsymm u j₀, migrationMatrix_mulVec_eq A hsymm w j₀,
        hu_eq]
      have hsum : ∑ k ∈ Finset.univ.erase j₀, (A k j₀ * u k - A j₀ k * (m * w j₀)) -
          m * ∑ k ∈ Finset.univ.erase j₀, (A k j₀ * w k - A j₀ k * w j₀) =
          ∑ k ∈ Finset.univ.erase j₀, A j₀ k * (u k - m * w k) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hsym j₀ k]; ring
      linear_combination ν * hsum
    have hsum_np : ∑ k ∈ Finset.univ.erase j₀, A j₀ k * (u k - m * w k) ≤ 0 :=
      Finset.sum_nonpos fun k _ =>
        mul_nonpos_of_nonneg_of_nonpos (hirr.nonneg j₀ k) (sub_nonpos.mpr (hu_le k))
    have hneg : 0 < β j₀ * m * (m - 1) * (w j₀) ^ 2 :=
      mul_pos (mul_pos (mul_pos (hβ j₀) (by linarith)) (by linarith)) (sq_pos_of_pos (hw j₀))
    nlinarith [hν]
  intro j
  have : u j / w j ≤ 1 := (hj₀max j (Finset.mem_univ j)).trans hm_le
  exact (div_le_one (hw j)).mp this

/-! ### Section 3: Global existence and forward invariance of `Feasible` -/

private noncomputable def incidenceExt (s i : ℝ) : ℝ :=
  max s 0 * max i 0 / (max s 0 + max i 0)

private lemma incidenceExt_eq_of_nonneg {s i : ℝ} (hs : 0 ≤ s) (hi : 0 ≤ i) :
    incidenceExt s i = s * i / (s + i) := by
  simp [incidenceExt, max_eq_left hs, max_eq_left hi]

private lemma incidenceExt_lipschitz_nonneg {s₁ i₁ s₂ i₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hi₁ : 0 ≤ i₁) (hs₂ : 0 ≤ s₂) (hi₂ : 0 ≤ i₂) :
    |s₁ * i₁ / (s₁ + i₁) - s₂ * i₂ / (s₂ + i₂)| ≤ |s₁ - s₂| + |i₁ - i₂| := by
  by_cases h1 : s₁ + i₁ = 0
  · have hs10 : s₁ = 0 := by linarith
    have hi10 : i₁ = 0 := by linarith
    subst hs10; subst hi10
    simp only [zero_mul, zero_add, div_zero, zero_sub, abs_neg, abs_of_nonneg hs₂,
      abs_of_nonneg hi₂]
    by_cases h2 : s₂ + i₂ = 0
    · simp [h2]
    · have h2pos : 0 < s₂ + i₂ := lt_of_le_of_ne (add_nonneg hs₂ hi₂) (Ne.symm h2)
      rw [abs_of_nonneg (div_nonneg (mul_nonneg hs₂ hi₂) h2pos.le), div_le_iff₀ h2pos]
      nlinarith
  · by_cases h2 : s₂ + i₂ = 0
    · have hs20 : s₂ = 0 := by linarith
      have hi20 : i₂ = 0 := by linarith
      subst hs20; subst hi20
      simp only [zero_mul, zero_add, div_zero, sub_zero, abs_of_nonneg hs₁, abs_of_nonneg hi₁]
      have h1pos : 0 < s₁ + i₁ := lt_of_le_of_ne (add_nonneg hs₁ hi₁) (Ne.symm h1)
      rw [abs_of_nonneg (div_nonneg (mul_nonneg hs₁ hi₁) h1pos.le), div_le_iff₀ h1pos]
      nlinarith
    · have h1pos : 0 < s₁ + i₁ := lt_of_le_of_ne (add_nonneg hs₁ hi₁) (Ne.symm h1)
      have h2pos : 0 < s₂ + i₂ := lt_of_le_of_ne (add_nonneg hs₂ hi₂) (Ne.symm h2)
      have hprod : 0 < (s₁ + i₁) * (s₂ + i₂) := mul_pos h1pos h2pos
      have hid : s₁ * i₁ / (s₁ + i₁) - s₂ * i₂ / (s₂ + i₂) =
          ((s₁ - s₂) * (i₁ * i₂) + (i₁ - i₂) * (s₁ * s₂)) / ((s₁ + i₁) * (s₂ + i₂)) := by
        field_simp [h1, h2]; ring
      rw [hid, abs_div, abs_of_pos hprod, div_le_iff₀ hprod]
      have htri : |(s₁ - s₂) * (i₁ * i₂) + (i₁ - i₂) * (s₁ * s₂)| ≤
          |s₁ - s₂| * (i₁ * i₂) + |i₁ - i₂| * (s₁ * s₂) := by
        calc |(s₁ - s₂) * (i₁ * i₂) + (i₁ - i₂) * (s₁ * s₂)|
            ≤ |(s₁ - s₂) * (i₁ * i₂)| + |(i₁ - i₂) * (s₁ * s₂)| := abs_add_le _ _
          _ = |s₁ - s₂| * (i₁ * i₂) + |i₁ - i₂| * (s₁ * s₂) := by
              simp only [abs_mul, abs_of_nonneg hi₁, abs_of_nonneg hi₂,
                abs_of_nonneg hs₁, abs_of_nonneg hs₂]
      have hi_le : i₁ * i₂ ≤ (s₁ + i₁) * (s₂ + i₂) := by nlinarith
      have hs_le : s₁ * s₂ ≤ (s₁ + i₁) * (s₂ + i₂) := by nlinarith
      nlinarith [abs_nonneg (s₁ - s₂), abs_nonneg (i₁ - i₂)]

private lemma incidenceExt_lipschitz (s₁ i₁ s₂ i₂ : ℝ) :
    |incidenceExt s₁ i₁ - incidenceExt s₂ i₂| ≤ |s₁ - s₂| + |i₁ - i₂| := by
  have h1 := incidenceExt_lipschitz_nonneg (le_max_right s₁ 0) (le_max_right i₁ 0)
    (le_max_right s₂ 0) (le_max_right i₂ 0)
  have hs : |max s₁ 0 - max s₂ 0| ≤ |s₁ - s₂| := abs_max_sub_max_le_abs s₁ s₂ 0
  have hi : |max i₁ 0 - max i₂ 0| ≤ |i₁ - i₂| := abs_max_sub_max_le_abs i₁ i₂ 0
  change |max s₁ 0 * max i₁ 0 / (max s₁ 0 + max i₁ 0) -
    max s₂ 0 * max i₂ 0 / (max s₂ 0 + max i₂ 0)| ≤ |s₁ - s₂| + |i₁ - i₂|
  linarith

private noncomputable def fieldExt (β γ : ι → ℝ) (ν : ℝ) (A : Matrix ι ι ℝ)
    (z : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (fun j => -(β j * incidenceExt (z.1 j) (z.2 j)) + γ j * z.2 j +
      ν * ∑ k ∈ Finset.univ.erase j, (A k j * z.1 k - A j k * z.1 j),
    fun j => β j * incidenceExt (z.1 j) (z.2 j) - γ j * z.2 j +
      ν * ∑ k ∈ Finset.univ.erase j, (A k j * z.2 k - A j k * z.2 j))

private lemma fieldExt_eq_field (β γ : ι → ℝ) (ν : ℝ) (A : Matrix ι ι ℝ)
    {z : (ι → ℝ) × (ι → ℝ)} (hz : ∀ j, 0 ≤ z.1 j ∧ 0 ≤ z.2 j) :
    fieldExt β γ ν A z = field β γ ν A z := by
  ext j
  · simp only [fieldExt, field, incidenceExt_eq_of_nonneg (hz j).1 (hz j).2]
    ring
  · simp only [fieldExt, field, incidenceExt_eq_of_nonneg (hz j).1 (hz j).2]
    ring

private lemma fieldExt_lipschitz (β γ : ι → ℝ) (ν : ℝ) (A : Matrix ι ι ℝ) :
    ∃ L : NNReal, LipschitzWith L (fieldExt β γ ν A) := by
  let L_real : ℝ := ∑ j, (2 * |β j| + |γ j| + |ν| * ∑ k, (|A k j| + |A j k|))
  have hLnn : 0 ≤ L_real := Finset.sum_nonneg fun j _ =>
    add_nonneg (add_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _)
        (Finset.sum_nonneg fun k _ => add_nonneg (abs_nonneg _) (abs_nonneg _)))
  refine ⟨⟨L_real, hLnn⟩, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  rw [Prod.dist_eq, max_le_iff]
  have h1 : ∀ j, |z.1 j - w.1 j| ≤ dist z w := fun j =>
    (norm_le_pi_norm (z.1 - w.1) j).trans (by rw [← dist_eq_norm]; exact le_max_left _ _)
  have h2 : ∀ j, |z.2 j - w.2 j| ≤ dist z w := fun j =>
    (norm_le_pi_norm (z.2 - w.2) j).trans (by rw [← dist_eq_norm]; exact le_max_right _ _)
  have hLbound : ∀ j, 2 * |β j| + |γ j| + |ν| * ∑ k, (|A k j| + |A j k|) ≤ L_real := fun j =>
    Finset.single_le_sum (f := fun r => 2 * |β r| + |γ r| + |ν| * ∑ k, (|A k r| + |A r k|))
      (fun r _ => add_nonneg (add_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun k _ =>
          add_nonneg (abs_nonneg _) (abs_nonneg _))))
      (Finset.mem_univ j)
  have hsum_lip : ∀ (u v : ι → ℝ) (j : ι), (∀ k, |u k - v k| ≤ dist z w) →
      |ν * ∑ k ∈ Finset.univ.erase j, (A k j * u k - A j k * u j) -
       ν * ∑ k ∈ Finset.univ.erase j, (A k j * v k - A j k * v j)| ≤
      (|ν| * ∑ k, (|A k j| + |A j k|)) * dist z w := by
    intro u v j huv
    rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
    calc |ν| * |∑ k ∈ Finset.univ.erase j, ((A k j * u k - A j k * u j) -
            (A k j * v k - A j k * v j))|
        ≤ |ν| * ∑ k ∈ Finset.univ.erase j, |(A k j * u k - A j k * u j) -
            (A k j * v k - A j k * v j)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ ≤ |ν| * ∑ k ∈ Finset.univ.erase j, (|A k j| + |A j k|) * dist z w := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (abs_nonneg _)
          have heq : (A k j * u k - A j k * u j) - (A k j * v k - A j k * v j) =
              A k j * (u k - v k) - A j k * (u j - v j) := by ring
          rw [heq]
          calc |A k j * (u k - v k) - A j k * (u j - v j)|
              ≤ |A k j * (u k - v k)| + |A j k * (u j - v j)| := abs_sub _ _
            _ = |A k j| * |u k - v k| + |A j k| * |u j - v j| := by rw [abs_mul, abs_mul]
            _ ≤ |A k j| * dist z w + |A j k| * dist z w :=
                add_le_add (mul_le_mul_of_nonneg_left (huv k) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left (huv j) (abs_nonneg _))
            _ = (|A k j| + |A j k|) * dist z w := by ring
      _ ≤ |ν| * ∑ k, (|A k j| + |A j k|) * dist z w :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j _) fun k _ _ =>
              mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) dist_nonneg)
            (abs_nonneg _)
      _ = (|ν| * ∑ k, (|A k j| + |A j k|)) * dist z w := by rw [← Finset.sum_mul, mul_assoc]
  constructor
  · change dist (fieldExt β γ ν A z).1 (fieldExt β γ ν A w).1 ≤ L_real * dist z w
    rw [dist_pi_le_iff (mul_nonneg hLnn dist_nonneg)]
    intro j
    rw [Real.dist_eq]
    have hdiff : (fieldExt β γ ν A z).1 j - (fieldExt β γ ν A w).1 j =
        -(β j * (incidenceExt (z.1 j) (z.2 j) - incidenceExt (w.1 j) (w.2 j))) +
        γ j * (z.2 j - w.2 j) +
        (ν * ∑ k ∈ Finset.univ.erase j, (A k j * z.1 k - A j k * z.1 j) -
         ν * ∑ k ∈ Finset.univ.erase j, (A k j * w.1 k - A j k * w.1 j)) := by
      simp only [fieldExt]; ring
    rw [hdiff]
    have hinc : |-(β j * (incidenceExt (z.1 j) (z.2 j) - incidenceExt (w.1 j) (w.2 j)))| ≤
        2 * |β j| * dist z w := by
      rw [abs_neg, abs_mul]
      have := incidenceExt_lipschitz (z.1 j) (z.2 j) (w.1 j) (w.2 j)
      nlinarith [abs_nonneg (β j), h1 j, h2 j]
    have hgam : |γ j * (z.2 j - w.2 j)| ≤ |γ j| * dist z w := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h2 j) (abs_nonneg _)
    have hmig := hsum_lip z.1 w.1 j h1
    have htri : |-(β j * (incidenceExt (z.1 j) (z.2 j) - incidenceExt (w.1 j) (w.2 j))) +
        γ j * (z.2 j - w.2 j) +
        (ν * ∑ k ∈ Finset.univ.erase j, (A k j * z.1 k - A j k * z.1 j) -
         ν * ∑ k ∈ Finset.univ.erase j, (A k j * w.1 k - A j k * w.1 j))| ≤
        |-(β j * (incidenceExt (z.1 j) (z.2 j) - incidenceExt (w.1 j) (w.2 j)))| +
        |γ j * (z.2 j - w.2 j)| +
        |ν * ∑ k ∈ Finset.univ.erase j, (A k j * z.1 k - A j k * z.1 j) -
         ν * ∑ k ∈ Finset.univ.erase j, (A k j * w.1 k - A j k * w.1 j)| := by
      linarith [abs_add_le
        (-(β j * (incidenceExt (z.1 j) (z.2 j) - incidenceExt (w.1 j) (w.2 j))) +
          γ j * (z.2 j - w.2 j))
        (ν * ∑ k ∈ Finset.univ.erase j, (A k j * z.1 k - A j k * z.1 j) -
         ν * ∑ k ∈ Finset.univ.erase j, (A k j * w.1 k - A j k * w.1 j)),
        abs_add_le
        (-(β j * (incidenceExt (z.1 j) (z.2 j) - incidenceExt (w.1 j) (w.2 j))))
        (γ j * (z.2 j - w.2 j))]
    have hle := mul_le_mul_of_nonneg_right (hLbound j) (dist_nonneg (x := z) (y := w))
    linarith
  · change dist (fieldExt β γ ν A z).2 (fieldExt β γ ν A w).2 ≤ L_real * dist z w
    rw [dist_pi_le_iff (mul_nonneg hLnn dist_nonneg)]
    intro j
    rw [Real.dist_eq]
    have hdiff : (fieldExt β γ ν A z).2 j - (fieldExt β γ ν A w).2 j =
        β j * (incidenceExt (z.1 j) (z.2 j) - incidenceExt (w.1 j) (w.2 j)) -
        γ j * (z.2 j - w.2 j) +
        (ν * ∑ k ∈ Finset.univ.erase j, (A k j * z.2 k - A j k * z.2 j) -
         ν * ∑ k ∈ Finset.univ.erase j, (A k j * w.2 k - A j k * w.2 j)) := by
      simp only [fieldExt]; ring
    rw [hdiff]
    have hinc : |β j * (incidenceExt (z.1 j) (z.2 j) - incidenceExt (w.1 j) (w.2 j))| ≤
        2 * |β j| * dist z w := by
      rw [abs_mul]
      have := incidenceExt_lipschitz (z.1 j) (z.2 j) (w.1 j) (w.2 j)
      nlinarith [abs_nonneg (β j), h1 j, h2 j]
    have hgam : |γ j * (z.2 j - w.2 j)| ≤ |γ j| * dist z w := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h2 j) (abs_nonneg _)
    have hmig := hsum_lip z.2 w.2 j h2
    have htri : |β j * (incidenceExt (z.1 j) (z.2 j) - incidenceExt (w.1 j) (w.2 j)) -
        γ j * (z.2 j - w.2 j) +
        (ν * ∑ k ∈ Finset.univ.erase j, (A k j * z.2 k - A j k * z.2 j) -
         ν * ∑ k ∈ Finset.univ.erase j, (A k j * w.2 k - A j k * w.2 j))| ≤
        |β j * (incidenceExt (z.1 j) (z.2 j) - incidenceExt (w.1 j) (w.2 j))| +
        |γ j * (z.2 j - w.2 j)| +
        |ν * ∑ k ∈ Finset.univ.erase j, (A k j * z.2 k - A j k * z.2 j) -
         ν * ∑ k ∈ Finset.univ.erase j, (A k j * w.2 k - A j k * w.2 j)| := by
      linarith [abs_add_le
        (β j * (incidenceExt (z.1 j) (z.2 j) - incidenceExt (w.1 j) (w.2 j)) -
          γ j * (z.2 j - w.2 j))
        (ν * ∑ k ∈ Finset.univ.erase j, (A k j * z.2 k - A j k * z.2 j) -
         ν * ∑ k ∈ Finset.univ.erase j, (A k j * w.2 k - A j k * w.2 j)),
        abs_sub
        (β j * (incidenceExt (z.1 j) (z.2 j) - incidenceExt (w.1 j) (w.2 j)))
        (γ j * (z.2 j - w.2 j))]
    have hle := mul_le_mul_of_nonneg_right (hLbound j) (dist_nonneg (x := z) (y := w))
    linarith

/-- Left derivative of a function positive on `[a, t₀)` and zero at `t₀` is `≤ 0`. -/
private lemma deriv_nonpos_of_pos_on_Ico {h : ℝ → ℝ} {a t₀ d : ℝ}
    (hat : a < t₀) (hpos : ∀ t ∈ Set.Ico a t₀, 0 < h t) (ht0 : h t₀ = 0)
    (hd : HasDerivWithinAt h d (Set.Ici a) t₀) : d ≤ 0 := by
  have hleft : HasDerivWithinAt h d (Set.Iio t₀) t₀ := by
    have hsub : Set.Ico a t₀ ⊆ Set.Ici a := Set.Ico_subset_Ici_self
    have hd' := hd.mono hsub
    have hnhds : Set.Ico a t₀ ∈ 𝓝[<] t₀ := Ico_mem_nhdsLT hat
    exact hd'.mono_of_mem_nhdsWithin hnhds
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hleft
  rw [Set.sdiff_singleton_eq_self (lt_irrefl t₀)] at hslope
  have hnonpos : ∀ᶠ t in 𝓝[<] t₀, slope h t₀ t ≤ 0 := by
    filter_upwards [Ico_mem_nhdsLT hat] with t ht
    rw [slope_def_field, ht0, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hpos t ht).le (sub_nonpos.mpr ht.2.le)
  exact le_of_tendsto hslope hnonpos

/-- First-hitting-time barrier on `[a, b]` for a finite family of differentiable functions. -/
private lemma exists_first_nonpos_coord {κ : Type*} [Finite κ]
    {h : κ → ℝ → ℝ} {a b : ℝ}
    (hcont : ∀ k, ContinuousOn (h k) (Set.Icc a b))
    (ha : ∀ k, 0 < h k a)
    (hbad : ∃ t ∈ Set.Icc a b, ∃ k, h k t ≤ 0) :
    ∃ t₀ ∈ Set.Ioc a b, (∀ t ∈ Set.Ico a t₀, ∀ k, 0 < h k t) ∧
      (∀ k, 0 ≤ h k t₀) ∧ ∃ k₀, h k₀ t₀ = 0 := by
  let S : Set ℝ := {t ∈ Set.Icc a b | ∃ k, h k t ≤ 0}
  have hSclosed : IsClosed S := by
    have heq : S = ⋃ k : κ, (Set.Icc a b ∩ (h k) ⁻¹' Set.Iic 0) := by
      ext t; simp [S]
    rw [heq]
    exact isClosed_iUnion_of_finite fun k =>
      (hcont k).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hScomp : IsCompact S := isCompact_Icc.of_isClosed_subset hSclosed (fun _ ht => ht.1)
  have hSne : S.Nonempty := by
    obtain ⟨t, ht, k, hk⟩ := hbad
    exact ⟨t, ht, k, hk⟩
  obtain ⟨t₀, ht₀S, ht₀min⟩ := hScomp.exists_isMinOn hSne continuousOn_id
  have ht₀gt : a < t₀ := lt_of_le_of_ne ht₀S.1.1 fun heq => by
    obtain ⟨k, hk⟩ := ht₀S.2
    rw [← heq] at hk
    linarith [ha k]
  have hstrict : ∀ t ∈ Set.Ico a t₀, ∀ k, 0 < h k t := by
    intro t ht k
    by_contra hle
    push Not at hle
    have htS : t ∈ S := ⟨⟨ht.1, ht.2.le.trans ht₀S.1.2⟩, k, hle⟩
    exact absurd (ht₀min htS) (not_le.mpr ht.2)
  have hge0 : ∀ k, 0 ≤ h k t₀ := by
    intro k
    have hlim : Tendsto (h k) (𝓝[<] t₀) (𝓝 (h k t₀)) := by
      have hsub : Set.Ico a t₀ ⊆ Set.Icc a b :=
        Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht₀S.1.2)
      have hc := (hcont k t₀ ht₀S.1).mono (Set.Icc_subset_Icc_right ht₀S.1.2)
      have hmem : Set.Ico a t₀ ∈ 𝓝[<] t₀ := Ico_mem_nhdsLT ht₀gt
      exact (hcont k t₀ ht₀S.1).mono_left (nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset hmem hsub))
    have hpos_ev : ∀ᶠ t in 𝓝[<] t₀, 0 ≤ h k t := by
      filter_upwards [Ico_mem_nhdsLT ht₀gt] with t ht
      exact (hstrict t ht k).le
    exact ge_of_tendsto hlim hpos_ev
  obtain ⟨k₀, hk₀⟩ := ht₀S.2
  exact ⟨t₀, ⟨ht₀gt, ht₀S.1.2⟩, hstrict, hge0, k₀, le_antisymm hk₀ (hge0 k₀)⟩

private lemma fieldExt_preserves_feasible (β γ : ι → ℝ) (ν : ℝ) (A : Matrix ι ι ℝ)
    (hγ : ∀ j, 0 < γ j) (hν : 0 < ν) (hsymm : A.transpose = A) (hirr : A.IsIrreducible)
    {z : ℝ → (ι → ℝ) × (ι → ℝ)} (hz0 : Feasible (z 0))
    (hderiv : ∀ t, HasDerivAt z (fieldExt β γ ν A (z t)) t) :
    ∀ t, 0 ≤ t → Feasible (z t) := by
  have hsym : ∀ r c, A c r = A r c := fun r c => congr_fun (congr_fun hsymm r) c
  have hderiv1 : ∀ t j, HasDerivAt (fun s => (z s).1 j) ((fieldExt β γ ν A (z t)).1 j) t :=
    fun t j => hasDerivAt_pi.mp (hderiv t).fst j
  have hderiv2 : ∀ t j, HasDerivAt (fun s => (z s).2 j) ((fieldExt β γ ν A (z t)).2 j) t :=
    fun t j => hasDerivAt_pi.mp (hderiv t).snd j
  -- Total population is constant = 1
  have hsum_const : ∀ t, ∑ j, ((z t).1 j + (z t).2 j) = 1 := by
    have hd0 : ∀ t, HasDerivAt (fun s => ∑ j, ((z s).1 j + (z s).2 j)) 0 t := by
      intro t
      have h := HasDerivAt.fun_sum (u := Finset.univ)
        (fun j _ => (hderiv1 t j).add (hderiv2 t j))
      convert h using 1
      have hadd : ∀ j, (fieldExt β γ ν A (z t)).1 j + (fieldExt β γ ν A (z t)).2 j =
          ν * (migrationMatrix A *ᵥ (fun k => (z t).1 k + (z t).2 k)) j := by
        intro j
        simp only [fieldExt]
        rw [migrationMatrix_mulVec_eq A hsymm _ j]
        have hsum : ∑ k ∈ Finset.univ.erase j, (A k j * (z t).1 k - A j k * (z t).1 j) +
            ∑ k ∈ Finset.univ.erase j, (A k j * (z t).2 k - A j k * (z t).2 j) =
            ∑ k ∈ Finset.univ.erase j,
              (A k j * ((z t).1 k + (z t).2 k) - A j k * ((z t).1 j + (z t).2 j)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        linear_combination ν * hsum
      simp_rw [hadd, ← Finset.mul_sum, sum_migrationMatrix_mulVec A hsymm, mul_zero]
    intro t
    have hconst := is_const_of_deriv_eq_zero (fun s => (hd0 s).differentiableAt)
      (fun s => (hd0 s).deriv) t 0
    rw [hconst, hz0.2]
  -- Nonnegativity of all coordinates for t ≥ 0 via barrier h_a(t) = x_a(t) + ε exp(K t)
  have hnn : ∀ t, 0 ≤ t → ∀ j, 0 ≤ (z t).1 j ∧ 0 ≤ (z t).2 j := by
    intro T hT
    let K : ℝ := 1 + ∑ j, γ j
    have hKpos : 0 < K := by
      have : 0 ≤ ∑ j, γ j := Finset.sum_nonneg fun j _ => (hγ j).le
      linarith
    have hge_eps : ∀ ε > 0, ∀ j, 0 < (z T).1 j + ε * Real.exp (K * T) ∧
        0 < (z T).2 j + ε * Real.exp (K * T) := by
      intro ε hε
      let h : ι ⊕ ι → ℝ → ℝ := fun a t =>
        Sum.elim (fun j => (z t).1 j + ε * Real.exp (K * t))
          (fun j => (z t).2 j + ε * Real.exp (K * t)) a
      have hcont : ∀ a, ContinuousOn (h a) (Set.Icc 0 T) := by
        have hexp_c : Continuous (fun t => ε * Real.exp (K * t)) :=
          continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        rintro (j | j)
        · exact ((continuous_iff_continuousAt.mpr fun t => (hderiv1 t j).continuousAt).add
            hexp_c).continuousOn
        · exact ((continuous_iff_continuousAt.mpr fun t => (hderiv2 t j).continuousAt).add
            hexp_c).continuousOn
      have ha : ∀ a, 0 < h a 0 := by
        rintro (j | j)
        · simp only [h, Sum.elim_inl, mul_zero, Real.exp_zero, mul_one]
          linarith [(hz0.1 j).1]
        · simp only [h, Sum.elim_inr, mul_zero, Real.exp_zero, mul_one]
          linarith [(hz0.1 j).2]
      have hall_pos : ∀ t ∈ Set.Icc 0 T, ∀ a, 0 < h a t := by
        by_contra hbad
        push Not at hbad
        obtain ⟨t₀, ht₀, hstrict, hge0, a₀, ha₀⟩ :=
          exists_first_nonpos_coord hcont ha hbad
        have hexp_pos : 0 < ε * Real.exp (K * t₀) := mul_pos hε (Real.exp_pos _)
        have hderiv_exp : HasDerivAt (fun s => ε * Real.exp (K * s))
            (K * (ε * Real.exp (K * t₀))) t₀ := by
          have h1 : HasDerivAt (fun s => K * s) K t₀ := by
            simpa using (hasDerivAt_id t₀).const_mul K
          have h2 := h1.exp.const_mul ε
          convert h2 using 1; ring
        rcases a₀ with j | j
        · -- Susceptible coordinate hit zero
          have h10 : (z t₀).1 j = -(ε * Real.exp (K * t₀)) := by
            simp only [h, Sum.elim_inl] at ha₀; linarith
          have hinc0 : incidenceExt ((z t₀).1 j) ((z t₀).2 j) = 0 := by
            simp only [incidenceExt, max_eq_right (by linarith : (z t₀).1 j ≤ 0),
              zero_mul, zero_div]
          have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.erase j,
              (A k j * (z t₀).1 k - A j k * (z t₀).1 j) := by
            refine Finset.sum_nonneg fun k _ => ?_
            have hk := hge0 (Sum.inl k)
            simp only [h, Sum.elim_inl] at hk
            rw [hsym j k]
            nlinarith [hirr.nonneg j k]
          have hi_ge : -(ε * Real.exp (K * t₀)) ≤ (z t₀).2 j := by
            have := hge0 (Sum.inr j); simp only [h, Sum.elim_inr] at this; linarith
          have hγle : γ j ≤ ∑ r, γ r :=
            Finset.single_le_sum (f := γ) (fun r _ => (hγ r).le) (Finset.mem_univ j)
          have hd_pos : 0 < (fieldExt β γ ν A (z t₀)).1 j + K * (ε * Real.exp (K * t₀)) := by
            simp only [fieldExt, hinc0, mul_zero, neg_zero, zero_add]
            nlinarith [hν, hγ j]
          have hd : HasDerivWithinAt (h (Sum.inl j))
              ((fieldExt β γ ν A (z t₀)).1 j + K * (ε * Real.exp (K * t₀))) (Set.Ici 0) t₀ :=
            ((hderiv1 t₀ j).add hderiv_exp).hasDerivWithinAt
          have hd_np := deriv_nonpos_of_pos_on_Ico ht₀.1
            (fun t ht => hstrict t ht (Sum.inl j)) ha₀ hd
          linarith
        · -- Infectious coordinate hit zero
          have h20 : (z t₀).2 j = -(ε * Real.exp (K * t₀)) := by
            simp only [h, Sum.elim_inr] at ha₀; linarith
          have hinc0 : incidenceExt ((z t₀).1 j) ((z t₀).2 j) = 0 := by
            simp only [incidenceExt, max_eq_right (by linarith : (z t₀).2 j ≤ 0),
              mul_zero, zero_div]
          have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.erase j,
              (A k j * (z t₀).2 k - A j k * (z t₀).2 j) := by
            refine Finset.sum_nonneg fun k _ => ?_
            have hk := hge0 (Sum.inr k)
            simp only [h, Sum.elim_inr] at hk
            rw [hsym j k]
            nlinarith [hirr.nonneg j k]
          have hd_pos : 0 < (fieldExt β γ ν A (z t₀)).2 j + K * (ε * Real.exp (K * t₀)) := by
            simp only [fieldExt, hinc0, mul_zero, zero_sub]
            nlinarith [hν, hγ j]
          have hd : HasDerivWithinAt (h (Sum.inr j))
              ((fieldExt β γ ν A (z t₀)).2 j + K * (ε * Real.exp (K * t₀))) (Set.Ici 0) t₀ :=
            ((hderiv2 t₀ j).add hderiv_exp).hasDerivWithinAt
          have hd_np := deriv_nonpos_of_pos_on_Ico ht₀.1
            (fun t ht => hstrict t ht (Sum.inr j)) ha₀ hd
          linarith
      intro j
      exact ⟨hall_pos T ⟨hT, le_rfl⟩ (Sum.inl j), hall_pos T ⟨hT, le_rfl⟩ (Sum.inr j)⟩
    intro j
    constructor
    · by_contra hlt
      push Not at hlt
      let ε : ℝ := -(z T).1 j / (2 * Real.exp (K * T))
      have hε : 0 < ε := div_pos (neg_pos.mpr hlt) (by positivity)
      have := (hge_eps ε hε j).1
      have : ε * Real.exp (K * T) = -(z T).1 j / 2 := by
        simp only [ε]; field_simp
      linarith
    · by_contra hlt
      push Not at hlt
      let ε : ℝ := -(z T).2 j / (2 * Real.exp (K * T))
      have hε : 0 < ε := div_pos (neg_pos.mpr hlt) (by positivity)
      have := (hge_eps ε hε j).2
      have : ε * Real.exp (K * T) = -(z T).2 j / 2 := by
        simp only [ε]; field_simp
      linarith
  intro t ht
  exact ⟨hnn t ht, hsum_const t⟩

private lemma exists_feasible_solution (β γ : ι → ℝ) (ν : ℝ) (A : Matrix ι ι ℝ)
    (hγ : ∀ j, 0 < γ j) (hν : 0 < ν) (hsymm : A.transpose = A) (hirr : A.IsIrreducible)
    {z₀ : (ι → ℝ) × (ι → ℝ)} (hz₀ : Feasible z₀) :
    ∃ z : ℝ → (ι → ℝ) × (ι → ℝ), z 0 = z₀ ∧ IsSolution β γ ν A z := by
  obtain ⟨L, hL⟩ := fieldExt_lipschitz β γ ν A
  have hcont : Continuous (Function.uncurry fun (_ : ℝ) (z : (ι → ℝ) × (ι → ℝ)) =>
      fieldExt β γ ν A z) :=
    hL.continuous.comp continuous_snd
  obtain ⟨z, ⟨hz0, hderiv⟩, _⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ z => fieldExt β γ ν A z) 0 z₀ L hcont (fun _ => hL)
  have hfeas : ∀ t, 0 ≤ t → Feasible (z t) :=
    fieldExt_preserves_feasible β γ ν A hγ hν hsymm hirr (by rwa [hz0]) hderiv
  refine ⟨z, hz0, ?_, hfeas⟩
  intro t ht
  change HasDerivWithinAt z (field β γ ν A (z t)) (Set.Ici 0) t
  rw [← fieldExt_eq_field β γ ν A (hfeas t ht).1]
  exact (hderiv t).hasDerivWithinAt

/-! ### Section 4: Total population convergence and strict positivity of infection -/

private lemma hasDerivWithinAt_coords {β γ : ι → ℝ} {ν : ℝ} {A : Matrix ι ι ℝ}
    {z : ℝ → (ι → ℝ) × (ι → ℝ)} (hz : IsSolution β γ ν A z) {t : ℝ} (ht : 0 ≤ t) :
    (∀ j, HasDerivWithinAt (fun s => (z s).1 j) ((field β γ ν A (z t)).1 j) (Set.Ici 0) t) ∧
    (∀ j, HasDerivWithinAt (fun s => (z s).2 j) ((field β γ ν A (z t)).2 j) (Set.Ici 0) t) := by
  have hd := hz.1 t ht
  exact ⟨fun j => hasDerivWithinAt_pi.mp hd.fst j,
         fun j => hasDerivWithinAt_pi.mp hd.snd j⟩

private lemma totalPop_energy_bounds [Nonempty ι] {β γ : ι → ℝ} {ν : ℝ} {A : Matrix ι ι ℝ}
    (hν : 0 < ν) (hsymm : A.transpose = A) (hirr : A.IsIrreducible)
    {z : ℝ → (ι → ℝ) × (ι → ℝ)} (hz : IsSolution β γ ν A z) :
    let N : ℝ := 1 / (Fintype.card ι : ℝ)
    ∃ κ > 0, ∀ t, 0 ≤ t →
      ∑ j, ((z t).1 j + (z t).2 j - N) ^ 2 ≤
        Real.exp (-(ν * κ) * t) * ∑ j, ((z 0).1 j + (z 0).2 j - N) ^ 2 := by
  intro N
  obtain ⟨κ, hκpos, hpoinc⟩ := exists_poincare_const hirr
  refine ⟨κ, hκpos, fun t ht => ?_⟩
  let w : ℝ → ι → ℝ := fun s j => (z s).1 j + (z s).2 j - N
  let E : ℝ → ℝ := fun s => ∑ j, (w s j) ^ 2
  have hsum_w : ∀ s, 0 ≤ s → ∑ j, w s j = 0 := by
    intro s hs
    simp only [w, Finset.sum_sub_distrib, (hz.2 s hs).2, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, N]
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hcard]; ring
  have hdw : ∀ s, 0 ≤ s → ∀ j,
      HasDerivWithinAt (fun r => w r j) (ν * (migrationMatrix A *ᵥ w s) j) (Set.Ici 0) s := by
    intro s hs j
    have ⟨hd1, hd2⟩ := hasDerivWithinAt_coords hz hs
    have hd := ((hd1 j).add (hd2 j)).sub_const N
    convert hd using 1
    simp only [field]
    have hconst : migrationMatrix A *ᵥ (fun _ => N) = 0 :=
      migrationMatrix_mulVec_const A hsymm N
    have hlin : (migrationMatrix A *ᵥ w s) j =
        (migrationMatrix A *ᵥ (fun k => (z s).1 k + (z s).2 k)) j := by
      have : w s = (fun k => (z s).1 k + (z s).2 k) - (fun _ => N) := rfl
      rw [this, Matrix.mulVec_sub, hconst, sub_zero]
    rw [hlin, migrationMatrix_mulVec_eq A hsymm _ j]
    have hsum : ∑ k ∈ Finset.univ.erase j, (A k j * (z s).1 k - A j k * (z s).1 j) +
        ∑ k ∈ Finset.univ.erase j, (A k j * (z s).2 k - A j k * (z s).2 j) =
        ∑ k ∈ Finset.univ.erase j,
          (A k j * ((z s).1 k + (z s).2 k) - A j k * ((z s).1 j + (z s).2 j)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    linear_combination -ν * hsum
  have hdE : ∀ s, 0 ≤ s → HasDerivWithinAt E
      (-ν * ∑ j, ∑ k, A j k * (w s j - w s k) ^ 2) (Set.Ici 0) s := by
    intro s hs
    have h := HasDerivWithinAt.fun_sum (u := Finset.univ)
      (fun j _ => (hdw s hs j).pow 2)
    convert h using 1
    have hq := migrationMatrix_quadForm A hsymm (w s)
    calc -ν * ∑ j, ∑ k, A j k * (w s j - w s k) ^ 2
        = ν * (2 * ∑ j, w s j * (migrationMatrix A *ᵥ w s) j) := by linear_combination -ν * hq
      _ = ∑ j, (2 * w s j ^ (2 - 1) * (ν * (migrationMatrix A *ᵥ w s) j)) := by
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  let G : ℝ → ℝ := fun s => Real.exp (ν * κ * s) * E s
  have hexp_d : ∀ s, HasDerivAt (fun r => Real.exp (ν * κ * r))
      (Real.exp (ν * κ * s) * (ν * κ)) s := fun s => by
    have h1 : HasDerivAt (fun r => ν * κ * r) (ν * κ) s := by
      simpa using (hasDerivAt_id s).const_mul (ν * κ)
    exact h1.exp
  have hGanti : AntitoneOn G (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · intro s hs
      exact ((hexp_d s).hasDerivWithinAt.mul (hdE s hs)).continuousWithinAt
    · intro s hs
      have hs0 : 0 ≤ s := (interior_subset hs : s ∈ Set.Ici 0)
      exact (((hexp_d s).hasDerivWithinAt.mul (hdE s hs0)).mono
        interior_subset).differentiableWithinAt
    · intro s hs
      have hs0 : 0 ≤ s := (interior_subset hs : s ∈ Set.Ici 0)
      have hdE_at : HasDerivAt E (-ν * ∑ j, ∑ k, A j k * (w s j - w s k) ^ 2) s := by
        rw [interior_Ici] at hs
        exact (hdE s hs0).hasDerivAt (Ici_mem_nhds hs)
      rw [((hexp_d s).fun_mul hdE_at).deriv]
      have hpo := hpoinc (w s) (hsum_w s hs0)
      have hexp : 0 < Real.exp (ν * κ * s) := Real.exp_pos _
      have hcalc : Real.exp (ν * κ * s) * (ν * κ) * E s +
          Real.exp (ν * κ * s) * (-ν * ∑ j, ∑ k, A j k * (w s j - w s k) ^ 2) =
          Real.exp (ν * κ * s) * ν * (κ * E s - ∑ j, ∑ k, A j k * (w s j - w s k) ^ 2) := by ring
      rw [hcalc]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hexp.le hν.le) (sub_nonpos.mpr hpo)
  have hle : G t ≤ G 0 := hGanti (le_refl 0) ht ht
  simp only [G, mul_zero, Real.exp_zero, one_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(ν * κ) * t)).le
  rw [← mul_assoc, ← Real.exp_add] at hmul
  have hexp0 : -(ν * κ) * t + ν * κ * t = 0 := by ring
  rw [hexp0, Real.exp_zero, one_mul] at hmul
  exact hmul

private lemma infected_pos_of_pos {β γ : ι → ℝ} {ν : ℝ} {A : Matrix ι ι ℝ}
    (hβ : ∀ j, 0 < β j) (hγ : ∀ j, 0 < γ j) (hν : 0 < ν)
    (hsymm : A.transpose = A) (hirr : A.IsIrreducible)
    {z : ℝ → (ι → ℝ) × (ι → ℝ)} (hz : IsSolution β γ ν A z) (hz0 : (z 0).2 ≠ 0) :
    ∀ t, 0 < t → ∀ j, 0 < (z t).2 j := by
  have hsym : ∀ r c, A c r = A r c := fun r c => congr_fun (congr_fun hsymm r) c
  let c₀ : ℝ := ∑ j, (γ j + ν * ∑ k, A j k)
  have hc₀nn : 0 ≤ c₀ := Finset.sum_nonneg fun j _ =>
    add_nonneg (hγ j).le (mul_nonneg hν.le (Finset.sum_nonneg fun k _ => hirr.nonneg j k))
  have hexp_d : ∀ s, HasDerivAt (fun r => Real.exp (c₀ * r))
      (Real.exp (c₀ * s) * c₀) s := fun s => by
    have h1 : HasDerivAt (fun r => c₀ * r) c₀ s := by
      simpa using (hasDerivAt_id s).const_mul c₀
    exact h1.exp
  have hmono : ∀ j, MonotoneOn (fun s => Real.exp (c₀ * s) * (z s).2 j) (Set.Ici 0) := by
    intro j
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro s hs
      exact ((hexp_d s).hasDerivWithinAt.mul
        ((hasDerivWithinAt_coords hz hs).2 j)).continuousWithinAt
    · intro s hs
      have hs0 : 0 ≤ s := interior_subset hs
      exact (((hexp_d s).hasDerivWithinAt.mul ((hasDerivWithinAt_coords hz hs0).2 j)).mono
        interior_subset).differentiableWithinAt
    · intro s hs
      have hs0 : 0 ≤ s := interior_subset hs
      rw [interior_Ici] at hs
      have hd2 : HasDerivAt (fun r => (z r).2 j) ((field β γ ν A (z s)).2 j) s :=
        ((hasDerivWithinAt_coords hz hs0).2 j).hasDerivAt (Ici_mem_nhds hs)
      rw [((hexp_d s).fun_mul hd2).deriv]
      have hfeas := (hz.2 s hs0).1
      have hinc_nn : 0 ≤ β j * (z s).1 j * (z s).2 j / ((z s).1 j + (z s).2 j) :=
        div_nonneg (mul_nonneg (mul_nonneg (hβ j).le (hfeas j).1) (hfeas j).2)
          (add_nonneg (hfeas j).1 (hfeas j).2)
      have hsum_ge : -((ν * ∑ k, A j k) * (z s).2 j) ≤
          ν * ∑ k ∈ Finset.univ.erase j, (A k j * (z s).2 k - A j k * (z s).2 j) := by
        have h1 : -(∑ k ∈ Finset.univ.erase j, A j k * (z s).2 j) ≤
            ∑ k ∈ Finset.univ.erase j, (A k j * (z s).2 k - A j k * (z s).2 j) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun k _ => ?_
          linarith [mul_nonneg (hirr.nonneg k j) (hfeas k).2]
        have h2 : ∑ k ∈ Finset.univ.erase j, A j k ≤ ∑ k, A j k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j _)
            fun k _ _ => hirr.nonneg j k
        rw [← Finset.sum_mul] at h1
        have h3 : -((∑ k, A j k) * (z s).2 j) ≤
            -((∑ k ∈ Finset.univ.erase j, A j k) * (z s).2 j) :=
          neg_le_neg (mul_le_mul_of_nonneg_right h2 (hfeas j).2)
        have h4 := mul_le_mul_of_nonneg_left (h3.trans h1) hν.le
        linarith
      have hcj : γ j + ν * ∑ k, A j k ≤ c₀ :=
        Finset.single_le_sum (f := fun r => γ r + ν * ∑ k, A r k)
          (fun r _ => add_nonneg (hγ r).le
            (mul_nonneg hν.le (Finset.sum_nonneg fun k _ => hirr.nonneg r k)))
          (Finset.mem_univ j)
      have hge0 : 0 ≤ c₀ * (z s).2 j + (field β γ ν A (z s)).2 j := by
        simp only [field]
        nlinarith [(hfeas j).2]
      have hexp : 0 < Real.exp (c₀ * s) := Real.exp_pos _
      nlinarith
  have hzero_back : ∀ {t s : ℝ} {j : ι}, 0 ≤ s → s ≤ t → (z t).2 j = 0 → (z s).2 j = 0 := by
    intro t s j hs hst hzt
    have hle := hmono j hs (hs.trans hst) hst
    dsimp only at hle
    rw [hzt, mul_zero] at hle
    have hnn : 0 ≤ (z s).2 j := ((hz.2 s hs).1 j).2
    have hge : 0 ≤ Real.exp (c₀ * s) * (z s).2 j := mul_nonneg (Real.exp_pos _).le hnn
    have h0 : Real.exp (c₀ * s) * (z s).2 j = 0 := le_antisymm hle hge
    exact (mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
  have hstep : ∀ {t : ℝ}, 0 < t → ∀ j, (z t).2 j = 0 → ∀ k, 0 < A j k → (z (t / 2)).2 k = 0 := by
    intro t ht j hzt k hAjk
    by_cases hjk : j = k
    · subst hjk
      exact hzero_back (by linarith) (by linarith) hzt
    · have hhalf : 0 < t / 2 := half_pos ht
      have hev : (fun s => (z s).2 j) =ᶠ[𝓝 (t / 2)] fun _ => (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hhalf (half_lt_self ht)] with s hs
        exact hzero_back hs.1.le hs.2.le hzt
      have hd0 : HasDerivAt (fun s => (z s).2 j) 0 (t / 2) :=
        (hasDerivAt_const (t / 2) (0 : ℝ)).congr_of_eventuallyEq hev
      have hd1 : HasDerivAt (fun s => (z s).2 j) ((field β γ ν A (z (t / 2))).2 j) (t / 2) :=
        ((hasDerivWithinAt_coords hz hhalf.le).2 j).hasDerivAt (Ici_mem_nhds hhalf)
      have hf0 : (field β γ ν A (z (t / 2))).2 j = 0 := hd1.unique hd0
      have hzj0 : (z (t / 2)).2 j = 0 := hzero_back hhalf.le (by linarith) hzt
      simp only [field, hzj0, mul_zero, zero_div, sub_zero, zero_add] at hf0
      have hsum0 : ∑ r ∈ Finset.univ.erase j, A j r * (z (t / 2)).2 r = 0 := by
        have h1 : ∑ r ∈ Finset.univ.erase j, A r j * (z (t / 2)).2 r =
            ∑ r ∈ Finset.univ.erase j, A j r * (z (t / 2)).2 r :=
          Finset.sum_congr rfl fun r _ => by rw [hsym j r]
        rw [h1] at hf0
        exact (mul_eq_zero.mp hf0).resolve_left hν.ne'
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
        mul_nonneg (hirr.nonneg j r) ((hz.2 (t / 2) hhalf.le).1 r).2).mp hsum0 k
        (Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩)
      exact (mul_eq_zero.mp hterm0).resolve_left hAjk.ne'
  have hpow : ∀ m : ℕ, ∀ t, 0 < t → ∀ j k, (z t).2 j = 0 → 0 < (A ^ m) j k →
      (z (t / 2 ^ m)).2 k = 0 := by
    intro m
    induction m with
    | zero =>
      intro t _ j k hj h
      by_cases hjk : j = k
      · subst hjk; simpa using hj
      · simp [Matrix.one_apply_ne hjk] at h
    | succ m ih =>
      intro t ht j k hj h
      rw [pow_succ', Matrix.mul_apply] at h
      have hAm : ∀ r c, 0 ≤ (A ^ m) r c := Matrix.pow_apply_nonneg hirr.nonneg m
      obtain ⟨r, _, hr⟩ : ∃ r ∈ Finset.univ, 0 < A j r * (A ^ m) r k := by
        by_contra hno
        push Not at hno
        linarith [Finset.sum_nonpos fun r hr => hno r hr]
      have h1 : 0 < A j r := lt_of_le_of_ne (hirr.nonneg j r) fun h0 => by simp [← h0] at hr
      have h2 : 0 < (A ^ m) r k := lt_of_le_of_ne (hAm r k) fun h0 => by simp [← h0] at hr
      have hr0 := hstep ht j hj r h1
      have hres := ih (t / 2) (half_pos ht) r k hr0 h2
      have hdiv : t / 2 / 2 ^ m = t / 2 ^ (m + 1) := by ring
      rwa [hdiv] at hres
  intro t ht j
  refine lt_of_le_of_ne ((hz.2 t ht.le).1 j).2 fun h0 => hz0 ?_
  ext k
  obtain ⟨m, _, hm⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hirr.nonneg).mp hirr j k
  have hk := hpow m t ht j k h0.symm hm
  exact hzero_back le_rfl (div_pos ht (by positivity)).le hk

/-! ### Section 5: Cooperative comparison principle -/

private lemma infected_comparison {β γ : ι → ℝ} {ν : ℝ} {A : Matrix ι ι ℝ}
    (hβ : ∀ j, 0 < β j) (hγ : ∀ j, 0 < γ j) (hν : 0 < ν)
    (hsymm : A.transpose = A) (hirr : A.IsIrreducible)
    {z : ℝ → (ι → ℝ) × (ι → ℝ)} (hz : IsSolution β γ ν A z)
    {T : ℝ} (hT : 0 ≤ T)
    (hn_pos : ∀ t, T ≤ t → ∀ j, 0 < (z t).1 j + (z t).2 j)
    {w w' : ℝ → ι → ℝ}
    (hw_nn : ∀ t, T ≤ t → ∀ j, 0 ≤ w t j)
    (hw_deriv : ∀ t, T ≤ t → ∀ j, HasDerivWithinAt (fun s => w s j) (w' t j) (Set.Ici T) t)
    (isLower : Bool)
    (hinit : ∀ j, if isLower then w T j ≤ (z T).2 j else (z T).2 j ≤ w T j)
    (hineq : ∀ t, T ≤ t → ∀ j,
      let rhs := β j * w t j - γ j * w t j -
        β j * (w t j) ^ 2 / ((z t).1 j + (z t).2 j) +
        ν * (migrationMatrix A *ᵥ w t) j
      if isLower then w' t j ≤ rhs else rhs ≤ w' t j) :
    ∀ t, T ≤ t → ∀ j, if isLower then w t j ≤ (z t).2 j else (z t).2 j ≤ w t j := by
  have hsym : ∀ r c, A c r = A r c := fun r c => congr_fun (congr_fun hsymm r) c
  let d : ℝ → ι → ℝ := fun t j => if isLower then (z t).2 j - w t j else w t j - (z t).2 j
  let d' : ℝ → ι → ℝ := fun t j =>
    if isLower then (field β γ ν A (z t)).2 j - w' t j else w' t j - (field β γ ν A (z t)).2 j
  have hd_deriv : ∀ t, T ≤ t → ∀ j, HasDerivWithinAt (fun s => d s j) (d' t j) (Set.Ici T) t := by
    intro t ht j
    have hzd : HasDerivWithinAt (fun s => (z s).2 j)
        ((field β γ ν A (z t)).2 j) (Set.Ici T) t :=
      ((hasDerivWithinAt_coords hz (hT.trans ht)).2 j).mono (Set.Ici_subset_Ici.mpr hT)
    dsimp only [d, d']
    cases isLower <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact (hw_deriv t ht j).sub hzd
    · exact hzd.sub (hw_deriv t ht j)
  have hf_eq : ∀ t, T ≤ t → ∀ j,
      (field β γ ν A (z t)).2 j =
        β j * (z t).2 j - γ j * (z t).2 j -
        β j * ((z t).2 j) ^ 2 / ((z t).1 j + (z t).2 j) +
        ν * (migrationMatrix A *ᵥ (z t).2) j := by
    intro t ht j
    have hn : (z t).1 j + (z t).2 j ≠ 0 := (hn_pos t ht j).ne'
    simp only [field]
    rw [migrationMatrix_mulVec_eq A hsymm (z t).2 j]
    field_simp
    ring
  let K : ℝ := 1 + ∑ j, β j
  have hKpos : 0 < K := by
    have : 0 ≤ ∑ j, β j := Finset.sum_nonneg fun j _ => (hβ j).le
    linarith
  have hd_ge : ∀ T₁, T ≤ T₁ → ∀ ε > 0, ∀ j, 0 < d T₁ j + ε * Real.exp (K * (T₁ - T)) := by
    intro T₁ hTT₁ ε hε
    let h : ι → ℝ → ℝ := fun j t => d t j + ε * Real.exp (K * (t - T))
    have hcont : ∀ j, ContinuousOn (h j) (Set.Icc T T₁) := by
      intro j t ht
      have h1 : ContinuousWithinAt (fun s => d s j) (Set.Icc T T₁) t :=
        (hd_deriv t ht.1 j).continuousWithinAt.mono Set.Icc_subset_Ici_self
      have h2 : ContinuousAt (fun s => ε * Real.exp (K * (s - T))) t :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))).continuousAt
      exact h1.add h2.continuousWithinAt
    have ha : ∀ j, 0 < h j T := by
      intro j
      simp only [h, sub_self, mul_zero, Real.exp_zero, mul_one]
      have hj := hinit j
      cases isLower <;> simp only [d, Bool.false_eq_true, ↓reduceIte] at hj ⊢ <;> linarith
    have hall : ∀ t ∈ Set.Icc T T₁, ∀ j, 0 < h j t := by
      by_contra hbad
      push Not at hbad
      obtain ⟨t₀, ht₀, hstrict, hge0, j₀, hj₀⟩ :=
        exists_first_nonpos_coord hcont ha hbad
      have ht₀T : T ≤ t₀ := ht₀.1.le
      have hexp_pos : 0 < ε * Real.exp (K * (t₀ - T)) := mul_pos hε (Real.exp_pos _)
      have hd_val : d t₀ j₀ = -(ε * Real.exp (K * (t₀ - T))) := by
        simp only [h] at hj₀; linarith
      have hd_le_all : ∀ k, d t₀ j₀ ≤ d t₀ k := fun k => by
        have hk := hge0 k
        simp only [h] at hk
        linarith
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.erase j₀,
          (A k j₀ * d t₀ k - A j₀ k * d t₀ j₀) := by
        refine Finset.sum_nonneg fun k _ => ?_
        rw [hsym j₀ k]
        nlinarith [hirr.nonneg j₀ k, hd_le_all k]
      have hderiv_ge : (β j₀ - γ j₀) * d t₀ j₀ +
          ν * (migrationMatrix A *ᵥ d t₀) j₀ ≤ d' t₀ j₀ := by
        have h1 := hineq t₀ ht₀T j₀
        have h2 := hf_eq t₀ ht₀T j₀
        have hnn_sum : 0 ≤ (z t₀).2 j₀ + w t₀ j₀ :=
          add_nonneg ((hz.2 t₀ (hT.trans ht₀T)).1 j₀).2 (hw_nn t₀ ht₀T j₀)
        have hquad_pos : 0 ≤ β j₀ * ((z t₀).2 j₀ + w t₀ j₀) /
            ((z t₀).1 j₀ + (z t₀).2 j₀) :=
          div_nonneg (mul_nonneg (hβ j₀).le hnn_sum) (hn_pos t₀ ht₀T j₀).le
        have hquad_neg : -(β j₀ * ((z t₀).2 j₀ + w t₀ j₀) /
            ((z t₀).1 j₀ + (z t₀).2 j₀)) * d t₀ j₀ ≥ 0 := by
          nlinarith [hd_val, hexp_pos]
        cases isLower
        · simp only [Bool.false_eq_true, ↓reduceIte] at h1
          have hsub : d t₀ = w t₀ - (z t₀).2 := by ext k; simp [d]
          have hmv : (migrationMatrix A *ᵥ d t₀) j₀ =
              (migrationMatrix A *ᵥ w t₀) j₀ - (migrationMatrix A *ᵥ (z t₀).2) j₀ := by
            rw [hsub, Matrix.mulVec_sub]; rfl
          have hsq : (w t₀ j₀) ^ 2 - ((z t₀).2 j₀) ^ 2 =
              ((z t₀).2 j₀ + w t₀ j₀) * d t₀ j₀ := by simp [d]; ring
          have hd'eq : d' t₀ j₀ = w' t₀ j₀ - (field β γ ν A (z t₀)).2 j₀ := by simp [d']
          have hdiff : (β j₀ * w t₀ j₀ - γ j₀ * w t₀ j₀ -
              β j₀ * (w t₀ j₀) ^ 2 / ((z t₀).1 j₀ + (z t₀).2 j₀) +
              ν * (migrationMatrix A *ᵥ w t₀) j₀) - (field β γ ν A (z t₀)).2 j₀ =
              (β j₀ - γ j₀) * d t₀ j₀ -
              (β j₀ * ((z t₀).2 j₀ + w t₀ j₀) / ((z t₀).1 j₀ + (z t₀).2 j₀)) * d t₀ j₀ +
              ν * (migrationMatrix A *ᵥ d t₀) j₀ := by
            rw [h2, hmv]
            have hdeq : d t₀ j₀ = w t₀ j₀ - (z t₀).2 j₀ := by simp [d]
            rw [hdeq]; ring
          linarith
        · simp only [↓reduceIte] at h1
          have hsub : d t₀ = (z t₀).2 - w t₀ := by ext k; simp [d]
          have hmv : (migrationMatrix A *ᵥ d t₀) j₀ =
              (migrationMatrix A *ᵥ (z t₀).2) j₀ - (migrationMatrix A *ᵥ w t₀) j₀ := by
            rw [hsub, Matrix.mulVec_sub]; rfl
          have hd'eq : d' t₀ j₀ = (field β γ ν A (z t₀)).2 j₀ - w' t₀ j₀ := by simp [d']
          have hdiff : (field β γ ν A (z t₀)).2 j₀ -
              (β j₀ * w t₀ j₀ - γ j₀ * w t₀ j₀ -
              β j₀ * (w t₀ j₀) ^ 2 / ((z t₀).1 j₀ + (z t₀).2 j₀) +
              ν * (migrationMatrix A *ᵥ w t₀) j₀) =
              (β j₀ - γ j₀) * d t₀ j₀ -
              (β j₀ * ((z t₀).2 j₀ + w t₀ j₀) / ((z t₀).1 j₀ + (z t₀).2 j₀)) * d t₀ j₀ +
              ν * (migrationMatrix A *ᵥ d t₀) j₀ := by
            rw [h2, hmv]
            have hdeq : d t₀ j₀ = (z t₀).2 j₀ - w t₀ j₀ := by simp [d]
            rw [hdeq]; ring
          linarith
      have hβle : β j₀ ≤ ∑ r, β r :=
        Finset.single_le_sum (f := β) (fun r _ => (hβ r).le) (Finset.mem_univ j₀)
      have hmv_nn : 0 ≤ ν * (migrationMatrix A *ᵥ d t₀) j₀ := by
        rw [migrationMatrix_mulVec_eq A hsymm (d t₀) j₀]
        exact mul_nonneg hν.le hsum_nn
      have hd_pos : 0 < d' t₀ j₀ + K * (ε * Real.exp (K * (t₀ - T))) := by
        nlinarith [hγ j₀, hd_val, hexp_pos, hβle, hderiv_ge, hmv_nn]
      have hderiv_exp : HasDerivWithinAt (fun s => ε * Real.exp (K * (s - T)))
          (K * (ε * Real.exp (K * (t₀ - T)))) (Set.Ici T) t₀ := by
        have h1 : HasDerivAt (fun s => K * (s - T)) K t₀ := by
          simpa using ((hasDerivAt_id t₀).sub_const T).const_mul K
        have h2 := h1.exp.const_mul ε
        convert h2.hasDerivWithinAt using 1
        ring
      have hd_np := deriv_nonpos_of_pos_on_Ico ht₀.1
        (fun t ht => hstrict t ht j₀) hj₀ ((hd_deriv t₀ ht₀T j₀).add hderiv_exp)
      linarith
    intro j
    exact hall T₁ ⟨hTT₁, le_rfl⟩ j
  intro t ht j
  have hd_nn : 0 ≤ d t j := by
    by_contra hlt
    push Not at hlt
    let ε : ℝ := -d t j / (2 * Real.exp (K * (t - T)))
    have hε : 0 < ε := div_pos (neg_pos.mpr hlt) (by positivity)
    have hpos := hd_ge t ht ε hε j
    have : ε * Real.exp (K * (t - T)) = -d t j / 2 := by
      simp only [ε]; field_simp
    linarith
  cases isLower <;> simp only [d, Bool.false_eq_true, ↓reduceIte] at hd_nn ⊢ <;> linarith

end Helpers

/-- **Unique globally stable SIS patch endemic state for positive common migration.** For finitely
many, nonempty patches, positive transmission and recovery rates, a symmetric irreducible
connectivity matrix, common migration rate `ν > 0`, and `R₀ > 1`, there is a unique normalized
endemic equilibrium with every infectious coordinate strictly positive. Forward solutions exist in
the feasible region for every initial state with some infection; the equilibrium is Lyapunov stable
relative to these states and attracts every such solution.

Total population is normalized to one, as in the disease-free state `(1/ℓ, 0)`.
The common migration rate is positive; allowing zero would disconnect the patch dynamics.
Initially empty patches use the continuous extension specified by `field`.
The library's positive-transfer convention gives `R₀ = R0 Λ (Γ - νD)`, which is
`ρ(-Λ (νD - Γ)⁻¹)` in the source's notation.

Sources: T. Yeo, "Stochastic and deterministic SIS patch model" (2020),
Proposition 3.1, Lemmas 3.1–3.3 and Theorem 3.3,
https://doi.org/10.48550/arXiv.2007.07583;
L. J. S. Allen, B. M. Bolker, Y. Lou and A. L. Nevai,
"Asymptotic profiles of the steady states for an SIS epidemic patch model",
SIAM J. Appl. Math. 67 (2007). -/
theorem exists_endemic_globallyStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (β γ : ι → ℝ) (ν : ℝ) (A : Matrix ι ι ℝ)
    (hβ : ∀ j, 0 < β j) (hγ : ∀ j, 0 < γ j) (hν : 0 < ν)
    (hsymm : A.transpose = A) (hirr : A.IsIrreducible)
    (hR0 : 1 < MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
      (Matrix.diagonal β) (Matrix.diagonal γ - ν • migrationMatrix A)) :
    ∃ e : (ι → ℝ) × (ι → ℝ), Feasible e ∧ (∀ j, 0 < e.2 j) ∧ field β γ ν A e = 0 ∧
      (∀ e' : (ι → ℝ) × (ι → ℝ), Feasible e' → e'.2 ≠ 0 →
        field β γ ν A e' = 0 → e' = e) ∧
      (∀ z₀ : (ι → ℝ) × (ι → ℝ), Feasible z₀ → z₀.2 ≠ 0 →
        ∃ z : ℝ → (ι → ℝ) × (ι → ℝ), z 0 = z₀ ∧
          IsSolution β γ ν A z) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ z : ℝ → (ι → ℝ) × (ι → ℝ),
        IsSolution β γ ν A z → (z 0).2 ≠ 0 → dist (z 0) e < δ →
            ∀ t, 0 ≤ t → dist (z t) e < ε) ∧
      ∀ z : ℝ → (ι → ℝ) × (ι → ℝ),
        IsSolution β γ ν A z → (z 0).2 ≠ 0 → Tendsto z atTop (𝓝 e) := by
  let N : ℝ := 1 / (Fintype.card ι : ℝ)
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hNpos : 0 < N := div_pos zero_lt_one (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨u, hu_bounds, hgu⟩ :=
    exists_reduced_equilibrium β γ ν A hβ hγ hν hsymm hirr hR0
  let e : (ι → ℝ) × (ι → ℝ) := (fun j => N * (1 - u j), fun j => N * u j)
  have he_feas : Feasible e := by
    refine ⟨fun j => ⟨mul_nonneg hNpos.le (by linarith [(hu_bounds j).2]),
      mul_nonneg hNpos.le (hu_bounds j).1.le⟩, ?_⟩
    have : ∀ j, e.1 j + e.2 j = N := fun j => by simp only [e]; ring
    simp_rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
    field_simp
  have he_pos : ∀ j, 0 < e.2 j := fun j => mul_pos hNpos (hu_bounds j).1
  have he_zero : field β γ ν A e = 0 := by
    have hmul_u : ∀ j, (migrationMatrix A *ᵥ (fun k => N * u k)) j =
        N * (migrationMatrix A *ᵥ u) j := fun j => by
      have : (fun k => N * u k) = N • u := rfl
      rw [this, Matrix.mulVec_smul]; rfl
    have hmul_s : ∀ j, (migrationMatrix A *ᵥ (fun k => N * (1 - u k))) j =
        -(N * (migrationMatrix A *ᵥ u) j) := by
      intro j
      have h1 : (fun k => N * (1 - u k)) = (fun _ => N) - (fun k => N * u k) := by
        ext k; simp only [Pi.sub_apply]; ring
      rw [h1, Matrix.mulVec_sub, migrationMatrix_mulVec_const A hsymm N, Pi.sub_apply,
        Pi.zero_apply, zero_sub, hmul_u j]
    have hNne : N ≠ 0 := hNpos.ne'
    ext j
    · simp only [field, e]
      rw [← migrationMatrix_mulVec_eq A hsymm (fun k => N * (1 - u k)) j, hmul_s j]
      have hsum : N * (1 - u j) + N * u j = N := by ring
      rw [hsum]
      have hgj := congr_fun hgu j
      simp only [reducedField, Pi.zero_apply] at hgj
      have hfac : -(β j * (N * (1 - u j)) * (N * u j) / N) + γ j * (N * u j) +
          ν * -(N * (migrationMatrix A *ᵥ u) j) = -N * (β j * u j * (1 - u j) - γ j * u j +
          ν * (migrationMatrix A *ᵥ u) j) := by
        field_simp [hNne]; ring
      rw [hfac, hgj, mul_zero]; rfl
    · simp only [field, e]
      rw [← migrationMatrix_mulVec_eq A hsymm (fun k => N * u k) j, hmul_u j]
      have hsum : N * (1 - u j) + N * u j = N := by ring
      rw [hsum]
      have hgj := congr_fun hgu j
      simp only [reducedField, Pi.zero_apply] at hgj
      have hfac : β j * (N * (1 - u j)) * (N * u j) / N - γ j * (N * u j) +
          ν * (N * (migrationMatrix A *ᵥ u) j) = N * (β j * u j * (1 - u j) - γ j * u j +
          ν * (migrationMatrix A *ᵥ u) j) := by
        field_simp [hNne]
      rw [hfac, hgj, mul_zero]; rfl
  -- Uniqueness of e
  have he_uniq : ∀ e' : (ι → ℝ) × (ι → ℝ), Feasible e' → e'.2 ≠ 0 →
      field β γ ν A e' = 0 → e' = e := by
    intro e' he'f he'ne he'0
    let n' : ι → ℝ := fun j => e'.1 j + e'.2 j
    have hn'D : migrationMatrix A *ᵥ n' = 0 := by
      ext j
      have h1 := congr_fun (congr_arg Prod.fst he'0) j
      have h2 := congr_fun (congr_arg Prod.snd he'0) j
      simp only [field] at h1 h2
      have h1' : -(β j * e'.1 j * e'.2 j / (e'.1 j + e'.2 j)) + γ j * e'.2 j +
          ν * ∑ k ∈ Finset.univ.erase j, (A k j * e'.1 k - A j k * e'.1 j) = 0 := h1
      have h2' : β j * e'.1 j * e'.2 j / (e'.1 j + e'.2 j) - γ j * e'.2 j +
          ν * ∑ k ∈ Finset.univ.erase j, (A k j * e'.2 k - A j k * e'.2 j) = 0 := h2
      have hadd : ν * (migrationMatrix A *ᵥ n') j = 0 := by
        rw [migrationMatrix_mulVec_eq A hsymm n' j]
        have hsum : ∑ k ∈ Finset.univ.erase j, (A k j * n' k - A j k * n' j) =
            (∑ k ∈ Finset.univ.erase j, (A k j * e'.1 k - A j k * e'.1 j)) +
            (∑ k ∈ Finset.univ.erase j, (A k j * e'.2 k - A j k * e'.2 j)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by simp only [n']; ring
        rw [hsum]
        linear_combination h1' + h2'
      exact (mul_eq_zero.mp hadd).resolve_left hν.ne'
    have hQ0 : ∑ j, ∑ k, A j k * (n' j - n' k) ^ 2 = 0 := by
      have hq := migrationMatrix_quadForm A hsymm n'
      simp only [hn'D, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hq
      linarith
    have hn'const := eq_const_of_quadForm_eq_zero hirr hQ0
    have hn'eq : ∀ j, n' j = N := by
      intro j
      have hsum : ∑ k : ι, n' k = (Fintype.card ι : ℝ) * n' j := by
        calc ∑ k : ι, n' k = ∑ _k : ι, n' j := Finset.sum_congr rfl fun k _ => hn'const k j
          _ = (Fintype.card ι : ℝ) * n' j := by simp
      have h1 := he'f.2
      change ∑ k : ι, n' k = 1 at h1
      rw [hsum] at h1
      simp only [N]
      field_simp at h1 ⊢
      linarith
    let u' : ι → ℝ := fun j => e'.2 j / N
    have hu'nn : ∀ j, 0 ≤ u' j := fun j => div_nonneg (he'f.1 j).2 hNpos.le
    have hu'ne : u' ≠ 0 := fun h0 => he'ne <| by
      ext j
      have := congr_fun h0 j
      simp only [u', Pi.zero_apply, div_eq_zero_iff] at this
      exact this.resolve_right hNpos.ne'
    have hgu' : reducedField β γ ν A u' = 0 := by
      ext j
      have h2 : β j * e'.1 j * e'.2 j / (e'.1 j + e'.2 j) - γ j * e'.2 j +
          ν * ∑ k ∈ Finset.univ.erase j, (A k j * e'.2 k - A j k * e'.2 j) = 0 :=
        congr_fun (congr_arg Prod.snd he'0) j
      rw [← migrationMatrix_mulVec_eq A hsymm e'.2 j] at h2
      have hNne : N ≠ 0 := hNpos.ne'
      have he'1 : e'.1 j = N * (1 - u' j) := by
        have := hn'eq j; simp only [n', u'] at this ⊢; field_simp [hNne]; linarith
      have he'2 : e'.2 j = N * u' j := by simp only [u']; field_simp [hNne]
      have hmv : (migrationMatrix A *ᵥ e'.2) j = N * (migrationMatrix A *ᵥ u') j := by
        have : e'.2 = N • u' := by ext k; simp [u', mul_div_cancel₀ _ hNne]
        rw [this, Matrix.mulVec_smul]; rfl
      rw [he'1, he'2, hmv] at h2
      have hdenom : N * (1 - u' j) + N * u' j = N := by ring
      rw [hdenom] at h2
      have hfac : N * reducedField β γ ν A u' j = 0 := by
        simp only [reducedField]
        have hrew : β j * (N * (1 - u' j)) * (N * u' j) / N - γ j * (N * u' j) +
            ν * (N * (migrationMatrix A *ᵥ u') j) =
            N * (β j * u' j * (1 - u' j) - γ j * u' j + ν * (migrationMatrix A *ᵥ u') j) := by
          field_simp [hNne]
        rw [← hrew]; exact h2
      exact (mul_eq_zero.mp hfac).resolve_left hNne
    have hu'pos := reduced_eq_pos_of_ne_zero β γ ν A hν hsymm hirr hu'nn hu'ne hgu'
    have hu'eq : u' = u := by
      ext j
      exact le_antisymm
        (reduced_eq_le_of_pos β γ ν A hβ hν hsymm hirr hu'pos (fun k => (hu_bounds k).1) hgu' hgu j)
        (reduced_eq_le_of_pos β γ ν A hβ hν hsymm hirr (fun k => (hu_bounds k).1) hu'pos hgu hgu' j)
    have hNne : N ≠ 0 := hNpos.ne'
    ext j
    · have := hn'eq j
      have hu'j : e'.2 j = N * u j := by
        have h := congr_fun hu'eq j; simp only [u'] at h
        rw [← h, mul_div_cancel₀ _ hNne]
      simp only [n', e] at this ⊢; linarith
    · have h := congr_fun hu'eq j; simp only [u', e] at h ⊢
      rw [← h, mul_div_cancel₀ _ hNne]
  -- Existence of solutions
  have hexist : ∀ z₀ : (ι → ℝ) × (ι → ℝ), Feasible z₀ → z₀.2 ≠ 0 →
      ∃ z : ℝ → (ι → ℝ) × (ι → ℝ), z 0 = z₀ ∧ IsSolution β γ ν A z :=
    fun z₀ hz₀ _ => exists_feasible_solution β γ ν A hγ hν hsymm hirr hz₀
  -- Helper: (M u)_j = β_j u_j^2, so for any constant c > 0 and α(t),
  -- M (α c u) - β/c (α c u)^2 = α (1 - α) c β u^2.
  have hMu_eq : ∀ j, β j * u j - γ j * u j + ν * (migrationMatrix A *ᵥ u) j =
      β j * (u j) ^ 2 := by
    intro j
    have hgj := congr_fun hgu j
    simp only [reducedField, Pi.zero_apply] at hgj
    linarith
  -- Lyapunov stability
  have hstab : ∀ ε > 0, ∃ δ > 0, ∀ z : ℝ → (ι → ℝ) × (ι → ℝ),
      IsSolution β γ ν A z → (z 0).2 ≠ 0 → dist (z 0) e < δ →
        ∀ t, 0 ≤ t → dist (z t) e < ε := by
    intro ε hε
    let η : ℝ := min (N / 2) (ε / 3)
    have hηpos : 0 < η := lt_min (half_pos hNpos) (by positivity)
    have hηN : η ≤ N / 2 := min_le_left _ _
    have hηε : η ≤ ε / 3 := min_le_right _ _
    obtain ⟨j_min, _, hjmin⟩ :=
      Finset.exists_min_image Finset.univ u Finset.univ_nonempty
    let u_min : ℝ := u j_min
    have humin_pos : 0 < u_min := (hu_bounds j_min).1
    let δ : ℝ := min (η * u_min) (η / (2 * Real.sqrt (Fintype.card ι : ℝ)))
    have hδpos : 0 < δ := lt_min (mul_pos hηpos humin_pos)
      (div_pos hηpos (by positivity))
    refine ⟨δ, hδpos, fun z hz _ hdist => ?_⟩
    obtain ⟨κ, hκpos, henergy⟩ := totalPop_energy_bounds hν hsymm hirr hz
    have hinit_n : ∑ j, ((z 0).1 j + (z 0).2 j - N) ^ 2 ≤ η ^ 2 := by
      have hcoord : ∀ j, |(z 0).1 j + (z 0).2 j - N| ≤ 2 * δ := by
        intro j
        have h1 : |(z 0).1 j - e.1 j| < δ := by
          have : dist (z 0).1 e.1 < δ := lt_of_le_of_lt (le_max_left _ _) (by rwa [← Prod.dist_eq])
          exact (dist_pi_lt_iff hδpos).mp this j
        have h2 : |(z 0).2 j - e.2 j| < δ := by
          have : dist (z 0).2 e.2 < δ := lt_of_le_of_lt (le_max_right _ _) (by rwa [← Prod.dist_eq])
          exact (dist_pi_lt_iff hδpos).mp this j
        have hesum : e.1 j + e.2 j = N := by simp only [e]; ring
        have : (z 0).1 j + (z 0).2 j - N = ((z 0).1 j - e.1 j) + ((z 0).2 j - e.2 j) := by linarith
        rw [this]
        linarith [abs_add_le ((z 0).1 j - e.1 j) ((z 0).2 j - e.2 j)]
      calc ∑ j, ((z 0).1 j + (z 0).2 j - N) ^ 2
          ≤ ∑ _j : ι, (2 * δ) ^ 2 := Finset.sum_le_sum fun j _ => by
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg ((z 0).1 j + (z 0).2 j - N), hcoord j])
              (hcoord j)
        _ = (Fintype.card ι : ℝ) * (2 * δ) ^ 2 := by simp
        _ ≤ η ^ 2 := by
            have hδle : δ ≤ η / (2 * Real.sqrt (Fintype.card ι : ℝ)) := min_le_right _ _
            have h2δ : 2 * δ ≤ η / Real.sqrt (Fintype.card ι : ℝ) := by
              have hsqpos : 0 < Real.sqrt (Fintype.card ι : ℝ) := by positivity
              rw [le_div_iff₀ (by positivity)] at hδle
              rw [le_div_iff₀ hsqpos]
              linarith
            have hsq : (2 * δ) ^ 2 ≤ η ^ 2 / (Fintype.card ι : ℝ) := by
              calc (2 * δ) ^ 2 ≤ (η / Real.sqrt (Fintype.card ι : ℝ)) ^ 2 :=
                    sq_le_sq' (by linarith [hδpos]) h2δ
                _ = η ^ 2 / (Fintype.card ι : ℝ) := by
                    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
            calc (Fintype.card ι : ℝ) * (2 * δ) ^ 2
                ≤ (Fintype.card ι : ℝ) * (η ^ 2 / (Fintype.card ι : ℝ)) :=
                  mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
              _ = η ^ 2 := by field_simp
    have hn_band : ∀ t, 0 ≤ t → ∀ j, N - η ≤ (z t).1 j + (z t).2 j ∧
        (z t).1 j + (z t).2 j ≤ N + η := by
      intro t ht j
      have hE := henergy t ht
      have hexp : Real.exp (-(ν * κ) * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_pos hν hκpos).le) ht)
      have hsq : ((z t).1 j + (z t).2 j - N) ^ 2 ≤ η ^ 2 := by
        have hsingle : ((z t).1 j + (z t).2 j - N) ^ 2 ≤
            ∑ k, ((z t).1 k + (z t).2 k - N) ^ 2 :=
          Finset.single_le_sum (f := fun k => ((z t).1 k + (z t).2 k - N) ^ 2)
            (fun k _ => sq_nonneg _) (Finset.mem_univ j)
        have hE0nn : 0 ≤ ∑ k, ((z 0).1 k + (z 0).2 k - N) ^ 2 :=
          Finset.sum_nonneg fun k _ => sq_nonneg _
        have hE_le : Real.exp (-(ν * κ) * t) * ∑ k, ((z 0).1 k + (z 0).2 k - N) ^ 2 ≤
            ∑ k, ((z 0).1 k + (z 0).2 k - N) ^ 2 :=
          mul_le_of_le_one_left hE0nn hexp
        linarith
      have habs : |(z t).1 j + (z t).2 j - N| ≤ η := by
        have := sq_le_sq.mp hsq
        rwa [abs_of_pos hηpos] at this
      exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
    have hn_pos : ∀ t, 0 ≤ t → ∀ j, 0 < (z t).1 j + (z t).2 j := fun t ht j => by
      linarith [(hn_band t ht j).1]
    have hinit_i : ∀ j, (N - η) * u j ≤ (z 0).2 j ∧ (z 0).2 j ≤ (N + η) * u j := by
      intro j
      have h2 : |(z 0).2 j - N * u j| < δ := by
        have : dist (z 0).2 e.2 < δ := lt_of_le_of_lt (le_max_right _ _) (by rwa [← Prod.dist_eq])
        exact (dist_pi_lt_iff hδpos).mp this j
      have hδu : δ ≤ η * u j := (min_le_left _ _).trans
        (mul_le_mul_of_nonneg_left (hjmin j (Finset.mem_univ j)) hηpos.le)
      exact ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩
    -- Constant subsolution (N - η) • u
    have hlow : ∀ t, 0 ≤ t → ∀ j, (N - η) * u j ≤ (z t).2 j := by
      have hcmp := infected_comparison hβ hγ hν hsymm hirr hz le_rfl hn_pos
        (w := fun _ j => (N - η) * u j) (w' := fun _ _ => 0)
        (fun _ _ j => mul_nonneg (by linarith) (hu_bounds j).1.le)
        (fun t _ j => hasDerivWithinAt_const t _ _)
        true (fun j => (hinit_i j).1) (fun t ht j => ?_)
      · simpa using hcmp
      · simp only [↓reduceIte]
        have hmv : (migrationMatrix A *ᵥ fun k => (N - η) * u k) j =
            (N - η) * (migrationMatrix A *ᵥ u) j := by
          have : (fun k => (N - η) * u k) = (N - η) • u := rfl
          rw [this, Matrix.mulVec_smul]; rfl
        rw [hmv]
        have hlin : β j * ((N - η) * u j) - γ j * ((N - η) * u j) +
            ν * ((N - η) * (migrationMatrix A *ᵥ u) j) = (N - η) * (β j * (u j) ^ 2) := by
          linear_combination (N - η) * hMu_eq j
        have hdiv_le : β j * ((N - η) * u j) ^ 2 / ((z t).1 j + (z t).2 j) ≤
            (N - η) * (β j * (u j) ^ 2) := by
          rw [div_le_iff₀ (hn_pos t ht j)]
          have h1 := (hn_band t ht j).1
          have hnn : 0 ≤ (N - η) * (β j * (u j) ^ 2) :=
            mul_nonneg (by linarith) (mul_nonneg (hβ j).le (sq_nonneg _))
          calc β j * ((N - η) * u j) ^ 2
              = (N - η) * (β j * (u j) ^ 2) * (N - η) := by ring
            _ ≤ (N - η) * (β j * (u j) ^ 2) * ((z t).1 j + (z t).2 j) :=
                mul_le_mul_of_nonneg_left h1 hnn
        linarith
    -- Constant supersolution (N + η) • u
    have hhigh : ∀ t, 0 ≤ t → ∀ j, (z t).2 j ≤ (N + η) * u j := by
      have hcmp := infected_comparison hβ hγ hν hsymm hirr hz le_rfl hn_pos
        (w := fun _ j => (N + η) * u j) (w' := fun _ _ => 0)
        (fun _ _ j => mul_nonneg (by linarith) (hu_bounds j).1.le)
        (fun t _ j => hasDerivWithinAt_const t _ _)
        false (fun j => (hinit_i j).2) (fun t ht j => ?_)
      · simpa using hcmp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hmv : (migrationMatrix A *ᵥ fun k => (N + η) * u k) j =
            (N + η) * (migrationMatrix A *ᵥ u) j := by
          have : (fun k => (N + η) * u k) = (N + η) • u := rfl
          rw [this, Matrix.mulVec_smul]; rfl
        rw [hmv]
        have hlin : β j * ((N + η) * u j) - γ j * ((N + η) * u j) +
            ν * ((N + η) * (migrationMatrix A *ᵥ u) j) = (N + η) * (β j * (u j) ^ 2) := by
          linear_combination (N + η) * hMu_eq j
        have hdiv_ge : (N + η) * (β j * (u j) ^ 2) ≤
            β j * ((N + η) * u j) ^ 2 / ((z t).1 j + (z t).2 j) := by
          rw [le_div_iff₀ (hn_pos t ht j)]
          have h2 := (hn_band t ht j).2
          have hnn : 0 ≤ (N + η) * (β j * (u j) ^ 2) :=
            mul_nonneg (by linarith) (mul_nonneg (hβ j).le (sq_nonneg _))
          calc (N + η) * (β j * (u j) ^ 2) * ((z t).1 j + (z t).2 j)
              ≤ (N + η) * (β j * (u j) ^ 2) * (N + η) := mul_le_mul_of_nonneg_left h2 hnn
            _ = β j * ((N + η) * u j) ^ 2 := by ring
        linarith
    intro t ht
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_pi_lt_iff hε]
      intro j
      rw [Real.dist_eq]
      have hlo := hlow t ht j
      have hhi := hhigh t ht j
      have hnb := hn_band t ht j
      have hu1 := (hu_bounds j).2
      have hu0 := (hu_bounds j).1
      have hdiff : (z t).1 j - e.1 j =
          ((z t).1 j + (z t).2 j - N) - ((z t).2 j - N * u j) := by simp only [e]; ring
      rw [hdiff]
      have habs_i : |(z t).2 j - N * u j| ≤ η := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have habs_n : |(z t).1 j + (z t).2 j - N| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |((z t).1 j + (z t).2 j - N) - ((z t).2 j - N * u j)|
          ≤ |(z t).1 j + (z t).2 j - N| + |(z t).2 j - N * u j| := abs_sub _ _
        _ ≤ η + η := add_le_add habs_n habs_i
        _ < ε := by linarith
    · rw [dist_pi_lt_iff hε]
      intro j
      rw [Real.dist_eq]
      have hlo := hlow t ht j
      have hhi := hhigh t ht j
      have hu1 := (hu_bounds j).2
      have hu0 := (hu_bounds j).1
      have habs_i : |(z t).2 j - e.2 j| ≤ η := abs_le.mpr ⟨by simp only [e]; nlinarith,
        by simp only [e]; nlinarith⟩
      linarith
  -- Global attractivity
  have hattr : ∀ z : ℝ → (ι → ℝ) × (ι → ℝ),
      IsSolution β γ ν A z → (z 0).2 ≠ 0 → Tendsto z atTop (𝓝 e) := by
    intro z hz hz0
    obtain ⟨κ, hκpos, henergy⟩ := totalPop_energy_bounds hν hsymm hirr hz
    obtain ⟨j_m, _, hjm⟩ :=
      Finset.exists_min_image Finset.univ (fun j => β j * u j) Finset.univ_nonempty
    let m_min : ℝ := β j_m * u j_m
    have hm_pos : 0 < m_min := mul_pos (hβ j_m) (hu_bounds j_m).1
    rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := min (N / 2) (ε / 4)
    have hηpos : 0 < η := lt_min (half_pos hNpos) (by positivity)
    have hηN : η ≤ N / 2 := min_le_left _ _
    have hηε : η ≤ ε / 4 := min_le_right _ _
    -- Find T ≥ 1 so that for all t ≥ T, |n_j(t) - N| ≤ η
    have hexp_lim : Tendsto (fun t => Real.exp (-(ν * κ) * t) *
        ∑ j, ((z 0).1 j + (z 0).2 j - N) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t => -(ν * κ) * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (mul_pos hν hκpos)) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).mul_const _
    obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hexp_lim) (η ^ 2) (sq_pos_of_pos hηpos)
    let T : ℝ := max 1 T₀
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hn_band : ∀ t, T ≤ t → ∀ j, N - η ≤ (z t).1 j + (z t).2 j ∧
        (z t).1 j + (z t).2 j ≤ N + η := by
      intro t ht j
      have hE := henergy t (hTpos.le.trans ht)
      have hbound := hT₀ t ((le_max_right 1 T₀).trans ht)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (Finset.sum_nonneg fun k _ => sq_nonneg _))] at hbound
      have hsingle : ((z t).1 j + (z t).2 j - N) ^ 2 ≤
          ∑ k, ((z t).1 k + (z t).2 k - N) ^ 2 :=
        Finset.single_le_sum (f := fun k => ((z t).1 k + (z t).2 k - N) ^ 2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      have habs : |(z t).1 j + (z t).2 j - N| ≤ η := by
        have := sq_le_sq.mp (hsingle.trans (hE.trans hbound.le))
        rwa [abs_of_pos hηpos] at this
      exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
    have hn_pos : ∀ t, T ≤ t → ∀ j, 0 < (z t).1 j + (z t).2 j := fun t ht j => by
      linarith [(hn_band t ht j).1]
    -- At t = T > 0, every infected coordinate is strictly positive
    have hiT_pos : ∀ j, 0 < (z T).2 j := infected_pos_of_pos hβ hγ hν hsymm hirr hz hz0 T hTpos
    -- Pick α₀ ∈ (0, 1) and α₁ > 1 sandwiching i(T)
    obtain ⟨j_lo, _, hjlo⟩ := Finset.exists_min_image Finset.univ
      (fun j => (z T).2 j / ((N - η) * u j)) Finset.univ_nonempty
    let α₀ : ℝ := min (1 / 2) ((z T).2 j_lo / ((N - η) * u j_lo))
    have hα₀_pos : 0 < α₀ := lt_min (by positivity)
      (div_pos (hiT_pos j_lo) (mul_pos (by linarith) (hu_bounds j_lo).1))
    have hα₀_lt1 : α₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    obtain ⟨j_hi, _, hjhi⟩ := Finset.exists_max_image Finset.univ
      (fun j => (z T).2 j / ((N + η) * u j)) Finset.univ_nonempty
    let α₁ : ℝ := max 2 ((z T).2 j_hi / ((N + η) * u j_hi))
    have hα₁_gt1 : 1 < α₁ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    -- Logistic subsolution α_low(t) = 1 / (1 + ((1 - α₀)/α₀) * exp(-m_min (t - T)))
    let C₀ : ℝ := (1 - α₀) / α₀
    have hC₀_pos : 0 < C₀ := div_pos (by linarith) hα₀_pos
    let α_low : ℝ → ℝ := fun t => 1 / (1 + C₀ * Real.exp (-m_min * (t - T)))
    have hα_low_bounds : ∀ t, 0 < α_low t ∧ α_low t < 1 := by
      intro t
      have hpos : 0 < C₀ * Real.exp (-m_min * (t - T)) := mul_pos hC₀_pos (Real.exp_pos _)
      exact ⟨div_pos zero_lt_one (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    have hα_low_T : α_low T = α₀ := by
      simp only [α_low, C₀, sub_self, mul_zero, Real.exp_zero, mul_one]
      have hα₀ne : α₀ ≠ 0 := hα₀_pos.ne'
      field_simp [hα₀ne]
      ring
    have hα_low_deriv : ∀ t, HasDerivAt α_low (m_min * α_low t * (1 - α_low t)) t := by
      intro t
      have hden_pos : 0 < 1 + C₀ * Real.exp (-m_min * (t - T)) := by
        have := mul_pos hC₀_pos (Real.exp_pos (-m_min * (t - T))); linarith
      have hd_den : HasDerivAt (fun s => 1 + C₀ * Real.exp (-m_min * (s - T)))
          (-m_min * (C₀ * Real.exp (-m_min * (t - T)))) t := by
        have hlin : HasDerivAt (fun s => -m_min * (s - T)) (-m_min) t := by
          simpa using ((hasDerivAt_id t).sub_const T).const_mul (-m_min)
        have h1 := (hlin.exp.const_mul C₀).const_add 1
        convert h1 using 1; ring
      have hd := HasDerivAt.div (hasDerivAt_const t (1 : ℝ)) hd_den hden_pos.ne'
      convert hd using 1
      simp only [α_low]
      field_simp [hden_pos.ne']
      ring
    -- Logistic supersolution α_high(t) = 1 / (1 - ((α₁ - 1)/α₁) * exp(-m_min (t - T)))
    let C₁ : ℝ := (α₁ - 1) / α₁
    have hC₁_pos : 0 < C₁ := div_pos (by linarith) (by linarith)
    have hC₁_lt1 : C₁ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    let α_high : ℝ → ℝ := fun t => 1 / (1 - C₁ * Real.exp (-m_min * (t - T)))
    have hα_high_den : ∀ t, T ≤ t → 0 < 1 - C₁ * Real.exp (-m_min * (t - T)) := by
      intro t ht
      have hexp : Real.exp (-m_min * (t - T)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hm_pos])
      nlinarith
    have hα_high_gt1 : ∀ t, T ≤ t → 1 < α_high t := by
      intro t ht
      have hden := hα_high_den t ht
      have hpos : 0 < C₁ * Real.exp (-m_min * (t - T)) := mul_pos hC₁_pos (Real.exp_pos _)
      exact (one_lt_div hden).mpr (by linarith)
    have hα_high_T : α_high T = α₁ := by
      simp only [α_high, C₁, sub_self, mul_zero, Real.exp_zero, mul_one]
      have hα₁ne : α₁ ≠ 0 := by linarith
      have hsub : 1 - (α₁ - 1) / α₁ = 1 / α₁ := by field_simp [hα₁ne]; ring
      rw [hsub, one_div_one_div]
    have hα_high_deriv : ∀ t, T ≤ t →
        HasDerivAt α_high (-m_min * α_high t * (α_high t - 1)) t := by
      intro t ht
      have hden_pos := hα_high_den t ht
      have hd_den : HasDerivAt (fun s => 1 - C₁ * Real.exp (-m_min * (s - T)))
          (m_min * (C₁ * Real.exp (-m_min * (t - T)))) t := by
        have hlin : HasDerivAt (fun s => -m_min * (s - T)) (-m_min) t := by
          simpa using ((hasDerivAt_id t).sub_const T).const_mul (-m_min)
        have h1 := (hasDerivAt_const t (1 : ℝ)).sub (hlin.exp.const_mul C₁)
        convert h1 using 1; ring
      have hd := HasDerivAt.div (hasDerivAt_const t (1 : ℝ)) hd_den hden_pos.ne'
      convert hd using 1
      set d : ℝ := 1 - C₁ * Real.exp (-m_min * (t - T))
      have hdne : d ≠ 0 := hden_pos.ne'
      have hce : C₁ * Real.exp (-m_min * (t - T)) = 1 - d := by simp only [d]; ring
      change -m_min * (1 / d) * (1 / d - 1) =
        (0 * d - 1 * (m_min * (C₁ * Real.exp (-m_min * (t - T))))) / d ^ 2
      rw [hce]
      field_simp [hdne]
      ring
    -- Apply lower comparison on [T, ∞)
    have hlow : ∀ t, T ≤ t → ∀ j, α_low t * (N - η) * u j ≤ (z t).2 j := by
      have hcmp := infected_comparison hβ hγ hν hsymm hirr hz hTpos.le hn_pos
        (w := fun t j => α_low t * (N - η) * u j)
        (w' := fun t j => m_min * α_low t * (1 - α_low t) * ((N - η) * u j))
        (fun t _ j =>
          mul_nonneg (mul_nonneg (hα_low_bounds t).1.le (by linarith)) (hu_bounds j).1.le)
        (fun t _ j => by
          have hfun : (fun s => α_low s * (N - η) * u j) =
              fun s => α_low s * ((N - η) * u j) := by ext s; ring
          rw [hfun]
          exact ((hα_low_deriv t).mul_const ((N - η) * u j)).hasDerivWithinAt)
        true (fun j => by
          simp only [↓reduceIte, hα_low_T]
          have hle : α₀ ≤ (z T).2 j / ((N - η) * u j) :=
            (min_le_right _ _).trans (hjlo j (Finset.mem_univ j))
          have hpos : 0 < (N - η) * u j := mul_pos (by linarith) (hu_bounds j).1
          rw [le_div_iff₀ hpos] at hle
          linarith)
        (fun t ht j => by
          simp only [↓reduceIte]
          have hmv : (migrationMatrix A *ᵥ fun k => α_low t * (N - η) * u k) j =
              (α_low t * (N - η)) * (migrationMatrix A *ᵥ u) j := by
            have : (fun k => α_low t * (N - η) * u k) = (α_low t * (N - η)) • u := rfl
            rw [this, Matrix.mulVec_smul]; rfl
          rw [hmv]
          have hlin : β j * (α_low t * (N - η) * u j) - γ j * (α_low t * (N - η) * u j) +
              ν * ((α_low t * (N - η)) * (migrationMatrix A *ᵥ u) j) =
              α_low t * (N - η) * (β j * (u j) ^ 2) := by
            linear_combination (α_low t * (N - η)) * hMu_eq j
          have hdiv_le : β j * (α_low t * (N - η) * u j) ^ 2 / ((z t).1 j + (z t).2 j) ≤
              (α_low t) ^ 2 * (N - η) * (β j * (u j) ^ 2) := by
            rw [div_le_iff₀ (hn_pos t ht j)]
            have h1 := (hn_band t ht j).1
            have hnn : 0 ≤ (α_low t) ^ 2 * (N - η) * (β j * (u j) ^ 2) :=
              mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
                (mul_nonneg (hβ j).le (sq_nonneg _))
            calc β j * (α_low t * (N - η) * u j) ^ 2
                = (α_low t) ^ 2 * (N - η) * (β j * (u j) ^ 2) * (N - η) := by ring
              _ ≤ (α_low t) ^ 2 * (N - η) * (β j * (u j) ^ 2) * ((z t).1 j + (z t).2 j) :=
                  mul_le_mul_of_nonneg_left h1 hnn
          have hmle : m_min ≤ β j * u j := hjm j (Finset.mem_univ j)
          have hfac_nn : 0 ≤ α_low t * (1 - α_low t) * ((N - η) * u j) :=
            mul_nonneg (mul_nonneg (hα_low_bounds t).1.le (by linarith [(hα_low_bounds t).2]))
              (mul_nonneg (by linarith) (hu_bounds j).1.le)
          have hstep : m_min * (α_low t * (1 - α_low t) * ((N - η) * u j)) ≤
              (β j * u j) * (α_low t * (1 - α_low t) * ((N - η) * u j)) :=
            mul_le_mul_of_nonneg_right hmle hfac_nn
          have heq1 : m_min * α_low t * (1 - α_low t) * ((N - η) * u j) =
              m_min * (α_low t * (1 - α_low t) * ((N - η) * u j)) := by ring
          have heq2 : (β j * u j) * (α_low t * (1 - α_low t) * ((N - η) * u j)) =
              α_low t * (N - η) * (β j * (u j) ^ 2) -
                (α_low t) ^ 2 * (N - η) * (β j * (u j) ^ 2) := by ring
          linarith)
      simpa using hcmp
    -- Apply upper comparison on [T, ∞)
    have hhigh : ∀ t, T ≤ t → ∀ j, (z t).2 j ≤ α_high t * (N + η) * u j := by
      have hcmp := infected_comparison hβ hγ hν hsymm hirr hz hTpos.le hn_pos
        (w := fun t j => α_high t * (N + η) * u j)
        (w' := fun t j => -m_min * α_high t * (α_high t - 1) * ((N + η) * u j))
        (fun t ht j => mul_nonneg (mul_nonneg (by linarith [hα_high_gt1 t ht]) (by linarith))
          (hu_bounds j).1.le)
        (fun t ht j => by
          have hfun : (fun s => α_high s * (N + η) * u j) =
              fun s => α_high s * ((N + η) * u j) := by ext s; ring
          rw [hfun]
          exact ((hα_high_deriv t ht).mul_const ((N + η) * u j)).hasDerivWithinAt)
        false (fun j => by
          simp only [Bool.false_eq_true, ↓reduceIte, hα_high_T]
          have hle : (z T).2 j / ((N + η) * u j) ≤ α₁ :=
            (hjhi j (Finset.mem_univ j)).trans (le_max_right _ _)
          have hpos : 0 < (N + η) * u j := mul_pos (by linarith) (hu_bounds j).1
          rw [div_le_iff₀ hpos] at hle
          linarith)
        (fun t ht j => by
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hmv : (migrationMatrix A *ᵥ fun k => α_high t * (N + η) * u k) j =
              (α_high t * (N + η)) * (migrationMatrix A *ᵥ u) j := by
            have : (fun k => α_high t * (N + η) * u k) = (α_high t * (N + η)) • u := rfl
            rw [this, Matrix.mulVec_smul]; rfl
          rw [hmv]
          have hlin : β j * (α_high t * (N + η) * u j) - γ j * (α_high t * (N + η) * u j) +
              ν * ((α_high t * (N + η)) * (migrationMatrix A *ᵥ u) j) =
              α_high t * (N + η) * (β j * (u j) ^ 2) := by
            linear_combination (α_high t * (N + η)) * hMu_eq j
          have hdiv_ge : (α_high t) ^ 2 * (N + η) * (β j * (u j) ^ 2) ≤
              β j * (α_high t * (N + η) * u j) ^ 2 / ((z t).1 j + (z t).2 j) := by
            rw [le_div_iff₀ (hn_pos t ht j)]
            have h2 := (hn_band t ht j).2
            have hnn : 0 ≤ (α_high t) ^ 2 * (N + η) * (β j * (u j) ^ 2) :=
              mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
                (mul_nonneg (hβ j).le (sq_nonneg _))
            calc (α_high t) ^ 2 * (N + η) * (β j * (u j) ^ 2) * ((z t).1 j + (z t).2 j)
                ≤ (α_high t) ^ 2 * (N + η) * (β j * (u j) ^ 2) * (N + η) :=
                  mul_le_mul_of_nonneg_left h2 hnn
              _ = β j * (α_high t * (N + η) * u j) ^ 2 := by ring
          have hmle : m_min ≤ β j * u j := hjm j (Finset.mem_univ j)
          have hfac_nn : 0 ≤ α_high t * (α_high t - 1) * ((N + η) * u j) :=
            mul_nonneg (mul_nonneg (by linarith [hα_high_gt1 t ht])
              (by linarith [hα_high_gt1 t ht])) (mul_nonneg (by linarith) (hu_bounds j).1.le)
          have hstep : m_min * (α_high t * (α_high t - 1) * ((N + η) * u j)) ≤
              (β j * u j) * (α_high t * (α_high t - 1) * ((N + η) * u j)) :=
            mul_le_mul_of_nonneg_right hmle hfac_nn
          have heq1 : -m_min * α_high t * (α_high t - 1) * ((N + η) * u j) =
              -(m_min * (α_high t * (α_high t - 1) * ((N + η) * u j))) := by ring
          have heq2 : (β j * u j) * (α_high t * (α_high t - 1) * ((N + η) * u j)) =
              (α_high t) ^ 2 * (N + η) * (β j * (u j) ^ 2) -
                α_high t * (N + η) * (β j * (u j) ^ 2) := by ring
          linarith)
      simpa using hcmp
    -- Both α_low(t) → 1 and α_high(t) → 1 as t → ∞
    have hexp_t : Tendsto (fun t => Real.exp (-m_min * (t - T))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t => -m_min * (t - T)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hm_pos)
          (tendsto_atTop_add_const_right atTop (-T) tendsto_id)
      exact Real.tendsto_exp_atBot.comp h1
    have hα_low_lim : Tendsto α_low atTop (𝓝 1) := by
      have hden : Tendsto (fun t => 1 + C₀ * Real.exp (-m_min * (t - T))) atTop (𝓝 1) := by
        simpa using (hexp_t.const_mul C₀).const_add 1
      have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero
      simpa [α_low, Pi.div_def] using hdiv
    have hα_high_lim : Tendsto α_high atTop (𝓝 1) := by
      have hden : Tendsto (fun t => 1 - C₁ * Real.exp (-m_min * (t - T))) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hexp_t.const_mul C₁)
      have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero
      simpa [α_high, Pi.div_def] using hdiv
    obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hα_low_lim) (η / (2 * N)) (by positivity)
    obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp hα_high_lim) (η / (2 * (N + η))) (by positivity)
    refine ⟨max T (max T₁ T₂), fun t ht => ?_⟩
    have htT : T ≤ t := (le_max_left _ _).trans ht
    have htT₁ : T₁ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
    have htT₂ : T₂ ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
    have hlo_close : 1 - η / (2 * N) < α_low t := by
      have := hT₁ t htT₁; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
    have hhi_close : α_high t < 1 + η / (2 * (N + η)) := by
      have := hT₂ t htT₂; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
    have hi_close : ∀ j, |(z t).2 j - N * u j| ≤ 2 * η := by
      intro j
      have hlo := hlow t htT j
      have hhi := hhigh t htT j
      have hu0 := (hu_bounds j).1
      have hu1 := (hu_bounds j).2
      have h1 : N - 2 * η ≤ α_low t * (N - η) := by
        have hmul : (1 - η / (2 * N)) * (N - η) ≤ α_low t * (N - η) :=
          mul_le_mul_of_nonneg_right hlo_close.le (by linarith)
        have hsimp : (1 - η / (2 * N)) * (N - η) = N - 3 / 2 * η + η ^ 2 / (2 * N) := by
          field_simp; ring
        have hsq : 0 ≤ η ^ 2 / (2 * N) := by positivity
        linarith
      have h2 : α_high t * (N + η) ≤ N + 2 * η := by
        have hmul : α_high t * (N + η) ≤ (1 + η / (2 * (N + η))) * (N + η) :=
          mul_le_mul_of_nonneg_right hhi_close.le (by linarith)
        have hsimp : (1 + η / (2 * (N + η))) * (N + η) = N + 3 / 2 * η := by
          have : N + η ≠ 0 := by linarith
          field_simp; ring
        linarith
      have hlo' : (N - 2 * η) * u j ≤ (z t).2 j :=
        (mul_le_mul_of_nonneg_right h1 hu0.le).trans hlo
      have hhi' : (z t).2 j ≤ (N + 2 * η) * u j :=
        hhi.trans (mul_le_mul_of_nonneg_right h2 hu0.le)
      have h2ηu : 2 * η * u j ≤ 2 * η := mul_le_of_le_one_right (by linarith) hu1.le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_pi_lt_iff hε]
      intro j
      rw [Real.dist_eq]
      have hnb := hn_band t htT j
      have habs_n : |(z t).1 j + (z t).2 j - N| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
      have hdiff : (z t).1 j - e.1 j =
          ((z t).1 j + (z t).2 j - N) - ((z t).2 j - N * u j) := by simp only [e]; ring
      rw [hdiff]
      calc |((z t).1 j + (z t).2 j - N) - ((z t).2 j - N * u j)|
          ≤ |(z t).1 j + (z t).2 j - N| + |(z t).2 j - N * u j| := abs_sub _ _
        _ ≤ η + 2 * η := add_le_add habs_n (hi_close j)
        _ < ε := by linarith
    · rw [dist_pi_lt_iff hε]
      intro j
      rw [Real.dist_eq]
      have := hi_close j
      change |(z t).2 j - N * u j| < ε
      linarith
  exact ⟨e, he_feas, he_pos, he_zero, he_uniq, hexist, hstab, hattr⟩

end WantedExt.Biology.SISPatchGlobalStabilityWanted
