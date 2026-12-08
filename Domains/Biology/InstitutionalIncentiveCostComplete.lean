/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.InstitutionalIncentiveCost
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Expected cost of institutional incentives in finite populations -/

@[expose] public section

namespace WantedExt.Biology.InstitutionalIncentiveCostWanted

open Filter Topology
open scoped ContDiff
open Domains.Biology.Dynamics.InstitutionalIncentiveCost

private lemma tendsto_sum_finset {α β : Type*} {l : Filter α} {s : Finset β}
    {f : β → α → ℝ} {a : β → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private def geomSum (N : ℕ) (q : ℝ) : ℝ :=
  ∑ t ∈ Finset.range N, q ^ t

private lemma geomSum_pos {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq : 0 < q) :
    0 < geomSum N q := by
  have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hle : q ^ 0 ≤ geomSum N q :=
    Finset.single_le_sum (fun t _ => pow_nonneg hq.le t) h0
  simpa using lt_of_lt_of_le zero_lt_one hle

private lemma geomSum_succ (N : ℕ) (q : ℝ) :
    geomSum (N + 1) q = geomSum N q + q ^ N :=
  Finset.sum_range_succ _ _

private lemma geomSum_succ' (N : ℕ) (q : ℝ) :
    geomSum (N + 1) q = 1 + q * geomSum N q := by
  unfold geomSum
  rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [pow_succ']

private lemma geomSum_one (N : ℕ) : geomSum N 1 = (N : ℝ) := by
  simp [geomSum]

private lemma one_add_mul_geomSum_pred {N : ℕ} (hN : 2 ≤ N) (q : ℝ) :
    (1 + q) * geomSum (N - 1) q = 2 * geomSum N q - (1 + q ^ (N - 1)) := by
  have h1 : geomSum N q = geomSum (N - 1) q + q ^ (N - 1) := by
    have := geomSum_succ (N - 1) q
    rwa [Nat.sub_add_cancel (by omega)] at this
  have h2 : geomSum N q = 1 + q * geomSum (N - 1) q := by
    have := geomSum_succ' (N - 1) q
    rwa [Nat.sub_add_cancel (by omega)] at this
  linarith

private lemma geomSum_le_one_add_mul {N : ℕ} (hN : 2 ≤ N) {q : ℝ} (hq : 0 < q) :
    geomSum N q ≤ (1 + q) * geomSum (N - 1) q := by
  have hge1 : 1 ≤ geomSum (N - 1) q := by
    unfold geomSum
    have h0 : 0 ∈ Finset.range (N - 1) := Finset.mem_range.mpr (by omega)
    simpa using Finset.single_le_sum (fun t _ => pow_nonneg hq.le t) h0
  have h2 : geomSum N q = 1 + q * geomSum (N - 1) q := by
    have := geomSum_succ' (N - 1) q
    rwa [Nat.sub_add_cancel (by omega)] at this
  linarith

private lemma two_mul_geomSum_le {N : ℕ} (hN : 2 ≤ N) {q : ℝ} (hq : 0 < q) :
    2 * geomSum N q ≤ (N : ℝ) * (1 + q ^ (N - 1)) := by
  have href : ∑ t ∈ Finset.range N, q ^ (N - 1 - t) = geomSum N q := by
    simpa [geomSum] using Finset.sum_range_reflect (fun t => q ^ t) N
  have hsum : 2 * geomSum N q = ∑ t ∈ Finset.range N, (q ^ t + q ^ (N - 1 - t)) := by
    rw [Finset.sum_add_distrib, href]
    unfold geomSum
    ring
  rw [hsum]
  calc
    ∑ t ∈ Finset.range N, (q ^ t + q ^ (N - 1 - t))
        ≤ ∑ _t ∈ Finset.range N, (1 + q ^ (N - 1)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have htN : t < N := Finset.mem_range.mp ht
          have hpow : q ^ t * q ^ (N - 1 - t) = q ^ (N - 1) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          have hprod : 0 ≤ (1 - q ^ t) * (1 - q ^ (N - 1 - t)) := by
            rcases le_or_gt q 1 with hq1 | hq1
            · exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hq.le hq1))
                (sub_nonneg.mpr (pow_le_one₀ hq.le hq1))
            · exact mul_nonneg_of_nonpos_of_nonpos
                (sub_nonpos.mpr (one_le_pow₀ hq1.le))
                (sub_nonpos.mpr (one_le_pow₀ hq1.le))
          linarith
    _ = (N : ℝ) * (1 + q ^ (N - 1)) := by simp; ring

private lemma harmonic_eq_sum_range (n : ℕ) :
    (harmonic n : ℝ) = ∑ m ∈ Finset.range n, ((m : ℝ) + 1)⁻¹ := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih =>
    rw [harmonic_succ, Rat.cast_add, ih, Finset.sum_range_succ]
    simp

private lemma coeff_pos {N : ℕ} (hN : 2 ≤ N) (i : Fin (N - 1)) :
    0 < ((i.val : ℝ) + 1) * ((N : ℝ) - ((i.val : ℝ) + 1)) / (N : ℝ) ^ 2 := by
  have h1 : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (N : ℝ) - ((i.val : ℝ) + 1) := by
    have : i.val + 1 < N := by omega
    have : ((i.val + 1 : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr this
    push_cast at this
    linarith
  have h3 : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  positivity

private lemma fermiStep_eq_true (N : ℕ) (β δ θ : ℝ) (i : Fin (N - 1)) :
    let q := Real.exp (-β * (δ + θ))
    fermiStep N β δ θ i true =
      (((i.val : ℝ) + 1) * ((N : ℝ) - ((i.val : ℝ) + 1)) / (N : ℝ) ^ 2) * (1 + q)⁻¹ := by
  simp only [fermiStep, ↓reduceIte, div_eq_mul_inv]

private lemma fermiStep_eq_false (N : ℕ) (β δ θ : ℝ) (i : Fin (N - 1)) :
    let q := Real.exp (-β * (δ + θ))
    fermiStep N β δ θ i false =
      (((i.val : ℝ) + 1) * ((N : ℝ) - ((i.val : ℝ) + 1)) / (N : ℝ) ^ 2) * (q * (1 + q)⁻¹) := by
  intro q
  have hq : 0 < q := Real.exp_pos _
  have hinv : Real.exp (β * (δ + θ)) = q⁻¹ := by
    simp only [q, ← Real.exp_neg]
    congr 1
    ring
  simp only [fermiStep, Bool.false_eq_true, ↓reduceIte, hinv]
  have h1q : 1 + q ≠ 0 := by positivity
  have h1qi : 1 + q⁻¹ ≠ 0 := by positivity
  field_simp [hq.ne', h1q, h1qi]
  ring

private lemma one_sub_transientMatrix_apply (N : ℕ) (β δ θ : ℝ) (i j : Fin (N - 1)) :
    let q := Real.exp (-β * (δ + θ))
    let c := ((i.val : ℝ) + 1) * ((N : ℝ) - ((i.val : ℝ) + 1)) / (N : ℝ) ^ 2
    (1 - transientMatrix N β δ θ) i j =
      c * (if i = j then 1
        else if j.val = i.val + 1 then -(1 + q)⁻¹
        else if i.val = j.val + 1 then -(q * (1 + q)⁻¹)
        else 0) := by
  intro q c
  have hq : 0 < q := Real.exp_pos _
  have h1q : 1 + q ≠ 0 := by positivity
  simp only [Matrix.sub_apply, Matrix.one_apply, transientMatrix]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, fermiStep_eq_true, fermiStep_eq_false]
    change 1 - (1 - c * (1 + q)⁻¹ - c * (q * (1 + q)⁻¹)) = c * 1
    field_simp [h1q]
    ring
  · simp only [hij, ↓reduceIte]
    by_cases hji : j.val = i.val + 1
    · simp only [hji, ↓reduceIte, fermiStep_eq_true]
      change 0 - c * (1 + q)⁻¹ = c * -(1 + q)⁻¹
      ring
    · simp only [hji, ↓reduceIte]
      by_cases hij' : i.val = j.val + 1
      · rw [ite_eq_left hij', ite_eq_left hij', fermiStep_eq_false]
        change 0 - c * (q * (1 + q)⁻¹) = c * -(q * (1 + q)⁻¹)
        ring
      · rw [ite_eq_right hij', ite_eq_right hij']
        ring

private lemma isUnit_det_one_sub_transientMatrix {N : ℕ} (hN : 2 ≤ N) (β δ θ : ℝ) :
    IsUnit (1 - transientMatrix N β δ θ).det := by
  set M := 1 - transientMatrix N β δ θ
  set q := Real.exp (-β * (δ + θ))
  have hq : 0 < q := Real.exp_pos _
  have h1q : 1 + q ≠ 0 := by positivity
  have hinj : Function.Injective (Matrix.toLin' M) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    let X : ℕ → ℝ := fun k => if hk : 1 ≤ k ∧ k ≤ N - 1 then x ⟨k - 1, by omega⟩ else 0
    have hX0 : X 0 = 0 := by simp [X]
    have hXN : X N = 0 := by simp [X, show ¬ (1 ≤ N ∧ N ≤ N - 1) by omega]
    have hXval : ∀ i : Fin (N - 1), X (i.val + 1) = x i := fun i => by
      simp [X, show 1 ≤ i.val + 1 ∧ i.val + 1 ≤ N - 1 by omega]
    have hrec : ∀ i : Fin (N - 1),
        X (i.val + 2) - X (i.val + 1) = q * (X (i.val + 1) - X i.val) := by
      intro i
      have hrow : (M.mulVec x) i = 0 := by
        simpa [Matrix.toLin'_apply] using congrFun hx i
      have hsum : (M.mulVec x) i =
          (((i.val : ℝ) + 1) * ((N : ℝ) - ((i.val : ℝ) + 1)) / (N : ℝ) ^ 2) *
            (X (i.val + 1) - (1 + q)⁻¹ * X (i.val + 2) - (q * (1 + q)⁻¹) * X i.val) := by
        rw [Matrix.mulVec, dotProduct]
        have hterm : ∀ j : Fin (N - 1),
            M i j * x j =
              (((i.val : ℝ) + 1) * ((N : ℝ) - ((i.val : ℝ) + 1)) / (N : ℝ) ^ 2) *
                ((if i = j then 1 else 0) * x j -
                  (if j.val = i.val + 1 then (1 + q)⁻¹ else 0) * x j -
                  (if i.val = j.val + 1 then q * (1 + q)⁻¹ else 0) * x j) := by
          intro j
          rw [show M i j = (1 - transientMatrix N β δ θ) i j from rfl,
            one_sub_transientMatrix_apply]
          by_cases hij : i = j
          · subst hij
            have h1 : ¬ (i.val = i.val + 1) := by omega
            rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h1, ite_eq_right h1]
            ring
          · by_cases hji : j.val = i.val + 1
            · have h2 : ¬ (i.val = j.val + 1) := by omega
              rw [ite_eq_right hij, ite_eq_right hij, ite_eq_left hji, ite_eq_left hji,
                ite_eq_right h2]
              ring
            · by_cases hij' : i.val = j.val + 1
              · rw [ite_eq_right hij, ite_eq_right hij, ite_eq_right hji, ite_eq_right hji,
                  ite_eq_left hij', ite_eq_left hij']
                ring
              · rw [ite_eq_right hij, ite_eq_right hij, ite_eq_right hji, ite_eq_right hji,
                  ite_eq_right hij', ite_eq_right hij']
                ring
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
        congr 1
        have hs1 : ∑ j : Fin (N - 1), (if i = j then (1 : ℝ) else 0) * x j = X (i.val + 1) := by
          simp [hXval]
        have hs2 : ∑ j : Fin (N - 1),
            (if j.val = i.val + 1 then (1 + q)⁻¹ else 0) * x j =
            (1 + q)⁻¹ * X (i.val + 2) := by
          by_cases hi : i.val + 1 < N - 1
          · let j0 : Fin (N - 1) := ⟨i.val + 1, hi⟩
            rw [Finset.sum_eq_single j0]
            · simp [j0, X, show 1 ≤ i.val + 2 ∧ i.val + 2 ≤ N - 1 by omega]
            · intro j _ hne
              have : j.val ≠ i.val + 1 := fun h => hne (Fin.ext h)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ j0) h
          · rw [Finset.sum_eq_zero]
            · simp only [X, dite_eq_right (show ¬ (1 ≤ i.val + 2 ∧ i.val + 2 ≤ N - 1) by omega),
                mul_zero]
            · intro j _
              have : j.val ≠ i.val + 1 := by omega
              simp [this]
        have hs3 : ∑ j : Fin (N - 1),
            (if i.val = j.val + 1 then q * (1 + q)⁻¹ else 0) * x j =
            q * (1 + q)⁻¹ * X i.val := by
          by_cases hi : 1 ≤ i.val
          · let j0 : Fin (N - 1) := ⟨i.val - 1, by omega⟩
            rw [Finset.sum_eq_single j0]
            · have hj0 : i.val = j0.val + 1 := by simp [j0]; omega
              rw [ite_eq_left hj0]
              simp only [X, dite_eq_left (show 1 ≤ i.val ∧ i.val ≤ N - 1 by omega), j0]
            · intro j _ hne
              have : i.val ≠ j.val + 1 := fun h => hne (Fin.ext (by simp [j0]; omega))
              simp [this]
            · intro h; exact absurd (Finset.mem_univ j0) h
          · rw [Finset.sum_eq_zero]
            · have hi0 : i.val = 0 := by omega
              simp [hi0, X]
            · intro j _
              have : i.val ≠ j.val + 1 := by omega
              simp [this]
        rw [hs1, hs2, hs3]
      rw [hsum] at hrow
      have hc : 0 < ((i.val : ℝ) + 1) * ((N : ℝ) - ((i.val : ℝ) + 1)) / (N : ℝ) ^ 2 :=
        coeff_pos hN i
      have hzero : X (i.val + 1) - (1 + q)⁻¹ * X (i.val + 2) - (q * (1 + q)⁻¹) * X i.val = 0 :=
        (mul_eq_zero.mp hrow).resolve_left hc.ne'
      have hmul := congrArg (fun t => (1 + q) * t) hzero
      field_simp [h1q] at hmul
      linarith
    have hdiff : ∀ k : ℕ, k < N → X (k + 1) - X k = q ^ k * X 1 := by
      intro k
      induction k with
      | zero => intro _; simp [hX0]
      | succ k ih =>
        intro hk
        have hstep := hrec ⟨k, by omega⟩
        have ihk := ih (by omega)
        simp only at hstep
        rw [hstep, ihk, pow_succ']
        ring
    have htele : X N - X 0 = geomSum N q * X 1 := by
      have h1 := Finset.sum_range_sub X N
      rw [← h1]
      unfold geomSum
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      exact hdiff k (Finset.mem_range.mp hk)
    rw [hXN, hX0, sub_self] at htele
    have hX1 : X 1 = 0 :=
      (mul_eq_zero.mp htele.symm).resolve_left (geomSum_pos (by omega) hq).ne'
    have hXall : ∀ k : ℕ, k ≤ N → X k = 0 := by
      intro k
      induction k with
      | zero => intro _; exact hX0
      | succ k ih =>
        intro hk
        have hd := hdiff k (by omega)
        rw [hX1, mul_zero, ih (by omega), sub_zero] at hd
        exact hd
    funext i
    rw [← hXval i]
    exact hXall (i.val + 1) (by omega)
  have hbij : Function.Bijective (Matrix.toLin' M) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin (N - 1) → ℝ) ≃ₗ[ℝ] (Fin (N - 1) → ℝ) :=
    LinearEquiv.ofBijective (Matrix.toLin' M) hbij
  let Minv : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hmul : M * Minv = 1 := by
    apply Matrix.toLin'.injective
    ext x i
    simp [Minv, Matrix.toLin'_mul, e]
  exact isUnit_iff_exists_inv.mpr ⟨Minv.det, by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩

private lemma fundamentalMatrix_first_add_last {N : ℕ} (hN : 2 ≤ N) (β δ θ : ℝ)
    (j : Fin (N - 1)) :
    let q := Real.exp (-β * (δ + θ))
    let first : Fin (N - 1) := ⟨0, by omega⟩
    let last : Fin (N - 1) := ⟨N - 2, by omega⟩
    let c := ((j.val : ℝ) + 1) * ((N : ℝ) - ((j.val : ℝ) + 1)) / (N : ℝ) ^ 2
    fundamentalMatrix N β δ θ first j + fundamentalMatrix N β δ θ last j =
      ((1 + q) * (geomSum (N - 1) q + q ^ (N - 2 - j.val)) / geomSum N q) / c := by
  intro q first last c
  set M := 1 - transientMatrix N β δ θ
  have hq : 0 < q := Real.exp_pos _
  have h1q : 1 + q ≠ 0 := by positivity
  have hSN : geomSum N q ≠ 0 := (geomSum_pos (by omega) hq).ne'
  let w : Fin (N - 1) → ℝ := fun i =>
    (1 + q) * (geomSum (N - 1) q + q ^ (N - 2 - i.val)) / geomSum N q
  let r : Fin (N - 1) → ℝ := fun i =>
    w i / (((i.val : ℝ) + 1) * ((N : ℝ) - ((i.val : ℝ) + 1)) / (N : ℝ) ^ 2)
  have hrM : Matrix.vecMul r M =
      fun k => (if k = first then (1 : ℝ) else 0) + (if k = last then 1 else 0) := by
    funext k
    rw [Matrix.vecMul, dotProduct]
    have hterm : ∀ i : Fin (N - 1),
        r i * M i k =
          (if i = k then w i else 0) -
          (if k.val = i.val + 1 then w i * (1 + q)⁻¹ else 0) -
          (if i.val = k.val + 1 then w i * (q * (1 + q)⁻¹) else 0) := by
      intro i
      have hci : (((i.val : ℝ) + 1) * ((N : ℝ) - ((i.val : ℝ) + 1)) / (N : ℝ) ^ 2) ≠ 0 :=
        (coeff_pos hN i).ne'
      simp only [r, M, one_sub_transientMatrix_apply]
      rw [← mul_assoc, div_mul_cancel₀ _ hci]
      by_cases hik : i = k
      · subst hik
        have h1 : ¬ (i.val = i.val + 1) := by omega
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h1, ite_eq_right h1]
        ring
      · by_cases hki : k.val = i.val + 1
        · have h2 : ¬ (i.val = k.val + 1) := by omega
          rw [ite_eq_right hik, ite_eq_right hik, ite_eq_left hki, ite_eq_left hki,
            ite_eq_right h2]
          ring
        · by_cases hik' : i.val = k.val + 1
          · rw [ite_eq_right hik, ite_eq_right hik, ite_eq_right hki, ite_eq_right hki,
              ite_eq_left hik', ite_eq_left hik']
            ring
          · rw [ite_eq_right hik, ite_eq_right hik, ite_eq_right hki, ite_eq_right hki,
              ite_eq_right hik', ite_eq_right hik']
            ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hs1 : ∑ i : Fin (N - 1), (if i = k then w i else 0) = w k := by simp
    have hs2 : ∑ i : Fin (N - 1), (if k.val = i.val + 1 then w i * (1 + q)⁻¹ else 0) =
        if hk : 1 ≤ k.val then w ⟨k.val - 1, by omega⟩ * (1 + q)⁻¹ else 0 := by
      by_cases hk : 1 ≤ k.val
      · simp only [hk, ↓reduceDIte]
        let i0 : Fin (N - 1) := ⟨k.val - 1, by omega⟩
        rw [Finset.sum_eq_single i0]
        · have hi0 : k.val = i0.val + 1 := by simp [i0]; omega
          rw [ite_eq_left hi0]
        · intro i _ hne
          have : k.val ≠ i.val + 1 := fun h => hne (Fin.ext (by simp [i0]; omega))
          simp [this]
        · intro h; exact absurd (Finset.mem_univ i0) h
      · simp only [hk, ↓reduceDIte]
        refine Finset.sum_eq_zero fun i _ => ?_
        have : k.val ≠ i.val + 1 := by omega
        simp [this]
    have hs3 : ∑ i : Fin (N - 1), (if i.val = k.val + 1 then w i * (q * (1 + q)⁻¹) else 0) =
        if hk : k.val + 1 < N - 1 then w ⟨k.val + 1, hk⟩ * (q * (1 + q)⁻¹) else 0 := by
      by_cases hk : k.val + 1 < N - 1
      · simp only [hk, ↓reduceDIte]
        let i0 : Fin (N - 1) := ⟨k.val + 1, hk⟩
        rw [Finset.sum_eq_single i0]
        · simp [i0]
        · intro i _ hne
          have : i.val ≠ k.val + 1 := fun h => hne (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ i0) h
      · simp only [hk, ↓reduceDIte]
        refine Finset.sum_eq_zero fun i _ => ?_
        have : i.val ≠ k.val + 1 := by omega
        simp [this]
    rw [hs1, hs2, hs3]
    have hSN1 : geomSum N q = geomSum (N - 1) q + q ^ (N - 1) := by
      have := geomSum_succ (N - 1) q
      rwa [Nat.sub_add_cancel (by omega)] at this
    have hSN2 : geomSum N q = 1 + q * geomSum (N - 1) q := by
      have := geomSum_succ' (N - 1) q
      rwa [Nat.sub_add_cancel (by omega)] at this
    by_cases hk0 : k.val = 0 <;> by_cases hkl : k.val = N - 2
    · have hk_first : k = first := Fin.ext hk0
      have hk_last : k = last := Fin.ext hkl
      have hN2 : N = 2 := by omega
      rw [dite_eq_right (show ¬ (1 ≤ k.val) by omega),
        dite_eq_right (show ¬ (k.val + 1 < N - 1) by omega),
        ite_eq_left hk_first, ite_eq_left hk_last]
      simp only [sub_zero, w, hk0]
      subst hN2
      simp only [geomSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        pow_zero, pow_one, zero_add]
      field_simp [h1q]
      ring
    · have hk_first : k = first := Fin.ext hk0
      have hk_nlast : k ≠ last := fun h => hkl (congrArg Fin.val h)
      have hlt : k.val + 1 < N - 1 := by omega
      rw [dite_eq_right (show ¬ (1 ≤ k.val) by omega), dite_eq_left hlt,
        ite_eq_left hk_first, ite_eq_right hk_nlast]
      simp only [sub_zero, add_zero, w, hk0, Nat.sub_zero]
      have hpow : q * q ^ (N - 2 - (0 + 1)) = q ^ (N - 2) := by
        rw [← pow_succ', show N - 2 - 1 + 1 = N - 2 by omega]
      have hpow2 : q * q ^ (N - 2) = q ^ (N - 1) := by
        rw [← pow_succ', show N - 2 + 1 = N - 1 by omega]
      field_simp [h1q, hSN]
      nlinarith [hSN1, hpow, hpow2]
    · have hk_nfirst : k ≠ first := fun h => hk0 (congrArg Fin.val h)
      have hk_last : k = last := Fin.ext hkl
      have hge : 1 ≤ k.val := by omega
      have hnlt : ¬ (k.val + 1 < N - 1) := by omega
      rw [dite_eq_left hge, dite_eq_right hnlt, ite_eq_right hk_nfirst, ite_eq_left hk_last]
      simp only [sub_zero, zero_add, w]
      have he1 : N - 2 - k.val = 0 := by omega
      have he2 : N - 2 - (k.val - 1) = 1 := by omega
      rw [he1, he2, pow_zero, pow_one]
      field_simp [h1q, hSN]
      linarith [hSN2]
    · have hk_nfirst : k ≠ first := fun h => hk0 (congrArg Fin.val h)
      have hk_nlast : k ≠ last := fun h => hkl (congrArg Fin.val h)
      have hge : 1 ≤ k.val := by omega
      have hlt : k.val + 1 < N - 1 := by omega
      rw [dite_eq_left hge, dite_eq_left hlt, ite_eq_right hk_nfirst, ite_eq_right hk_nlast]
      simp only [add_zero, w]
      have hp1 : q ^ (N - 2 - (k.val - 1)) = q * q ^ (N - 2 - k.val) := by
        rw [← pow_succ', show N - 2 - k.val + 1 = N - 2 - (k.val - 1) by omega]
      have hp2 : q * q ^ (N - 2 - (k.val + 1)) = q ^ (N - 2 - k.val) := by
        rw [← pow_succ', show N - 2 - (k.val + 1) + 1 = N - 2 - k.val by omega]
      field_simp [h1q, hSN]
      nlinarith [hp1, hp2]
  have hunit : IsUnit M.det := isUnit_det_one_sub_transientMatrix hN β δ θ
  have hMF : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hunit
  have hvec : Matrix.vecMul (Matrix.vecMul r M) M⁻¹ = r := by
    rw [Matrix.vecMul_vecMul, hMF, Matrix.vecMul_one]
  have hj := congrFun hvec j
  rw [hrM] at hj
  have hsum : Matrix.vecMul
      (fun k => (if k = first then (1 : ℝ) else 0) + (if k = last then 1 else 0)) M⁻¹ j =
      M⁻¹ first j + M⁻¹ last j := by
    simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
  rw [hsum] at hj
  simpa [fundamentalMatrix, M, r, w, c] using hj

private lemma expectedCost_eq (reward : Bool) {N : ℕ} (hN : 2 ≤ N) (β δ θ : ℝ) :
    let q := Real.exp (-β * (δ + θ))
    expectedCost reward N β δ θ =
      (N : ℝ) ^ 2 * θ / 2 *
        ((1 + q) * geomSum (N - 1) q / geomSum N q * (harmonic (N - 1) : ℝ) +
          (1 + q) / geomSum N q *
            ∑ m ∈ Finset.range (N - 1),
              (if reward then q ^ m else q ^ (N - 2 - m)) / ((m : ℝ) + 1)) := by
  intro q
  simp only [expectedCost, hN, ↓reduceDIte]
  have hterm : ∀ i : Fin (N - 1),
      (fundamentalMatrix N β δ θ ⟨0, by omega⟩ i +
          fundamentalMatrix N β δ θ ⟨N - 2, by omega⟩ i) / 2 *
        (if reward then (i.val : ℝ) + 1 else (N : ℝ) - ((i.val : ℝ) + 1)) =
      (N : ℝ) ^ 2 / 2 * ((1 + q) / geomSum N q) *
        ((geomSum (N - 1) q + q ^ (N - 2 - i.val)) /
          (if reward then (N : ℝ) - ((i.val : ℝ) + 1) else (i.val : ℝ) + 1)) := by
    intro i
    rw [fundamentalMatrix_first_add_last hN β δ θ i]
    have h1 : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (N : ℝ) - ((i.val : ℝ) + 1) := by
      have : ((i.val + 1 : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
      push_cast at this
      linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    cases reward
    · simp only [Bool.false_eq_true, ↓reduceIte, q]
      field_simp [h1.ne', h2.ne', hNpos.ne']
    · simp only [↓reduceIte, q]
      field_simp [h1.ne', h2.ne', hNpos.ne']
  simp_rw [hterm, ← Finset.mul_sum]
  have hsplit : ∑ i : Fin (N - 1),
      (geomSum (N - 1) q + q ^ (N - 2 - i.val)) /
        (if reward then (N : ℝ) - ((i.val : ℝ) + 1) else (i.val : ℝ) + 1) =
      geomSum (N - 1) q * (harmonic (N - 1) : ℝ) +
        ∑ m ∈ Finset.range (N - 1),
          (if reward then q ^ m else q ^ (N - 2 - m)) / ((m : ℝ) + 1) := by
    simp_rw [add_div, Finset.sum_add_distrib]
    cases reward
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Fin.sum_univ_eq_sum_range (fun m => geomSum (N - 1) q / ((m : ℝ) + 1)) (N - 1),
        Fin.sum_univ_eq_sum_range (fun m => q ^ (N - 2 - m) / ((m : ℝ) + 1)) (N - 1),
        harmonic_eq_sum_range]
      simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
    · simp only [↓reduceIte]
      have hsub : ∀ m ∈ Finset.range (N - 1),
          (N : ℝ) - ((m : ℝ) + 1) = (((N - 2 - m : ℕ) : ℝ) + 1) := by
        intro m hm
        have hm' : m < N - 1 := Finset.mem_range.mp hm
        have : N = (N - 2 - m) + 1 + (m + 1) := by omega
        have hcast : (N : ℝ) = ((N - 2 - m : ℕ) : ℝ) + 1 + ((m : ℝ) + 1) := by
          exact_mod_cast this
        linarith
      rw [Fin.sum_univ_eq_sum_range
            (fun m => geomSum (N - 1) q / ((N : ℝ) - ((m : ℝ) + 1))) (N - 1),
        Fin.sum_univ_eq_sum_range
            (fun m => q ^ (N - 2 - m) / ((N : ℝ) - ((m : ℝ) + 1))) (N - 1)]
      have hsA : ∑ m ∈ Finset.range (N - 1),
          geomSum (N - 1) q / ((N : ℝ) - ((m : ℝ) + 1)) =
          geomSum (N - 1) q * (harmonic (N - 1) : ℝ) := by
        rw [Finset.sum_congr rfl fun m hm => by rw [hsub m hm]]
        have href := Finset.sum_range_reflect
          (fun m => geomSum (N - 1) q / ((m : ℝ) + 1)) (N - 1)
        have hcongr : ∑ m ∈ Finset.range (N - 1),
            geomSum (N - 1) q / (((N - 2 - m : ℕ) : ℝ) + 1) =
            ∑ m ∈ Finset.range (N - 1),
              geomSum (N - 1) q / (((N - 1 - 1 - m : ℕ) : ℝ) + 1) :=
          Finset.sum_congr rfl fun m _ => by
            have : N - 2 - m = N - 1 - 1 - m := by omega
            rw [this]
        rw [hcongr, href, harmonic_eq_sum_range]
        simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
      have hsB : ∑ m ∈ Finset.range (N - 1),
          q ^ (N - 2 - m) / ((N : ℝ) - ((m : ℝ) + 1)) =
          ∑ m ∈ Finset.range (N - 1), q ^ m / ((m : ℝ) + 1) := by
        rw [Finset.sum_congr rfl fun m hm => by rw [hsub m hm]]
        have href := Finset.sum_range_reflect (fun m => q ^ m / ((m : ℝ) + 1)) (N - 1)
        have hcongr : ∑ m ∈ Finset.range (N - 1),
            q ^ (N - 2 - m) / (((N - 2 - m : ℕ) : ℝ) + 1) =
            ∑ m ∈ Finset.range (N - 1),
              q ^ (N - 1 - 1 - m) / (((N - 1 - 1 - m : ℕ) : ℝ) + 1) :=
          Finset.sum_congr rfl fun m _ => by
            have : N - 2 - m = N - 1 - 1 - m := by omega
            rw [this]
        rw [hcongr, href]
      rw [hsA, hsB]
  rw [hsplit]
  ring

private lemma tendsto_ratio_geomSum {q : ℕ → ℝ} {qLim : ℝ}
    (hqpos : ∀ N, 0 < q N) (hq : Tendsto q atTop (𝓝 qLim)) (hqLim : 0 < qLim) :
    Tendsto (fun N : ℕ => (1 + q N) * geomSum (N - 1) (q N) / geomSum N (q N))
      atTop (𝓝 (1 + min qLim qLim⁻¹)) := by
  rcases lt_trichotomy qLim 1 with hlt | rfl | hgt
  · have hmin : min qLim qLim⁻¹ = qLim := by
      have h1 : 1 ≤ qLim⁻¹ := (one_le_inv₀ hqLim).mpr hlt.le
      exact min_eq_left (by linarith)
    rw [hmin]
    set r := (qLim + 1) / 2 with hr_def
    have hr0 : 0 ≤ r := by linarith [hr_def]
    have hr1 : r < 1 := by linarith [hr_def]
    have hq_ev : ∀ᶠ N in atTop, q N < r := hq.eventually (gt_mem_nhds (by linarith [hr_def]))
    have hpow_zero : Tendsto (fun N : ℕ => q N ^ (N - 1) / geomSum N (q N)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1 |>.comp
        (tendsto_sub_atTop_nat 1))
      · filter_upwards [eventually_ge_atTop 2] with N hN
        exact div_nonneg (pow_nonneg (hqpos N).le _) (geomSum_pos (by omega) (hqpos N)).le
      · filter_upwards [eventually_ge_atTop 2, hq_ev] with N hN hqr
        have hge1 : 1 ≤ geomSum N (q N) := by
          unfold geomSum
          have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
          simpa using Finset.single_le_sum (fun t _ => pow_nonneg (hqpos N).le t) h0
        calc
          q N ^ (N - 1) / geomSum N (q N) ≤ q N ^ (N - 1) :=
            div_le_self (pow_nonneg (hqpos N).le _) hge1
          _ ≤ r ^ (N - 1) := pow_le_pow_left₀ (hqpos N).le hqr.le _
    have hratio : Tendsto (fun N : ℕ => geomSum (N - 1) (q N) / geomSum N (q N))
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun N : ℕ => 1 - q N ^ (N - 1) / geomSum N (q N)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hpow_zero
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hSN : geomSum N (q N) ≠ 0 := (geomSum_pos (by omega) (hqpos N)).ne'
      have hs : geomSum N (q N) = geomSum (N - 1) (q N) + q N ^ (N - 1) := by
        have := geomSum_succ (N - 1) (q N)
        rwa [Nat.sub_add_cancel (by omega)] at this
      field_simp [hSN]
      linarith
    have hmul := ((tendsto_const_nhds (x := (1 : ℝ))).add hq).mul hratio
    simpa [mul_div_assoc] using hmul
  · simp only [inv_one, min_self]
    have hzero : Tendsto (fun N : ℕ => (1 + q N ^ (N - 1)) / geomSum N (q N)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε)
      have hKpos : 1 ≤ K := by
        have : (0 : ℝ) < 4 / ε := by positivity
        have : (0 : ℝ) < (K : ℝ) := this.trans hK
        exact Nat.succ_le_of_lt (Nat.cast_pos.mp this)
      have hsum_pos : Tendsto (fun N : ℕ => ∑ t ∈ Finset.range K, q N ^ t) atTop (𝓝 (K : ℝ)) := by
        have := tendsto_sum_finset (s := Finset.range K) fun t _ => hq.pow t
        simpa using this
      have hsum_inv : Tendsto (fun N : ℕ => ∑ t ∈ Finset.range K, (q N)⁻¹ ^ t)
          atTop (𝓝 (K : ℝ)) := by
        have hqi : Tendsto (fun N : ℕ => (q N)⁻¹) atTop (𝓝 1) := by
          simpa using hq.inv₀ one_ne_zero
        have := tendsto_sum_finset (s := Finset.range K) fun t _ => hqi.pow t
        simpa using this
      have hev1 : ∀ᶠ N in atTop, (K : ℝ) / 2 < ∑ t ∈ Finset.range K, q N ^ t :=
        hsum_pos.eventually (lt_mem_nhds (by
          have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
          linarith))
      have hev2 : ∀ᶠ N in atTop, (K : ℝ) / 2 < ∑ t ∈ Finset.range K, (q N)⁻¹ ^ t :=
        hsum_inv.eventually (lt_mem_nhds (by
          have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
          linarith))
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev1.and (hev2.and (eventually_ge_atTop (K + 2))))
      refine ⟨N₀, fun N hN => ?_⟩
      obtain ⟨h1, h2, hNK⟩ := hN₀ N hN
      have hSNpos : 0 < geomSum N (q N) := geomSum_pos (by omega) (hqpos N)
      have hnonneg : 0 ≤ (1 + q N ^ (N - 1)) / geomSum N (q N) :=
        div_nonneg (by have := (hqpos N).le; positivity) hSNpos.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
      have hbound : (1 + q N ^ (N - 1)) / geomSum N (q N) < 4 / (K : ℝ) := by
        have hK2pos : (0 : ℝ) < (K : ℝ) / 2 := by
          have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
          linarith
        rcases le_or_gt (q N) 1 with hq1 | hq1
        · have hnum : 1 + q N ^ (N - 1) ≤ 2 := by
            have := pow_le_one₀ (hqpos N).le hq1 (n := N - 1)
            linarith
          have hden : ∑ t ∈ Finset.range K, q N ^ t ≤ geomSum N (q N) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by omega)) (fun t _ _ => pow_nonneg (hqpos N).le t)
          have hden' : (K : ℝ) / 2 < geomSum N (q N) := h1.trans_le hden
          calc
            (1 + q N ^ (N - 1)) / geomSum N (q N)
                ≤ 2 / geomSum N (q N) := div_le_div_of_nonneg_right hnum hSNpos.le
            _ < 2 / ((K : ℝ) / 2) := div_lt_div_of_pos_left two_pos hK2pos hden'
            _ = 4 / (K : ℝ) := by ring
        · have hqNpos : 0 < q N ^ (N - 1) := pow_pos (hqpos N) _
          have hnum : 1 + q N ^ (N - 1) ≤ 2 * q N ^ (N - 1) := by
            have := one_le_pow₀ hq1.le (n := N - 1)
            linarith
          have hden : q N ^ (N - 1) * ∑ t ∈ Finset.range K, (q N)⁻¹ ^ t ≤ geomSum N (q N) := by
            have href : geomSum N (q N) = ∑ t ∈ Finset.range N, q N ^ (N - 1 - t) := by
              simpa [geomSum] using (Finset.sum_range_reflect (fun t => q N ^ t) N).symm
            rw [href, Finset.mul_sum]
            have heq : ∀ t ∈ Finset.range K,
                q N ^ (N - 1) * (q N)⁻¹ ^ t = q N ^ (N - 1 - t) := by
              intro t ht
              have htK : t < K := Finset.mem_range.mp ht
              rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_pos (hqpos N) t).ne', ← pow_add,
                Nat.sub_add_cancel (by omega)]
            rw [Finset.sum_congr rfl heq]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by omega)) (fun t _ _ => pow_nonneg (hqpos N).le _)
          have hden' : q N ^ (N - 1) * ((K : ℝ) / 2) < geomSum N (q N) :=
            (mul_lt_mul_of_pos_left h2 hqNpos).trans_le hden
          calc
            (1 + q N ^ (N - 1)) / geomSum N (q N)
                ≤ (2 * q N ^ (N - 1)) / geomSum N (q N) :=
                  div_le_div_of_nonneg_right hnum hSNpos.le
            _ < (2 * q N ^ (N - 1)) / (q N ^ (N - 1) * ((K : ℝ) / 2)) :=
                  div_lt_div_of_pos_left (by positivity) (by positivity) hden'
            _ = 4 / (K : ℝ) := by field_simp [hqNpos.ne']; ring
      have h4K : 4 / (K : ℝ) < ε := by
        have hKpos' : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_lt_iff₀ hKpos']
        rw [div_lt_iff₀ hε] at hK
        linarith
      exact hbound.trans h4K
    have hlim : Tendsto (fun N : ℕ => 2 - (1 + q N ^ (N - 1)) / geomSum N (q N))
        atTop (𝓝 (1 + 1)) := by
      have hsub := tendsto_const_nhds (x := (2 : ℝ)) |>.sub hzero
      rwa [show (2 : ℝ) - 0 = 1 + 1 by norm_num] at hsub
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hSN : geomSum N (q N) ≠ 0 := (geomSum_pos (by omega) (hqpos N)).ne'
    rw [one_add_mul_geomSum_pred hN, sub_div, mul_div_cancel_right₀ _ hSN]
  · have hmin : min qLim qLim⁻¹ = qLim⁻¹ := min_eq_right
      ((inv_lt_one_of_one_lt₀ hgt).le.trans hgt.le)
    rw [hmin]
    set r := (1 + qLim) / 2 with hr_def
    have hr1 : 1 < r := by linarith [hr_def]
    have hinv_r0 : 0 ≤ r⁻¹ := by positivity
    have hinv_r1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
    have hq_ev : ∀ᶠ N in atTop, r < q N := hq.eventually (lt_mem_nhds (by linarith [hr_def]))
    have hinv_zero : Tendsto (fun N : ℕ => (geomSum N (q N))⁻¹) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_r0 hinv_r1 |>.comp
        (tendsto_sub_atTop_nat 1))
      · filter_upwards [eventually_ge_atTop 2] with N hN
        exact inv_nonneg.mpr (geomSum_pos (by omega) (hqpos N)).le
      · filter_upwards [eventually_ge_atTop 2, hq_ev] with N hN hqr
        have hge : q N ^ (N - 1) ≤ geomSum N (q N) :=
          Finset.single_le_sum (fun t _ => pow_nonneg (hqpos N).le t)
            (Finset.mem_range.mpr (by omega))
        have hrpow : r ^ (N - 1) ≤ q N ^ (N - 1) :=
          pow_le_pow_left₀ (by linarith) hqr.le _
        have hrpos : 0 < r ^ (N - 1) := pow_pos (by linarith) _
        simp only [Function.comp_apply, inv_pow]
        exact inv_anti₀ hrpos (hrpow.trans hge)
    have hratio : Tendsto (fun N : ℕ => geomSum (N - 1) (q N) / geomSum N (q N))
        atTop (𝓝 qLim⁻¹) := by
      have h1 : Tendsto (fun N : ℕ => (q N)⁻¹ * (1 - (geomSum N (q N))⁻¹))
          atTop (𝓝 (qLim⁻¹ * (1 - 0))) :=
        (hq.inv₀ hqLim.ne').mul (tendsto_const_nhds.sub hinv_zero)
      rw [sub_zero, mul_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hSN : geomSum N (q N) ≠ 0 := (geomSum_pos (by omega) (hqpos N)).ne'
      have hs : geomSum N (q N) = 1 + q N * geomSum (N - 1) (q N) := by
        have := geomSum_succ' (N - 1) (q N)
        rwa [Nat.sub_add_cancel (by omega)] at this
      field_simp [hSN, (hqpos N).ne']
      linarith
    have hmul := ((tendsto_const_nhds (x := (1 : ℝ))).add hq).mul hratio
    have hsimp : (1 + qLim) * qLim⁻¹ = 1 + qLim⁻¹ := by
      field_simp [hqLim.ne']
      ring
    rw [hsimp] at hmul
    simpa [mul_div_assoc] using hmul

private lemma tendsto_expectedCost_div (reward : Bool) (δ : ℕ → ℝ) (δLim β θ : ℝ)
    (hδ : Tendsto δ atTop (𝓝 δLim)) (hβ : 0 ≤ β) (hθ : 0 < θ) :
    Tendsto (fun N : ℕ =>
      expectedCost reward N β (δ N) θ /
        ((N : ℝ) ^ 2 * θ / 2 * (Real.log N + Real.eulerMascheroniConstant)))
      atTop (𝓝 (1 + Real.exp (-β * |θ + δLim|))) := by
  let q : ℕ → ℝ := fun N => Real.exp (-β * (δ N + θ))
  let qLim : ℝ := Real.exp (-β * (δLim + θ))
  have hqpos : ∀ N, 0 < q N := fun N => Real.exp_pos _
  have hqLimpos : 0 < qLim := Real.exp_pos _
  have hq : Tendsto q atTop (𝓝 qLim) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (hδ.add tendsto_const_nhds))
  have hmin_eq : min qLim qLim⁻¹ = Real.exp (-β * |θ + δLim|) := by
    simp only [qLim, ← Real.exp_neg]
    rcases le_or_gt (θ + δLim) 0 with h | h
    · rw [abs_of_nonpos h, min_eq_right]
      · congr 1; ring
      · apply Real.exp_le_exp.mpr; nlinarith
    · rw [abs_of_pos h, min_eq_left]
      · congr 1; ring
      · apply Real.exp_le_exp.mpr; nlinarith
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ) + Real.eulerMascheroniConstant)
      atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  have hlog_inv : Tendsto (fun N : ℕ => (Real.log (N : ℝ) + Real.eulerMascheroniConstant)⁻¹)
      atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog_top
  have hharm_diff : Tendsto
      (fun N : ℕ => (harmonic (N - 1) : ℝ) - (Real.log (N : ℝ) + Real.eulerMascheroniConstant))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ =>
        (harmonic n : ℝ) - Real.log ((n : ℝ) + 1) - Real.eulerMascheroniConstant)
        atTop (𝓝 0) := by
      have hsub := Real.tendsto_harmonic_sub_log_add_one.sub
        (tendsto_const_nhds (x := Real.eulerMascheroniConstant))
      rwa [sub_self] at hsub
    refine (h1.comp (tendsto_sub_atTop_nat 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
    simp only [Function.comp_apply, hcast]
    ring
  have hharm_ratio : Tendsto
      (fun N : ℕ => (harmonic (N - 1) : ℝ) / (Real.log (N : ℝ) + Real.eulerMascheroniConstant))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ =>
        1 + ((harmonic (N - 1) : ℝ) - (Real.log (N : ℝ) + Real.eulerMascheroniConstant)) *
          (Real.log (N : ℝ) + Real.eulerMascheroniConstant)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hharm_diff.mul hlog_inv)
    refine h1.congr' ?_
    filter_upwards [hlog_top.eventually_gt_atTop 0] with N hpos
    field_simp [hpos.ne']
    ring
  have hrem_zero : Tendsto (fun N : ℕ =>
      ((1 + q N) / geomSum N (q N) *
        ∑ m ∈ Finset.range (N - 1),
          (if reward then q N ^ m else q N ^ (N - 2 - m)) / ((m : ℝ) + 1)) /
        (Real.log (N : ℝ) + Real.eulerMascheroniConstant)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using tendsto_const_nhds (x := (2 : ℝ)) |>.mul hlog_inv)
    · filter_upwards [eventually_ge_atTop 2, hlog_top.eventually_gt_atTop 0] with N hN hlog
      have hSN : 0 < geomSum N (q N) := geomSum_pos (by omega) (hqpos N)
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.range (N - 1),
          (if reward then q N ^ m else q N ^ (N - 2 - m)) / ((m : ℝ) + 1) :=
        Finset.sum_nonneg fun m _ => by
          split_ifs <;> exact div_nonneg (pow_nonneg (hqpos N).le _) (by positivity)
      exact div_nonneg (mul_nonneg (div_nonneg (by positivity) hSN.le) hsum_nn) hlog.le
    · filter_upwards [eventually_ge_atTop 2, hlog_top.eventually_gt_atTop 0] with N hN hlog
      have hSN : 0 < geomSum N (q N) := geomSum_pos (by omega) (hqpos N)
      have hsum_le : ∑ m ∈ Finset.range (N - 1),
          (if reward then q N ^ m else q N ^ (N - 2 - m)) / ((m : ℝ) + 1) ≤
          geomSum (N - 1) (q N) := by
        calc
          ∑ m ∈ Finset.range (N - 1),
              (if reward then q N ^ m else q N ^ (N - 2 - m)) / ((m : ℝ) + 1)
              ≤ ∑ m ∈ Finset.range (N - 1),
                  (if reward then q N ^ m else q N ^ (N - 2 - m)) := by
                refine Finset.sum_le_sum fun m _ => ?_
                have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
                split_ifs <;> exact div_le_self (pow_nonneg (hqpos N).le _) h1
          _ = geomSum (N - 1) (q N) := by
                cases reward
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  simpa [geomSum, Nat.sub_sub] using
                    Finset.sum_range_reflect (fun m => q N ^ m) (N - 1)
                · simp [geomSum]
      have hcoeff_le : (1 + q N) / geomSum N (q N) * geomSum (N - 1) (q N) ≤ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hSN, one_add_mul_geomSum_pred hN]
        have : 0 < 1 + q N ^ (N - 1) := by positivity
        linarith
      have hnum_le : (1 + q N) / geomSum N (q N) *
          ∑ m ∈ Finset.range (N - 1),
            (if reward then q N ^ m else q N ^ (N - 2 - m)) / ((m : ℝ) + 1) ≤ 2 :=
        (mul_le_mul_of_nonneg_left hsum_le (div_nonneg (by positivity) hSN.le)).trans hcoeff_le
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hnum_le (inv_nonneg.mpr hlog.le)
  have hmain := ((tendsto_ratio_geomSum hqpos hq hqLimpos).mul hharm_ratio).add hrem_zero
  rw [mul_one, add_zero, hmin_eq] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hlog_top.eventually_gt_atTop 0] with N hN hlog
  rw [expectedCost_eq reward hN]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac : (N : ℝ) ^ 2 * θ / 2 ≠ 0 := by positivity
  simp only [q]
  field_simp [hfac, hlog.ne']

/-- **Expected cost of institutional reward and punishment.** For either incentive, the Fermi
birth–death chain has constant payoff difference `δ < 0` and population size `N ≥ 2`, and mutants
arise equally from either absorbing state. Write `H_N = harmonic (N - 1)`. For selection intensity
`β ≥ 0`, the expected cost is smooth on all real incentives and lies between
`N² θ (H_N + 1/(N-1))/2` and `N(N-1) θ (H_N+1)` for `θ ≥ 0`. For `θ ≥ 0` it tends to
`N² θ H_N` as `β → 0`, from either side. For fixed `β ≥ 0` and `θ > 0`, the cost divided by
`N² θ (ln N + γ)/2` tends, as `N → ∞`, to `1 + exp (-β |θ - c|)` in the donation game with
`b > c > 0`, and to `1 + exp (-β |θ - c(1-r/n)|)` in the public goods game with fixed group
size `n ≥ 2`, `1 < r < n` and `c > 0`.

Source: Manh Hong Duong and The Anh Han, "Cost efficiency of institutional incentives for
promoting cooperation in finite populations", Proc. R. Soc. A 477 (2021), 20210568,
https://doi.org/10.1098/rspa.2021.0568: §2(b) (the cost, and smoothness, shown in its
electronic supplementary material) and Theorem 3.1 (I)–(III), equations (3.2)–(3.4). The source
assumes `β > 0`, and its printed public-goods limit, Theorem 3.1(II), equation (3.3), differs
from the one stated here when `θ > c(1-r/n)`. -/
public theorem expectedCost_smooth_bounds_limits (reward : Bool) :
    (∀ (N : ℕ), 2 ≤ N → ∀ (β δ : ℝ), 0 ≤ β → δ < 0 →
      ContDiff ℝ ∞ (expectedCost reward N β δ)) ∧
    (∀ (N : ℕ), 2 ≤ N → ∀ (β δ θ : ℝ), 0 ≤ β → δ < 0 → 0 ≤ θ →
      (N : ℝ) ^ 2 * θ / 2 * ((harmonic (N - 1) : ℝ) + 1 / ((N : ℝ) - 1)) ≤
        expectedCost reward N β δ θ ∧
      expectedCost reward N β δ θ ≤
        (N : ℝ) * ((N : ℝ) - 1) * θ * ((harmonic (N - 1) : ℝ) + 1)) ∧
    ((∀ (b c β θ : ℝ), 0 < c → c < b → 0 ≤ β → 0 < θ →
      Tendsto (fun N : ℕ =>
        expectedCost reward N β (donationPayoffDifference N b c) θ /
          ((N : ℝ) ^ 2 * θ / 2 * (Real.log N + Real.eulerMascheroniConstant)))
        atTop (𝓝 (1 + Real.exp (-β * |θ - c|)))) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ (r c β θ : ℝ), 1 < r → r < n → 0 < c → 0 ≤ β → 0 < θ →
      Tendsto (fun N : ℕ =>
        expectedCost reward N β (publicGoodsPayoffDifference N n r c) θ /
          ((N : ℝ) ^ 2 * θ / 2 * (Real.log N + Real.eulerMascheroniConstant)))
        atTop (𝓝 (1 + Real.exp (-β * |θ - c * (1 - r / n)|))))) ∧
    (∀ (N : ℕ), 2 ≤ N → ∀ (δ θ : ℝ), δ < 0 → 0 ≤ θ →
      Tendsto (fun β : ℝ => expectedCost reward N β δ θ) (𝓝 0)
        (𝓝 ((N : ℝ) ^ 2 * θ * (harmonic (N - 1) : ℝ)))) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro N hN β δ hβ hδ
    have _ : 0 ≤ β ∧ δ < 0 := ⟨hβ, hδ⟩
    have hfun : expectedCost reward N β δ = fun θ : ℝ =>
        (N : ℝ) ^ 2 * θ / 2 *
          ((1 + Real.exp (-β * (δ + θ))) * geomSum (N - 1) (Real.exp (-β * (δ + θ))) /
              geomSum N (Real.exp (-β * (δ + θ))) * (harmonic (N - 1) : ℝ) +
            (1 + Real.exp (-β * (δ + θ))) / geomSum N (Real.exp (-β * (δ + θ))) *
              ∑ m ∈ Finset.range (N - 1),
                (if reward then Real.exp (-β * (δ + θ)) ^ m
                  else Real.exp (-β * (δ + θ)) ^ (N - 2 - m)) / ((m : ℝ) + 1)) := by
      funext θ
      exact expectedCost_eq reward hN β δ θ
    rw [hfun]
    have hq : ContDiff ℝ ∞ (fun θ : ℝ => Real.exp (-β * (δ + θ))) :=
      (contDiff_const.mul (contDiff_const.add contDiff_id)).exp
    have hgeom : ∀ M : ℕ, ContDiff ℝ ∞ (fun θ : ℝ => geomSum M (Real.exp (-β * (δ + θ)))) :=
      fun M => ContDiff.sum fun t _ => hq.pow t
    have hne : ∀ θ : ℝ, geomSum N (Real.exp (-β * (δ + θ))) ≠ 0 :=
      fun θ => (geomSum_pos (by omega) (Real.exp_pos _)).ne'
    have hsum : ContDiff ℝ ∞ (fun θ : ℝ =>
        ∑ m ∈ Finset.range (N - 1),
          (if reward then Real.exp (-β * (δ + θ)) ^ m
            else Real.exp (-β * (δ + θ)) ^ (N - 2 - m)) / ((m : ℝ) + 1)) :=
      ContDiff.sum fun m _ => by
        cases reward
        · exact (hq.pow _).div_const _
        · exact (hq.pow _).div_const _
    exact ((contDiff_const.mul contDiff_id).div_const 2).mul
      ((((contDiff_const.add hq).mul (hgeom (N - 1))).div (hgeom N) hne).mul contDiff_const
        |>.add (((contDiff_const.add hq).div (hgeom N) hne).mul hsum))
  · intro N hN β δ θ hβ hδ hθ
    have _ : 0 ≤ β ∧ δ < 0 := ⟨hβ, hδ⟩
    rw [expectedCost_eq reward hN]
    set q := Real.exp (-β * (δ + θ))
    have hq : 0 < q := Real.exp_pos _
    have hSN : 0 < geomSum N q := geomSum_pos (by omega) hq
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hharm_nn : 0 ≤ (harmonic (N - 1) : ℝ) := by
      rw [harmonic_eq_sum_range]
      exact Finset.sum_nonneg fun m _ => by positivity
    have hsum_lo : geomSum (N - 1) q / ((N : ℝ) - 1) ≤
        ∑ m ∈ Finset.range (N - 1),
          (if reward then q ^ m else q ^ (N - 2 - m)) / ((m : ℝ) + 1) := by
      have hge : ∑ m ∈ Finset.range (N - 1),
          (if reward then q ^ m else q ^ (N - 2 - m)) / ((N : ℝ) - 1) ≤
          ∑ m ∈ Finset.range (N - 1),
            (if reward then q ^ m else q ^ (N - 2 - m)) / ((m : ℝ) + 1) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm' : m < N - 1 := Finset.mem_range.mp hm
        have hle : (m : ℝ) + 1 ≤ (N : ℝ) - 1 := by
          have : m + 1 ≤ N - 1 := by omega
          have h1 : ((m + 1 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_le.mpr this
          have h2 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          push_cast at h1
          linarith
        split_ifs <;> exact div_le_div_of_nonneg_left (pow_nonneg hq.le _) (by positivity) hle
      have heq : ∑ m ∈ Finset.range (N - 1),
          (if reward then q ^ m else q ^ (N - 2 - m)) / ((N : ℝ) - 1) =
          geomSum (N - 1) q / ((N : ℝ) - 1) := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        congr 1
        cases reward
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hcongr : ∑ m ∈ Finset.range (N - 1), q ^ (N - 2 - m) =
              ∑ m ∈ Finset.range (N - 1), q ^ (N - 1 - 1 - m) :=
            Finset.sum_congr rfl fun m _ => by
              have : N - 2 - m = N - 1 - 1 - m := by omega
              rw [this]
          rw [hcongr]
          exact Finset.sum_range_reflect (fun m => q ^ m) (N - 1)
        · simp [geomSum]
      rwa [heq] at hge
    have hsum_hi : ∑ m ∈ Finset.range (N - 1),
        (if reward then q ^ m else q ^ (N - 2 - m)) / ((m : ℝ) + 1) ≤ geomSum (N - 1) q := by
      calc
        ∑ m ∈ Finset.range (N - 1),
            (if reward then q ^ m else q ^ (N - 2 - m)) / ((m : ℝ) + 1)
            ≤ ∑ m ∈ Finset.range (N - 1),
                (if reward then q ^ m else q ^ (N - 2 - m)) := by
              refine Finset.sum_le_sum fun m _ => ?_
              have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
              split_ifs <;> exact div_le_self (pow_nonneg hq.le _) h1
        _ = geomSum (N - 1) q := by
              cases reward
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hcongr : ∑ m ∈ Finset.range (N - 1), q ^ (N - 2 - m) =
                    ∑ m ∈ Finset.range (N - 1), q ^ (N - 1 - 1 - m) :=
                  Finset.sum_congr rfl fun m _ => by
                    have : N - 2 - m = N - 1 - 1 - m := by omega
                    rw [this]
                rw [hcongr]
                exact Finset.sum_range_reflect (fun m => q ^ m) (N - 1)
              · simp [geomSum]
    have hratio_lo : 1 ≤ (1 + q) * geomSum (N - 1) q / geomSum N q :=
      (one_le_div hSN).mpr (geomSum_le_one_add_mul hN hq)
    have hratio_hi : (1 + q) * geomSum (N - 1) q / geomSum N q ≤
        2 * ((N : ℝ) - 1) / (N : ℝ) := by
      rw [div_le_div_iff₀ hSN hNpos, one_add_mul_geomSum_pred hN]
      have h2 := two_mul_geomSum_le hN hq
      nlinarith
    have hfac_nn : 0 ≤ (N : ℝ) ^ 2 * θ / 2 := by positivity
    constructor
    · refine mul_le_mul_of_nonneg_left ?_ hfac_nn
      have h1 : (harmonic (N - 1) : ℝ) ≤
          (1 + q) * geomSum (N - 1) q / geomSum N q * (harmonic (N - 1) : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right hratio_lo hharm_nn
      have h2 : 1 / ((N : ℝ) - 1) ≤
          (1 + q) / geomSum N q *
            ∑ m ∈ Finset.range (N - 1),
              (if reward then q ^ m else q ^ (N - 2 - m)) / ((m : ℝ) + 1) := by
        calc
          1 / ((N : ℝ) - 1)
              ≤ (1 + q) * geomSum (N - 1) q / geomSum N q * (1 / ((N : ℝ) - 1)) := by
                have hinv : 0 ≤ 1 / ((N : ℝ) - 1) := by positivity
                simpa using mul_le_mul_of_nonneg_right hratio_lo hinv
          _ = (1 + q) / geomSum N q * (geomSum (N - 1) q / ((N : ℝ) - 1)) := by ring
          _ ≤ (1 + q) / geomSum N q *
                ∑ m ∈ Finset.range (N - 1),
                  (if reward then q ^ m else q ^ (N - 2 - m)) / ((m : ℝ) + 1) :=
                mul_le_mul_of_nonneg_left hsum_lo (div_nonneg (by positivity) hSN.le)
      linarith
    · have hmid : (1 + q) * geomSum (N - 1) q / geomSum N q * (harmonic (N - 1) : ℝ) +
          (1 + q) / geomSum N q *
            ∑ m ∈ Finset.range (N - 1),
              (if reward then q ^ m else q ^ (N - 2 - m)) / ((m : ℝ) + 1) ≤
          2 * ((N : ℝ) - 1) / (N : ℝ) * ((harmonic (N - 1) : ℝ) + 1) := by
        have h1 : (1 + q) / geomSum N q *
            ∑ m ∈ Finset.range (N - 1),
              (if reward then q ^ m else q ^ (N - 2 - m)) / ((m : ℝ) + 1) ≤
            (1 + q) * geomSum (N - 1) q / geomSum N q := by
          calc
            (1 + q) / geomSum N q *
                ∑ m ∈ Finset.range (N - 1),
                  (if reward then q ^ m else q ^ (N - 2 - m)) / ((m : ℝ) + 1)
                ≤ (1 + q) / geomSum N q * geomSum (N - 1) q :=
                  mul_le_mul_of_nonneg_left hsum_hi (div_nonneg (by positivity) hSN.le)
            _ = (1 + q) * geomSum (N - 1) q / geomSum N q := by ring
        calc
          _ ≤ (1 + q) * geomSum (N - 1) q / geomSum N q * ((harmonic (N - 1) : ℝ) + 1) := by
                linarith
          _ ≤ 2 * ((N : ℝ) - 1) / (N : ℝ) * ((harmonic (N - 1) : ℝ) + 1) :=
                mul_le_mul_of_nonneg_right hratio_hi (by linarith)
      calc
        _ ≤ (N : ℝ) ^ 2 * θ / 2 *
              (2 * ((N : ℝ) - 1) / (N : ℝ) * ((harmonic (N - 1) : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hmid hfac_nn
        _ = (N : ℝ) * ((N : ℝ) - 1) * θ * ((harmonic (N - 1) : ℝ) + 1) := by
              field_simp [hNpos.ne']
  · intro b c β θ hc hb hβ hθ
    have _ : 0 < c ∧ c < b := ⟨hc, hb⟩
    have hδ : Tendsto (fun N : ℕ => donationPayoffDifference N b c) atTop (𝓝 (-c)) := by
      have hinv : Tendsto (fun N : ℕ => ((N : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun N : ℕ => -(c + b * ((N : ℝ) - 1)⁻¹)) atTop (𝓝 (-(c + b * 0))) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).neg
      simpa [donationPayoffDifference, div_eq_mul_inv] using h1
    simpa [sub_eq_add_neg] using tendsto_expectedCost_div reward
      (fun N => donationPayoffDifference N b c) (-c) β θ hδ hβ hθ
  · intro n hn r c β θ hr₁ hr₂ hc hβ hθ
    have _ : 2 ≤ n ∧ 1 < r ∧ r < n ∧ 0 < c := ⟨hn, hr₁, hr₂, hc⟩
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hδ : Tendsto (fun N : ℕ => publicGoodsPayoffDifference N n r c) atTop
        (𝓝 (-c * (1 - r / (n : ℝ)))) := by
      have hinv : Tendsto (fun N : ℕ => ((N : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hfrac : Tendsto (fun N : ℕ => ((N : ℝ) - (n : ℝ)) / ((N : ℝ) - 1)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun N : ℕ => 1 - ((n : ℝ) - 1) * ((N : ℝ) - 1)⁻¹) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with N hN
        have hNm1 : (N : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        field_simp [hNm1]
        ring
      have h1 : Tendsto
          (fun N : ℕ => -c * (1 - r / (n : ℝ) * (((N : ℝ) - (n : ℝ)) / ((N : ℝ) - 1))))
          atTop (𝓝 (-c * (1 - r / (n : ℝ) * 1))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hfrac))
      rw [mul_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hNm1 : (N : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      simp only [publicGoodsPayoffDifference]
      field_simp [hn_ne, hNm1]
    have hlim := tendsto_expectedCost_div reward
      (fun N => publicGoodsPayoffDifference N n r c) (-c * (1 - r / (n : ℝ))) β θ hδ hβ hθ
    have heq : θ + -c * (1 - r / (n : ℝ)) = θ - c * (1 - r / (n : ℝ)) := by ring
    rwa [heq] at hlim
  · intro N hN δ θ hδ hθ
    have _ : δ < 0 ∧ 0 ≤ θ := ⟨hδ, hθ⟩
    have hfun : (fun β : ℝ => expectedCost reward N β δ θ) = fun β : ℝ =>
        (N : ℝ) ^ 2 * θ / 2 *
          ((1 + Real.exp (-β * (δ + θ))) * geomSum (N - 1) (Real.exp (-β * (δ + θ))) /
              geomSum N (Real.exp (-β * (δ + θ))) * (harmonic (N - 1) : ℝ) +
            (1 + Real.exp (-β * (δ + θ))) / geomSum N (Real.exp (-β * (δ + θ))) *
              ∑ m ∈ Finset.range (N - 1),
                (if reward then Real.exp (-β * (δ + θ)) ^ m
                  else Real.exp (-β * (δ + θ)) ^ (N - 2 - m)) / ((m : ℝ) + 1)) := by
      funext β
      exact expectedCost_eq reward hN β δ θ
    rw [hfun]
    have hq : Tendsto (fun β : ℝ => Real.exp (-β * (δ + θ))) (𝓝 0) (𝓝 1) := by
      have hcont : Continuous (fun β : ℝ => Real.exp (-β * (δ + θ))) :=
        Real.continuous_exp.comp (continuous_neg.mul continuous_const)
      simpa using hcont.tendsto 0
    have hgeom : ∀ M : ℕ, Tendsto (fun β : ℝ => geomSum M (Real.exp (-β * (δ + θ))))
        (𝓝 0) (𝓝 (M : ℝ)) := fun M => by
      have := tendsto_sum_finset (s := Finset.range M) fun t _ => hq.pow t
      simpa [geomSum] using this
    have hsum : Tendsto (fun β : ℝ =>
        ∑ m ∈ Finset.range (N - 1),
          (if reward then Real.exp (-β * (δ + θ)) ^ m
            else Real.exp (-β * (δ + θ)) ^ (N - 2 - m)) / ((m : ℝ) + 1))
        (𝓝 0) (𝓝 (harmonic (N - 1) : ℝ)) := by
      rw [harmonic_eq_sum_range]
      refine tendsto_sum_finset fun m _ => ?_
      cases reward
      · simpa [one_div] using (hq.pow _).div_const ((m : ℝ) + 1)
      · simpa [one_div] using (hq.pow _).div_const ((m : ℝ) + 1)
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlim := tendsto_const_nhds (x := (N : ℝ) ^ 2 * θ / 2) |>.mul
      (((((tendsto_const_nhds (x := (1 : ℝ))).add hq).mul (hgeom (N - 1))).div (hgeom N) hNne).mul
          (tendsto_const_nhds (x := (harmonic (N - 1) : ℝ)))
        |>.add ((((tendsto_const_nhds (x := (1 : ℝ))).add hq).div (hgeom N) hNne).mul hsum))
    have hval : (N : ℝ) ^ 2 * θ / 2 *
        ((1 + 1) * ((N - 1 : ℕ) : ℝ) / (N : ℝ) * (harmonic (N - 1) : ℝ) +
          (1 + 1) / (N : ℝ) * (harmonic (N - 1) : ℝ)) =
        (N : ℝ) ^ 2 * θ * (harmonic (N - 1) : ℝ) := by
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      field_simp [hNne]
      ring
    rwa [hval] at hlim

end WantedExt.Biology.InstitutionalIncentiveCostWanted
