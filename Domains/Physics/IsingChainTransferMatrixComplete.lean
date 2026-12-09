/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Configuration.ConfigSpace
public import PhyslibExt.CondensedMatter.IsingModel.Gibbs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Transfer-matrix solution of the Ising chain -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace WantedExt.Analysis.IsingChainTransferMatrixWanted

/-- **Energy of the periodic Ising chain.** The energy
`H_N(σ) = -J ∑_i σ_i σ_{i+1} - h ∑_i σ_i` of a periodic Ising chain of `N` spins, with indices
in `ZMod N` so `σ_{N+1} = σ_1`. For `N = 1` the bond term is `-J`, and for
`N = 2` the bond `σ_1 σ_2` is counted twice. -/
def chainEnergy (N : ℕ) [NeZero N] (J h : ℝ) (σ : StatMech.ConfigSpace (ZMod N)) : ℝ :=
  -J * ∑ i : ZMod N, StatMech.Ising.spin σ i * StatMech.Ising.spin σ (i + 1) -
    h * ∑ i : ZMod N, StatMech.Ising.spin σ i

/-- **Partition function of the periodic Ising chain.** `Z_N = ∑_σ e^{-β H_N(σ)}` over the
`2^N` spin configurations of the chain. -/
noncomputable def chainZ (N : ℕ) [NeZero N] (J β h : ℝ) : ℝ :=
  ∑ σ : StatMech.ConfigSpace (ZMod N), Real.exp (-β * chainEnergy N J h σ)

/-- **Transfer matrix of the Ising chain.** The symmetric `2 × 2` matrix with
`T_{s s'} = exp (β J s s' + ½ β h (s + s'))`, indexed by single spins `b, b' : Bool` with values
`s = StatMech.Ising.spin id b` (`1` for `true`, `-1` for `false`). -/
noncomputable def transferMatrix (β J h : ℝ) : Matrix Bool Bool ℝ := fun b b' =>
  Real.exp (β * J * StatMech.Ising.spin id b * StatMech.Ising.spin id b' +
    β * h * (StatMech.Ising.spin id b + StatMech.Ising.spin id b') / 2)

/-- **Larger eigenvalue of the Ising-chain transfer matrix.**
`λ₊ = e^{βJ} cosh(βh) + √(e^{2βJ} sinh²(βh) + e^{-2βJ})`. -/
noncomputable def lambdaPlus (β J h : ℝ) : ℝ :=
  Real.exp (β * J) * Real.cosh (β * h) +
    Real.sqrt (Real.exp (2 * β * J) * Real.sinh (β * h) ^ 2 + Real.exp (-2 * β * J))

/-- **Smaller eigenvalue of the Ising-chain transfer matrix.**
`λ₋ = e^{βJ} cosh(βh) - √(e^{2βJ} sinh²(βh) + e^{-2βJ})`. -/
noncomputable def lambdaMinus (β J h : ℝ) : ℝ :=
  Real.exp (β * J) * Real.cosh (β * h) -
    Real.sqrt (Real.exp (2 * β * J) * Real.sinh (β * h) ^ 2 + Real.exp (-2 * β * J))

/-- **Free energy per spin of the Ising chain.** `f(β, h) = -β⁻¹ ln λ₊`, as a function of the
pair `(β, h)`. -/
noncomputable def freeEnergy (J : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(p.1⁻¹ * Real.log (lambdaPlus p.1 J p.2))

/-- **Magnetization per spin of the Ising chain.**
`m(β, h) = sinh(βh) / √(sinh²(βh) + e^{-4βJ})`. -/
noncomputable def magnetization (J β h : ℝ) : ℝ :=
  Real.sinh (β * h) / Real.sqrt (Real.sinh (β * h) ^ 2 + Real.exp (-4 * β * J))

/-- **Gibbs average on the periodic Ising chain.** `⟨g⟩ = Z_N⁻¹ ∑_σ g(σ) e^{-β H_N(σ)}` of an
observable `g` on the chain. -/
noncomputable def gibbsAvg (N : ℕ) [NeZero N] (J β h : ℝ)
    (g : StatMech.ConfigSpace (ZMod N) → ℝ) : ℝ :=
  (∑ σ, g σ * Real.exp (-β * chainEnergy N J h σ)) / chainZ N J β h

/-- **Reduced coupling of the Ising chain.** `t = tanh(βJ)`, which governs the zero-field spin
correlations of the chain. -/
noncomputable def reducedCoupling (J β : ℝ) : ℝ := Real.tanh (β * J)

/-- **Correlation length of the Ising chain.** `-1 / ln |t|`, with `t = tanh(βJ)` the reduced
coupling. -/
noncomputable def corrLength (J β : ℝ) : ℝ := -1 / Real.log |Real.tanh (β * J)|

section Helpers

private lemma spin_id_eq_spin {V : Type*} (σ : StatMech.ConfigSpace V) (i : V) :
    StatMech.Ising.spin id (σ i) = StatMech.Ising.spin σ i := rfl

private lemma exp_neg_beta_chainEnergy (N : ℕ) [NeZero N] (J β h : ℝ)
    (σ : StatMech.ConfigSpace (ZMod N)) :
    Real.exp (-β * chainEnergy N J h σ) =
      ∏ i : ZMod N, transferMatrix β J h (σ i) (σ (i + 1)) := by
  unfold transferMatrix
  rw [← Real.exp_sum]
  congr 1
  simp only [chainEnergy, spin_id_eq_spin, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_div]
  have hshift : (∑ i : ZMod N, StatMech.Ising.spin σ (i + 1)) =
      ∑ i : ZMod N, StatMech.Ising.spin σ i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun i => StatMech.Ising.spin σ i)
  simp only [hshift]
  have hmul : (∑ i : ZMod N, β * J * StatMech.Ising.spin σ i * StatMech.Ising.spin σ (i + 1)) =
      β * J * ∑ i : ZMod N, StatMech.Ising.spin σ i * StatMech.Ising.spin σ (i + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hmul]
  ring

private lemma matrix_pow_apply_eq_sum (T : Matrix Bool Bool ℝ) :
    ∀ (m : ℕ) (b₀ b₁ : Bool),
      (T ^ (m + 1)) b₀ b₁ =
        ∑ f : Fin m → Bool,
          (∏ k : Fin m, T (if _ : k.val = 0 then b₀ else f ⟨k.val - 1, by omega⟩) (f k)) *
            T (if _ : m = 0 then b₀ else f ⟨m - 1, by omega⟩) b₁ := by
  intro m
  induction m with
  | zero =>
    intro b₀ b₁
    simp
  | succ m ih =>
    intro b₀ b₁
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih b₀, Finset.sum_mul]
    rw [Finset.sum_comm]
    -- Split `f : Fin (m + 1) → Bool` into `(Fin.init f : Fin m → Bool, f (Fin.last m) : Bool)`
    let e : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
      { toFun := fun f => (Fin.init f, f (Fin.last m))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun f => Fin.snoc_init_self f
        right_inv := fun p => by
          ext i
          · simp [Fin.init, Fin.snoc_castSucc]
          · simp [Fin.snoc_last] }
    conv_rhs => rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [e]
    rw [Fin.prod_univ_castSucc]
    have hlast : (if h : m + 1 = 0 then b₀ else
        Fin.snoc (α := fun _ => Bool) g b (⟨m + 1 - 1, by omega⟩ : Fin (m + 1))) = b := by
      simp only [Nat.succ_ne_zero, ↓reduceDIte]
      have hidx : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
      rw [hidx, Fin.snoc_last]
    have hmid : (if h : (Fin.last m).val = 0 then b₀
        else Fin.snoc (α := fun _ => Bool) g b (⟨(Fin.last m).val - 1, by omega⟩ : Fin (m + 1))) =
        (if h : m = 0 then b₀ else g ⟨m - 1, by omega⟩) := by
      by_cases hm : m = 0
      · subst hm; simp
      · simp only [Fin.val_last, hm, ↓reduceDIte]
        have hlt : m - 1 < m := by omega
        have hidx : (⟨m - 1, by omega⟩ : Fin (m + 1)) = (⟨m - 1, hlt⟩ : Fin m).castSucc := rfl
        rw [hidx]
        exact Fin.snoc_castSucc (α := fun _ => Bool) b g ⟨m - 1, hlt⟩
    have hprod : (∏ k : Fin m,
        T (if h : (k.castSucc : Fin (m + 1)).val = 0 then b₀
            else Fin.snoc (α := fun _ => Bool) g b
              (⟨(k.castSucc : Fin (m + 1)).val - 1, by omega⟩ : Fin (m + 1)))
          (Fin.snoc (α := fun _ => Bool) g b k.castSucc)) =
        ∏ k : Fin m, T (if h : k.val = 0 then b₀ else g ⟨k.val - 1, by omega⟩) (g k) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Fin.snoc_castSucc (α := fun _ => Bool)]
      congr 1
      by_cases hk : k.val = 0
      · simp [hk]
      · simp only [Fin.val_castSucc, hk, ↓reduceDIte]
        have hlt : k.val - 1 < m := by omega
        have hidx : (⟨k.val - 1, by omega⟩ : Fin (m + 1)) =
            (⟨k.val - 1, hlt⟩ : Fin m).castSucc := rfl
        rw [hidx]
        exact Fin.snoc_castSucc (α := fun _ => Bool) b g ⟨k.val - 1, hlt⟩
    change (∏ k : Fin m, T (if h : k.val = 0 then b₀ else g ⟨k.val - 1, by omega⟩) (g k)) *
        T (if h : m = 0 then b₀ else g ⟨m - 1, by omega⟩) b * T b b₁ =
      (∏ k : Fin m,
        T (if h : (k.castSucc : Fin (m + 1)).val = 0 then b₀
            else Fin.snoc (α := fun _ => Bool) g b
              (⟨(k.castSucc : Fin (m + 1)).val - 1, by omega⟩ : Fin (m + 1)))
          (Fin.snoc (α := fun _ => Bool) g b k.castSucc)) *
        T (if h : (Fin.last m).val = 0 then b₀
          else Fin.snoc (α := fun _ => Bool) g b (⟨(Fin.last m).val - 1, by omega⟩ : Fin (m + 1)))
          (Fin.snoc (α := fun _ => Bool) g b (Fin.last m)) *
        T (if h : m + 1 = 0 then b₀ else
          Fin.snoc (α := fun _ => Bool) g b (⟨m + 1 - 1, by omega⟩ : Fin (m + 1))) b₁
    rw [hlast, hmid, hprod, Fin.snoc_last]

private lemma trace_pow_eq_sum_cycle (T : Matrix Bool Bool ℝ) (N : ℕ) [NeZero N] :
    Matrix.trace (T ^ N) =
      ∑ σ : StatMech.ConfigSpace (ZMod N), ∏ i : ZMod N, T (σ i) (σ (i + 1)) := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, matrix_pow_apply_eq_sum T m]
  -- Biject `(b₀ : Bool) × (g : Fin m → Bool)` with `σ : ZMod (m + 1) → Bool`
  -- via `σ 0 = b₀`, `σ (k + 1) = g k` (using `ZMod (m + 1) = Fin (m + 1)`)
  let e : (Bool × (Fin m → Bool)) ≃ StatMech.ConfigSpace (ZMod (m + 1)) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun σ => (σ 0, Fin.tail σ)
      left_inv := fun ⟨b₀, g⟩ => Prod.ext rfl (funext fun _ => rfl)
      right_inv := fun σ => Fin.cons_self_tail σ }
  conv_rhs => rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₀ _ => Finset.sum_congr rfl fun g _ => ?_
  change (∏ k : Fin m, T (if h : k.val = 0 then b₀ else g ⟨k.val - 1, by omega⟩) (g k)) *
      T (if h : m = 0 then b₀ else g ⟨m - 1, by omega⟩) b₀ =
    ∏ i : Fin (m + 1),
      T (Fin.cons (α := fun _ => Bool) b₀ g i)
        (Fin.cons (α := fun _ => Bool) b₀ g ((i : ZMod (m + 1)) + 1))
  rw [Fin.prod_univ_castSucc]
  have hlast_eq : T (if h : m = 0 then b₀ else g ⟨m - 1, by omega⟩) b₀ =
      T (Fin.cons (α := fun _ => Bool) b₀ g (Fin.last m))
        (Fin.cons (α := fun _ => Bool) b₀ g (((Fin.last m : Fin (m + 1)) : ZMod (m + 1)) + 1)) := by
    have hwrap : (((Fin.last m : Fin (m + 1)) : ZMod (m + 1)) + 1) = (0 : Fin (m + 1)) := by
      apply Fin.ext
      by_cases hm : m = 0
      · subst hm; rfl
      · change (Fin.last m + (1 : Fin (m + 1))).val = 0
        have hv1 : (1 : Fin (m + 1)).val = 1 := by
          rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
        rw [Fin.val_add, Fin.val_last, hv1]
        exact Nat.mod_self _
    rw [hwrap, Fin.cons_zero]
    congr 1
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [hm, ↓reduceDIte]
      have hlast_succ : Fin.last m = Fin.succ ⟨m - 1, by omega⟩ := by
        ext; simp; omega
      rw [hlast_succ, Fin.cons_succ]
  rw [hlast_eq]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have hnext : (((k.castSucc : Fin (m + 1)) : ZMod (m + 1)) + 1) = k.succ := by
    apply Fin.ext
    change (k.castSucc + (1 : Fin (m + 1))).val = k.val + 1
    have hv1 : (1 : Fin (m + 1)).val = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by have := k.isLt; omega)
    rw [Fin.val_add, Fin.val_castSucc, hv1]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hnext, Fin.cons_succ]
  congr 1
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceDIte]
    have hk0 : k.castSucc = 0 := by ext; exact hk
    rw [hk0, Fin.cons_zero]
  · simp only [hk, ↓reduceDIte]
    have hks : k.castSucc = Fin.succ ⟨k.val - 1, by omega⟩ := by
      ext; simp; omega
    rw [hks, Fin.cons_succ]

private lemma chainZ_eq_trace_pow (N : ℕ) [NeZero N] (J β h : ℝ) :
    chainZ N J β h = Matrix.trace (transferMatrix β J h ^ N) := by
  rw [trace_pow_eq_sum_cycle]
  simp only [chainZ, exp_neg_beta_chainEnergy]

private lemma transferMatrix_symm (β J h : ℝ) (b b' : Bool) :
    transferMatrix β J h b b' = transferMatrix β J h b' b := by
  unfold transferMatrix
  congr 1
  ring

private lemma trace_transferMatrix (β J h : ℝ) :
    Matrix.trace (transferMatrix β J h) = lambdaPlus β J h + lambdaMinus β J h := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_bool, transferMatrix,
    StatMech.Ising.spin, id_eq, ↓reduceIte, Bool.false_eq_true, lambdaPlus, lambdaMinus,
    Real.cosh_eq]
  have h1 : Real.exp (β * J * 1 * 1 + β * h * (1 + 1) / 2) =
      Real.exp (β * J) * Real.exp (β * h) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (β * J * -1 * -1 + β * h * (-1 + -1) / 2) =
      Real.exp (β * J) * Real.exp (-(β * h)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2]
  ring

private lemma det_transferMatrix (β J h : ℝ) :
    transferMatrix β J h true true * transferMatrix β J h false false -
      transferMatrix β J h true false * transferMatrix β J h false true =
    lambdaPlus β J h * lambdaMinus β J h := by
  simp only [transferMatrix, StatMech.Ising.spin, id_eq, ↓reduceIte, Bool.false_eq_true,
    lambdaPlus, lambdaMinus]
  have hpos : 0 ≤ Real.exp (2 * β * J) * Real.sinh (β * h) ^ 2 + Real.exp (-2 * β * J) := by
    positivity
  have hsq : Real.sqrt (Real.exp (2 * β * J) * Real.sinh (β * h) ^ 2 + Real.exp (-2 * β * J)) ^ 2 =
      Real.exp (2 * β * J) * Real.sinh (β * h) ^ 2 + Real.exp (-2 * β * J) :=
    Real.sq_sqrt hpos
  have hdiff : (Real.exp (β * J) * Real.cosh (β * h) +
      Real.sqrt (Real.exp (2 * β * J) * Real.sinh (β * h) ^ 2 + Real.exp (-2 * β * J))) *
      (Real.exp (β * J) * Real.cosh (β * h) -
        Real.sqrt (Real.exp (2 * β * J) * Real.sinh (β * h) ^ 2 + Real.exp (-2 * β * J))) =
      Real.exp (2 * β * J) * (Real.cosh (β * h) ^ 2 - Real.sinh (β * h) ^ 2) -
        Real.exp (-2 * β * J) := by
    have hexp2 : Real.exp (β * J) ^ 2 = Real.exp (2 * β * J) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    nlinarith [hsq, hexp2]
  rw [hdiff, Real.cosh_sq_sub_sinh_sq, mul_one, ← Real.exp_add, ← Real.exp_add]
  congr 1 <;> congr 1 <;> ring

private lemma cayley_hamilton_bool (T : Matrix Bool Bool ℝ) (l₁ l₂ : ℝ)
    (htr : Matrix.trace T = l₁ + l₂)
    (hdet : T true true * T false false - T true false * T false true = l₁ * l₂) :
    T ^ 2 = (l₁ + l₂) • T - (l₁ * l₂) • (1 : Matrix Bool Bool ℝ) := by
  have htr' : T true true + T false false = l₁ + l₂ := by
    simpa [Matrix.trace, Fintype.sum_bool] using htr
  ext b b'
  fin_cases b <;> fin_cases b'
  · simp only [sq, Matrix.mul_apply, Fintype.sum_bool, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply_eq, mul_one]
    rw [← htr', ← hdet]; ring
  · simp only [sq, Matrix.mul_apply, Fintype.sum_bool, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, ne_eq, Bool.true_eq_false, not_false_eq_true, Matrix.one_apply_ne, mul_zero,
      sub_zero]
    rw [← htr']; ring
  · simp only [sq, Matrix.mul_apply, Fintype.sum_bool, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, ne_eq, Bool.false_eq_true, not_false_eq_true, Matrix.one_apply_ne, mul_zero,
      sub_zero]
    rw [← htr']; ring
  · simp only [sq, Matrix.mul_apply, Fintype.sum_bool, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply_eq, mul_one]
    rw [← htr', ← hdet]; ring

private lemma trace_pow_eq_sum_eig_pow (T : Matrix Bool Bool ℝ) (l₁ l₂ : ℝ)
    (htr : Matrix.trace T = l₁ + l₂)
    (hdet : T true true * T false false - T true false * T false true = l₁ * l₂) :
    ∀ N : ℕ, Matrix.trace (T ^ N) = l₁ ^ N + l₂ ^ N := by
  have hch := cayley_hamilton_bool T l₁ l₂ htr hdet
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    match N with
    | 0 => simp [Matrix.trace]; norm_num
    | 1 => simpa using htr
    | n + 2 =>
      have hpow : T ^ (n + 2) = (l₁ + l₂) • (T ^ (n + 1)) - (l₁ * l₂) • (T ^ n) := by
        calc T ^ (n + 2) = T ^ n * T ^ 2 := by rw [← pow_add]
          _ = T ^ n * ((l₁ + l₂) • T - (l₁ * l₂) • (1 : Matrix Bool Bool ℝ)) := by rw [hch]
          _ = (l₁ + l₂) • (T ^ n * T) - (l₁ * l₂) • (T ^ n * 1) := by
              rw [mul_sub, Matrix.mul_smul, Matrix.mul_smul]
          _ = (l₁ + l₂) • (T ^ (n + 1)) - (l₁ * l₂) • (T ^ n) := by rw [pow_succ, mul_one]
      rw [hpow, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, ih (n + 1) (by omega), ih n (by omega)]
      ring

private lemma abs_lambdaMinus_lt_lambdaPlus (β J h : ℝ) :
    |lambdaMinus β J h| < lambdaPlus β J h := by
  have hrad_pos : 0 < Real.exp (2 * β * J) * Real.sinh (β * h) ^ 2 + Real.exp (-2 * β * J) :=
    add_pos_of_nonneg_of_pos (by positivity) (Real.exp_pos _)
  have hsqrt_pos :
      0 < Real.sqrt (Real.exp (2 * β * J) * Real.sinh (β * h) ^ 2 + Real.exp (-2 * β * J)) :=
    Real.sqrt_pos.mpr hrad_pos
  have hcosh_pos : 0 < Real.exp (β * J) * Real.cosh (β * h) :=
    mul_pos (Real.exp_pos _) (Real.cosh_pos _)
  rw [abs_lt]
  unfold lambdaPlus lambdaMinus
  constructor <;> linarith

private lemma lambdaPlus_pos (β J h : ℝ) : 0 < lambdaPlus β J h :=
  lt_of_le_of_lt (abs_nonneg _) (abs_lambdaMinus_lt_lambdaPlus β J h)

-- Zero-field transfer matrix explicit powers:
-- `T₀ ^ k = ((μ₊^k + μ₋^k)/2) on diag, ((μ₊^k - μ₋^k)/2) off diag`
-- where `μ₊ = exp (β J) + exp (-β J) = 2 cosh (β J)`, `μ₋ = exp (β J) - exp (-β J) = 2 sinh (β J)`.
private lemma transferMatrix_zero_pow (β J : ℝ) :
    ∀ k : ℕ, ∀ b b' : Bool,
      (transferMatrix β J 0 ^ k) b b' =
        if b = b' then
          ((2 * Real.cosh (β * J)) ^ k + (2 * Real.sinh (β * J)) ^ k) / 2
        else
          ((2 * Real.cosh (β * J)) ^ k - (2 * Real.sinh (β * J)) ^ k) / 2 := by
  intro k
  induction k with
  | zero =>
    intro b b'
    by_cases hbb : b = b' <;> simp [hbb]
  | succ k ih =>
    intro b b'
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_bool]
    have hT : ∀ x y : Bool, transferMatrix β J 0 x y =
        if x = y then Real.exp (β * J) else Real.exp (-(β * J)) := fun x y => by
      cases x <;> cases y <;> simp [transferMatrix, StatMech.Ising.spin]
    have hexp_pos : Real.exp (β * J) = Real.cosh (β * J) + Real.sinh (β * J) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have hexp_neg : Real.exp (-(β * J)) = Real.cosh (β * J) - Real.sinh (β * J) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    cases b <;> cases b' <;> simp only [ih, hT, Bool.true_eq_false, Bool.false_eq_true,
      ↓reduceIte, hexp_pos, hexp_neg] <;> ring

-- Zero-field weighted sum `∑ σ, spin σ 0 * spin σ r * ∏ T₀(σ i, σ (i+1))`
-- equals `∑ b₀, ∑ b_r, spin b₀ * spin b_r * (T₀^r) b₀ b_r * (T₀^(N-r)) b_r b₀`.
private lemma sum_cycle_spin_corr_zero (T : Matrix Bool Bool ℝ) (N : ℕ) [NeZero N]
    (r : ℕ) (hr : r ≤ N) :
    (∑ σ : StatMech.ConfigSpace (ZMod N),
        StatMech.Ising.spin σ 0 * StatMech.Ising.spin σ (r : ZMod N) *
          ∏ i : ZMod N, T (σ i) (σ (i + 1))) =
      ∑ b₀ : Bool, ∑ b₁ : Bool,
        StatMech.Ising.spin id b₀ * StatMech.Ising.spin id b₁ *
          (T ^ r) b₀ b₁ * (T ^ (N - r)) b₁ b₀ := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Nat.cast_zero, Nat.sub_zero, pow_zero, Matrix.one_apply, Fintype.sum_bool,
      ↓reduceIte, Bool.true_eq_false, mul_one, mul_zero]
    have h1 : ∀ σ : StatMech.ConfigSpace (ZMod N),
        StatMech.Ising.spin σ 0 * StatMech.Ising.spin σ 0 = 1 := fun σ =>
      StatMech.Ising.spin_sq σ 0
    simp_rw [h1, one_mul]
    rw [← trace_pow_eq_sum_cycle T N]
    simp [Matrix.trace, StatMech.Ising.spin]
  · by_cases hrN : r = N
    · subst hrN
      simp only [ZMod.natCast_self, Nat.sub_self, pow_zero, Matrix.one_apply, Fintype.sum_bool,
        ↓reduceIte, Bool.true_eq_false, mul_one, mul_zero, zero_add]
      have h1 : ∀ σ : StatMech.ConfigSpace (ZMod r),
          StatMech.Ising.spin σ 0 * StatMech.Ising.spin σ 0 = 1 := fun σ =>
        StatMech.Ising.spin_sq σ 0
      simp_rw [h1, one_mul]
      rw [← trace_pow_eq_sum_cycle T r]
      simp [Matrix.trace, StatMech.Ising.spin]
    · -- `1 ≤ r < N`, so `r = a + 1` and `N - r = c + 1` with `N = a + 1 + (c + 1)`
      have hr_pos : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      have hNr_pos : 1 ≤ N - r := by omega
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' hr_pos
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' hNr_pos
      have hN_eq : N = (a + 1) + (c + 1) := by omega
      rw [hc, ha]
      simp_rw [matrix_pow_apply_eq_sum T a, matrix_pow_apply_eq_sum T c]
      -- Biject `(b₀, b₁, g₁ : Fin a → Bool, g₂ : Fin c → Bool)` with `σ : ZMod N → Bool`
      -- where `σ 0 = b₀`, `σ (1 + j) = g₁ j` (`j < a`), `σ (a + 1) = b₁`,
      -- and `σ (a + 2 + l) = g₂ l` (`l < c`)
      let toSig : ((Bool × Bool) × ((Fin a → Bool) × (Fin c → Bool))) →
          StatMech.ConfigSpace (ZMod N) := fun p i =>
        if hk0 : i.val = 0 then p.1.1
        else if hk1 : i.val < a + 1 then p.2.1 ⟨i.val - 1, by omega⟩
        else if hk2 : i.val = a + 1 then p.1.2
        else p.2.2 ⟨i.val - (a + 2), by have := ZMod.val_lt i; omega⟩
      let fromSig : StatMech.ConfigSpace (ZMod N) →
          ((Bool × Bool) × ((Fin a → Bool) × (Fin c → Bool))) := fun σ =>
        ((σ 0, σ ((a + 1 : ℕ) : ZMod N)),
          (fun j : Fin a => σ ((j.val + 1 : ℕ) : ZMod N),
           fun l : Fin c => σ ((a + 2 + l.val : ℕ) : ZMod N)))
      have hval_lt : ∀ m : ℕ, m < N → ((m : ZMod N).val) = m := fun m hm => by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm]
      have htoSig : ∀ (p : (Bool × Bool) × ((Fin a → Bool) × (Fin c → Bool)))
          (k : ℕ) (hk : k < N),
          toSig p (k : ZMod N) =
            if hk0 : k = 0 then p.1.1
            else if hk1 : k < a + 1 then p.2.1 ⟨k - 1, by omega⟩
            else if hk2 : k = a + 1 then p.1.2
            else p.2.2 ⟨k - (a + 2), by omega⟩ := by
        intro p k hk
        dsimp only [toSig]
        have hv : ((k : ZMod N).val) = k := hval_lt k hk
        by_cases hk0 : k = 0
        · split_ifs <;> first | rfl | omega
        · by_cases hk1 : k < a + 1
          · split_ifs <;> try omega
            exact congr_arg p.2.1 (Fin.ext (by simp [hv]))
          · by_cases hk2 : k = a + 1
            · split_ifs <;> first | rfl | omega
            · split_ifs <;> try omega
              exact congr_arg p.2.2 (Fin.ext (by simp [hv]))
      have hleft : Function.LeftInverse fromSig toSig := by
        intro ⟨⟨b₀, b₁⟩, ⟨g₁, g₂⟩⟩
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
        · dsimp only [fromSig]; rw [← Nat.cast_zero, htoSig _ 0 (by omega)]; simp
        · dsimp only [fromSig]
          rw [htoSig _ (a + 1) (by omega)]
          simp only [Nat.succ_ne_zero, lt_irrefl, ↓reduceDIte]
        · ext j
          dsimp only [fromSig]
          rw [htoSig _ (j.val + 1) (by omega)]
          simp only [Nat.succ_ne_zero, show j.val + 1 < a + 1 by omega, ↓reduceDIte,
            Nat.add_sub_cancel]
        · ext l
          dsimp only [fromSig]
          rw [htoSig _ (a + 2 + l.val) (by omega)]
          have h1 : a + 2 + l.val ≠ 0 := by omega
          have h2 : ¬ (a + 2 + l.val < a + 1) := by omega
          have h3 : a + 2 + l.val ≠ a + 1 := by omega
          simp only [h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hright : Function.RightInverse fromSig toSig := by
        intro σ
        ext i
        have hi : i.val < N := ZMod.val_lt i
        dsimp only [toSig, fromSig]
        by_cases hk0 : i.val = 0
        · simp only [hk0, ↓reduceDIte]
          have : i = 0 := by
            rw [← ZMod.natCast_zmod_val i, hk0, Nat.cast_zero]
          rw [this]
        · by_cases hk1 : i.val < a + 1
          · simp only [hk0, hk1, ↓reduceDIte]
            have : ((i.val - 1 + 1 : ℕ) : ZMod N) = i := by
              rw [show i.val - 1 + 1 = i.val by omega, ZMod.natCast_zmod_val]
            rw [this]
          · by_cases hk2 : i.val = a + 1
            · split_ifs
              have : ((a + 1 : ℕ) : ZMod N) = i := by
                rw [← hk2, ZMod.natCast_zmod_val]
              rw [this]
            · split_ifs
              have : ((a + 2 + (i.val - (a + 2)) : ℕ) : ZMod N) = i := by
                rw [show a + 2 + (i.val - (a + 2)) = i.val by omega, ZMod.natCast_zmod_val]
              rw [this]
      let e : ((Bool × Bool) × ((Fin a → Bool) × (Fin c → Bool))) ≃
          StatMech.ConfigSpace (ZMod N) :=
        ⟨toSig, fromSig, hleft, hright⟩
      rw [← Equiv.sum_comp e]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b₀ _ => Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Fintype.sum_prod_type]
      have hmul_sum : ∀ (s : ℝ) (f : (Fin a → Bool) → ℝ) (g : (Fin c → Bool) → ℝ),
          s * (∑ x, f x) * (∑ y, g y) = ∑ x, ∑ y, s * f x * g y := fun s f g => by
        conv_lhs => arg 1; rw [Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => Finset.mul_sum ..
      rw [hmul_sum]
      refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => ?_
      -- Match the spin factor and the `N`-fold product of transfer matrix entries!
      have hσ0 : e ((b₀, b₁), (g₁, g₂)) 0 = b₀ := by
        change toSig ((b₀, b₁), (g₁, g₂)) 0 = b₀
        rw [← Nat.cast_zero, htoSig _ 0 (by omega)]; simp
      have hσr : e ((b₀, b₁), (g₁, g₂)) ((a + 1 : ℕ) : ZMod N) = b₁ := by
        change toSig ((b₀, b₁), (g₁, g₂)) ((a + 1 : ℕ) : ZMod N) = b₁
        rw [htoSig _ (a + 1) (by omega)]
        simp only [Nat.succ_ne_zero, lt_irrefl, ↓reduceDIte]
      have hspin : StatMech.Ising.spin (e ((b₀, b₁), (g₁, g₂))) 0 *
          StatMech.Ising.spin (e ((b₀, b₁), (g₁, g₂))) ((a + 1 : ℕ) : ZMod N) =
          StatMech.Ising.spin id b₀ * StatMech.Ising.spin id b₁ := by
        simp only [StatMech.Ising.spin, id_eq, hσ0, hσr]
      rw [hspin]
      -- Split `∏ i : ZMod N` into `∏ k : Fin (a + 1)` and `∏ l : Fin (c + 1)`
      have hprod_split :
          (∏ i : ZMod N, T (e ((b₀, b₁), (g₁, g₂)) i) (e ((b₀, b₁), (g₁, g₂)) (i + 1))) =
          ((∏ k : Fin a, T (if h : k.val = 0 then b₀ else g₁ ⟨k.val - 1, by omega⟩) (g₁ k)) *
            T (if h : a = 0 then b₀ else g₁ ⟨a - 1, by omega⟩) b₁) *
          ((∏ l : Fin c, T (if h : l.val = 0 then b₁ else g₂ ⟨l.val - 1, by omega⟩) (g₂ l)) *
            T (if h : c = 0 then b₁ else g₂ ⟨c - 1, by omega⟩) b₀) := by
        let σ := e ((b₀, b₁), (g₁, g₂))
        have hstep : (∏ i : ZMod N, T (σ i) (σ (i + 1))) =
            ∏ k : Fin N, T (σ (k.val : ZMod N)) (σ ((k.val + 1 : ℕ) : ZMod N)) := by
          let eZ : Fin N ≃ ZMod N :=
            { toFun := fun k => (k.val : ZMod N)
              invFun := fun i => ⟨i.val, ZMod.val_lt i⟩
              left_inv := fun k => by ext; exact hval_lt k.val k.isLt
              right_inv := fun i => ZMod.natCast_zmod_val i }
          rw [← Equiv.prod_comp eZ]
          refine Finset.prod_congr rfl fun k _ => by simp [eZ, Nat.cast_add]
        rw [hstep]
        -- Reindex `Fin N` as `Fin ((a + 1) + (c + 1))`
        have hfin : (∏ k : Fin N, T (σ (k.val : ZMod N)) (σ ((k.val + 1 : ℕ) : ZMod N))) =
            (∏ k : Fin (a + 1), T (σ (k.val : ZMod N)) (σ ((k.val + 1 : ℕ) : ZMod N))) *
            (∏ l : Fin (c + 1), T (σ ((a + 1 + l.val : ℕ) : ZMod N))
              (σ ((a + 1 + l.val + 1 : ℕ) : ZMod N))) := by
          let eCast : Fin ((a + 1) + (c + 1)) ≃ Fin N := finCongr hN_eq.symm
          rw [← Equiv.prod_comp eCast, Fin.prod_univ_add]
          simp [eCast, Fin.val_castAdd, Fin.val_natAdd]
        rw [hfin, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        congr 1
        · congr 1
          · refine Finset.prod_congr rfl fun k _ => ?_
            have hnext : σ ((k.val + 1 : ℕ) : ZMod N) = g₁ k := by
              change toSig ((b₀, b₁), (g₁, g₂)) ((k.val + 1 : ℕ) : ZMod N) = g₁ k
              rw [htoSig _ (k.val + 1) (by omega)]
              simp only [Nat.succ_ne_zero, show k.val + 1 < a + 1 by omega, ↓reduceDIte,
                Nat.add_sub_cancel]
            have hcur : σ (k.val : ZMod N) =
                if h : k.val = 0 then b₀ else g₁ ⟨k.val - 1, by omega⟩ := by
              change toSig ((b₀, b₁), (g₁, g₂)) ((k.val : ℕ) : ZMod N) = _
              rw [htoSig _ k.val (by omega)]
              split_ifs <;> first | rfl | omega
            rw [Fin.val_castSucc, hcur, hnext]
          · have hnext : σ ((a + 1 : ℕ) : ZMod N) = b₁ := hσr
            have hcur : σ (a : ZMod N) = if h : a = 0 then b₀ else g₁ ⟨a - 1, by omega⟩ := by
              change toSig ((b₀, b₁), (g₁, g₂)) ((a : ℕ) : ZMod N) = _
              rw [htoSig _ a (by omega)]
              split_ifs <;> first | rfl | omega
            simp only [Fin.val_last, hcur, hnext]
        · congr 1
          · refine Finset.prod_congr rfl fun l _ => ?_
            have hnext : σ ((a + 1 + l.val + 1 : ℕ) : ZMod N) = g₂ l := by
              change toSig ((b₀, b₁), (g₁, g₂)) ((a + 1 + l.val + 1 : ℕ) : ZMod N) = g₂ l
              rw [htoSig _ (a + 1 + l.val + 1) (by omega)]
              have h1 : a + 1 + l.val + 1 ≠ 0 := by omega
              have h2 : ¬ (a + 1 + l.val + 1 < a + 1) := by omega
              have h3 : a + 1 + l.val + 1 ≠ a + 1 := by omega
              simp only [h1, h2, h3, ↓reduceDIte]
              exact congr_arg g₂ (Fin.ext (by dsimp; omega))
            have hcur : σ ((a + 1 + l.val : ℕ) : ZMod N) =
                if h : l.val = 0 then b₁ else g₂ ⟨l.val - 1, by omega⟩ := by
              change toSig ((b₀, b₁), (g₁, g₂)) ((a + 1 + l.val : ℕ) : ZMod N) = _
              rw [htoSig _ (a + 1 + l.val) (by omega)]
              split_ifs <;> first | rfl | omega | exact congr_arg g₂ (Fin.ext (by dsimp; omega))
            rw [Fin.val_castSucc, hcur, hnext]
          · have hnext : σ ((a + 1 + c + 1 : ℕ) : ZMod N) = b₀ := by
              have hwrap : ((a + 1 + c + 1 : ℕ) : ZMod N) = 0 := by
                rw [show a + 1 + c + 1 = N by omega, ZMod.natCast_self]
              rw [hwrap]; exact hσ0
            have hcur : σ ((a + 1 + c : ℕ) : ZMod N) =
                if h : c = 0 then b₁ else g₂ ⟨c - 1, by omega⟩ := by
              change toSig ((b₀, b₁), (g₁, g₂)) ((a + 1 + c : ℕ) : ZMod N) = _
              rw [htoSig _ (a + 1 + c) (by omega)]
              split_ifs <;> first | rfl | omega | exact congr_arg g₂ (Fin.ext (by dsimp; omega))
            simp only [Fin.val_last, hcur, hnext]
      rw [hprod_split]
      ring

private lemma gibbsAvg_spin_corr_zero (N : ℕ) [NeZero N] (J β : ℝ) (i : ZMod N)
    (r : ℕ) (hr : r ≤ N) :
    gibbsAvg N J β 0 (fun σ => StatMech.Ising.spin σ i *
        StatMech.Ising.spin σ (i + (r : ZMod N))) =
      (reducedCoupling J β ^ r + reducedCoupling J β ^ (N - r)) /
        (1 + reducedCoupling J β ^ N) := by
  -- Shift by `i` on `ZMod N` to reduce to `i = 0`
  have hshift :
      (∑ σ : StatMech.ConfigSpace (ZMod N),
        StatMech.Ising.spin σ i * StatMech.Ising.spin σ (i + (r : ZMod N)) *
          Real.exp (-β * chainEnergy N J 0 σ)) =
      ∑ σ : StatMech.ConfigSpace (ZMod N),
        StatMech.Ising.spin σ 0 * StatMech.Ising.spin σ (r : ZMod N) *
          Real.exp (-β * chainEnergy N J 0 σ) := by
    let rot : StatMech.ConfigSpace (ZMod N) ≃ StatMech.ConfigSpace (ZMod N) :=
      { toFun := fun σ j => σ (j + i)
        invFun := fun σ j => σ (j - i)
        left_inv := fun σ => by ext j; simp
        right_inv := fun σ => by ext j; simp }
    conv_rhs => rw [← Equiv.sum_comp rot]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have henergy : chainEnergy N J 0 (rot σ) = chainEnergy N J 0 σ := by
      simp only [chainEnergy, zero_mul, sub_zero]
      congr 1
      have h := Equiv.sum_comp (Equiv.addRight i)
        (fun j : ZMod N => StatMech.Ising.spin σ j * StatMech.Ising.spin σ (j + 1))
      simpa [rot, StatMech.Ising.spin, add_assoc, add_comm] using h
    rw [henergy]
    have h0 : StatMech.Ising.spin (rot σ) 0 = StatMech.Ising.spin σ i := by
      simp [rot, StatMech.Ising.spin]
    have hr' : StatMech.Ising.spin (rot σ) (r : ZMod N) =
        StatMech.Ising.spin σ (i + (r : ZMod N)) := by
      simp [rot, StatMech.Ising.spin, add_comm]
    rw [h0, hr']
  unfold gibbsAvg
  rw [hshift]
  simp_rw [exp_neg_beta_chainEnergy]
  rw [sum_cycle_spin_corr_zero (transferMatrix β J 0) N r hr, chainZ_eq_trace_pow]
  -- Evaluate numerator and denominator using `transferMatrix_zero_pow`
  have hnum : (∑ b₀ : Bool, ∑ b₁ : Bool,
        StatMech.Ising.spin id b₀ * StatMech.Ising.spin id b₁ *
          (transferMatrix β J 0 ^ r) b₀ b₁ * (transferMatrix β J 0 ^ (N - r)) b₁ b₀) =
      (2 * Real.cosh (β * J)) ^ r * (2 * Real.sinh (β * J)) ^ (N - r) +
        (2 * Real.sinh (β * J)) ^ r * (2 * Real.cosh (β * J)) ^ (N - r) := by
    simp only [Fintype.sum_bool, StatMech.Ising.spin, id_eq, ↓reduceIte, Bool.true_eq_false,
      Bool.false_eq_true, transferMatrix_zero_pow]
    ring
  have hden : Matrix.trace (transferMatrix β J 0 ^ N) =
      (2 * Real.cosh (β * J)) ^ N + (2 * Real.sinh (β * J)) ^ N := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_bool, transferMatrix_zero_pow,
      ↓reduceIte]
    ring
  rw [hnum, hden]
  have hc_pos : 0 < 2 * Real.cosh (β * J) := mul_pos (by norm_num) (Real.cosh_pos _)
  have hcN_ne : (2 * Real.cosh (β * J)) ^ N ≠ 0 := pow_ne_zero N hc_pos.ne'
  have ht_eq : reducedCoupling J β = (2 * Real.sinh (β * J)) / (2 * Real.cosh (β * J)) := by
    rw [reducedCoupling, Real.tanh_eq_sinh_div_cosh]
    field_simp [hc_pos.ne']
  rw [ht_eq, div_pow, div_pow, div_pow]
  have hpow_add : (2 * Real.cosh (β * J)) ^ r * (2 * Real.cosh (β * J)) ^ (N - r) =
      (2 * Real.cosh (β * J)) ^ N := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  have hcr_ne : (2 * Real.cosh (β * J)) ^ r ≠ 0 := pow_ne_zero r hc_pos.ne'
  have hcNr_ne : (2 * Real.cosh (β * J)) ^ (N - r) ≠ 0 := pow_ne_zero (N - r) hc_pos.ne'
  have hden_pos : 0 < (2 * Real.cosh (β * J)) ^ N + (2 * Real.sinh (β * J)) ^ N := by
    have hlt : |2 * Real.sinh (β * J)| < 2 * Real.cosh (β * J) := by
      have h1 := Real.cosh_sq_sub_sinh_sq (β * J)
      rw [abs_lt]
      constructor <;> nlinarith [Real.cosh_pos (β * J)]
    have hpow_lt : |(2 * Real.sinh (β * J)) ^ N| < (2 * Real.cosh (β * J)) ^ N := by
      rw [abs_pow]
      exact pow_lt_pow_left₀ hlt (abs_nonneg _) (NeZero.ne N)
    linarith [neg_abs_le ((2 * Real.sinh (β * J)) ^ N)]
  have hden2_ne : 1 + (2 * Real.sinh (β * J)) ^ N / (2 * Real.cosh (β * J)) ^ N ≠ 0 := by
    have : 1 + (2 * Real.sinh (β * J)) ^ N / (2 * Real.cosh (β * J)) ^ N =
        ((2 * Real.cosh (β * J)) ^ N + (2 * Real.sinh (β * J)) ^ N) /
          (2 * Real.cosh (β * J)) ^ N := by
      field_simp [hcN_ne]
    rw [this]
    exact div_ne_zero hden_pos.ne' hcN_ne
  rw [div_eq_div_iff hden_pos.ne' hden2_ne]
  field_simp [hcN_ne, hcr_ne, hcNr_ne]
  have h1 : (2 * Real.cosh (β * J)) ^ N =
      (2 * Real.cosh (β * J)) ^ r * (2 * Real.cosh (β * J)) ^ (N - r) := hpow_add.symm
  rw [h1]
  ring

private lemma chainEnergy_eq_cycleGraph_hamiltonian (n : ℕ) (h : ℝ)
    (σ : StatMech.ConfigSpace (Fin (n + 3))) :
    chainEnergy (n + 3) 1 h σ =
      StatMech.Ising.hamiltonian (SimpleGraph.cycleGraph (n + 3)) h σ := by
  unfold chainEnergy StatMech.Ising.hamiltonian
  have hbond :
      (∑ i : Fin (n + 3), StatMech.Ising.spin σ i * StatMech.Ising.spin σ (i + 1)) =
      ∑ e ∈ (SimpleGraph.cycleGraph (n + 3)).edgeFinset, StatMech.Ising.bond σ e := by
    have hfin_add_sub : ∀ a b : Fin (n + 3), a - b = 1 ↔ b + 1 = a := fun a b => by
      have h1 : (1 : Fin (n + 3)).val = 1 := by
        rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      have ha := a.isLt; have hb := b.isLt
      simp only [Fin.ext_iff, Fin.val_sub, Fin.val_add, h1]
      by_cases hba : b.val ≤ a.val
      · have hsub : (n + 3 - b.val + a.val) % (n + 3) = a.val - b.val := by
          rw [show n + 3 - b.val + a.val = (a.val - b.val) + (n + 3) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub]
        by_cases hbl : b.val + 1 < n + 3
        · rw [Nat.mod_eq_of_lt hbl]; omega
        · have hb_eq : b.val = n + 2 := by omega
          rw [show b.val + 1 = n + 3 by omega, Nat.mod_self]; omega
      · have hsub : (n + 3 - b.val + a.val) % (n + 3) = n + 3 - b.val + a.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [hsub]
        by_cases hbl : b.val + 1 < n + 3
        · rw [Nat.mod_eq_of_lt hbl]; omega
        · have hb_eq : b.val = n + 2 := by omega
          rw [show b.val + 1 = n + 3 by omega, Nat.mod_self]; omega
    refine Finset.sum_bij (fun (i : Fin (n + 3)) _ => s(i, i + 1)) ?_ ?_ ?_ ?_
    · intro i _
      rw [SimpleGraph.mem_edgeFinset]
      change (SimpleGraph.cycleGraph (n + 3)).Adj i (i + 1)
      rw [SimpleGraph.cycleGraph_adj]
      right
      exact (hfin_add_sub (i + 1) i).mpr rfl
    · intro i _ j _ hij
      rw [Sym2.eq_iff] at hij
      rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · exfalso
        have hi := i.isLt; have hj := j.isLt
        have h1' := congr_arg Fin.val h1
        have h2' := congr_arg Fin.val h2
        have hv1 : (1 : Fin (n + 3)).val = 1 := by
          rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
        simp only [Fin.val_add, hv1] at h1' h2'
        by_cases hjl : j.val + 1 < n + 3
        · rw [Nat.mod_eq_of_lt hjl] at h1'
          by_cases hil : i.val + 1 < n + 3
          · rw [Nat.mod_eq_of_lt hil] at h2'; omega
          · rw [show i.val + 1 = n + 3 by omega, Nat.mod_self] at h2'; omega
        · rw [show j.val + 1 = n + 3 by omega, Nat.mod_self] at h1'
          rw [show i.val + 1 = 1 by omega, Nat.mod_eq_of_lt (by omega)] at h2'; omega
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e with
      | h a b =>
        change (SimpleGraph.cycleGraph (n + 3)).Adj a b at he
        rw [SimpleGraph.cycleGraph_adj] at he
        rcases he with h1 | h2
        · refine ⟨b, Finset.mem_univ b, ?_⟩
          rw [(hfin_add_sub a b).mp h1, Sym2.eq_swap]
        · refine ⟨a, Finset.mem_univ a, ?_⟩
          rw [(hfin_add_sub b a).mp h2]
    · intro i _
      rfl
  change -1 * (∑ i : Fin (n + 3), StatMech.Ising.spin σ i * StatMech.Ising.spin σ (i + 1)) -
      h * ∑ i : Fin (n + 3), StatMech.Ising.spin σ i = _
  rw [hbond]
  ring

private lemma analyticAt_sqrt_of_pos {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have hev : Real.sqrt =ᶠ[𝓝 x] fun u => Real.exp ((1 / 2 : ℝ) * Real.log u) := by
    filter_upwards [Ioi_mem_nhds hx] with u (hu : 0 < u)
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hu, mul_comm]
  exact ((analyticAt_const.mul (analyticAt_id.log hx)).rexp').congr hev.symm

private lemma analyticOn_freeEnergy (J : ℝ) :
    AnalyticOn ℝ (freeEnergy J) (Set.prod (Set.Ioi 0) Set.univ) := by
  intro p hp
  have hp1 : 0 < p.1 := hp.1
  have hfst : AnalyticAt ℝ (fun q : ℝ × ℝ => q.1) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt p
  have hsnd : AnalyticAt ℝ (fun q : ℝ × ℝ => q.2) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt p
  have hexp_a : AnalyticAt ℝ (fun q : ℝ × ℝ => Real.exp (q.1 * J)) p :=
    (hfst.mul analyticAt_const).rexp'
  have hcosh_a : AnalyticAt ℝ (fun q : ℝ × ℝ => Real.cosh (q.1 * q.2)) p := by
    have heq : (fun q : ℝ × ℝ => Real.cosh (q.1 * q.2)) =
        fun q => (Real.exp (q.1 * q.2) + Real.exp (-(q.1 * q.2))) / 2 := by
      ext q; exact Real.cosh_eq _
    rw [heq]
    exact (((hfst.mul hsnd).rexp').add ((hfst.mul hsnd).neg.rexp')).div analyticAt_const
      (by norm_num)
  have hsinh_a : AnalyticAt ℝ (fun q : ℝ × ℝ => Real.sinh (q.1 * q.2)) p := by
    have heq : (fun q : ℝ × ℝ => Real.sinh (q.1 * q.2)) =
        fun q => (Real.exp (q.1 * q.2) - Real.exp (-(q.1 * q.2))) / 2 := by
      ext q; exact Real.sinh_eq _
    rw [heq]
    exact (((hfst.mul hsnd).rexp').sub ((hfst.mul hsnd).neg.rexp')).div analyticAt_const
      (by norm_num)
  have hrad_a : AnalyticAt ℝ (fun q : ℝ × ℝ =>
      Real.exp (2 * q.1 * J) * Real.sinh (q.1 * q.2) ^ 2 + Real.exp (-2 * q.1 * J)) p :=
    ((((analyticAt_const.mul hfst).mul analyticAt_const).rexp').mul (hsinh_a.pow 2)).add
      (((analyticAt_const.mul hfst).mul analyticAt_const).rexp')
  have hrad_pos : 0 < Real.exp (2 * p.1 * J) * Real.sinh (p.1 * p.2) ^ 2 +
      Real.exp (-2 * p.1 * J) :=
    add_pos_of_nonneg_of_pos (by positivity) (Real.exp_pos _)
  have hsqrt_rad : AnalyticAt ℝ (fun q : ℝ × ℝ =>
      Real.sqrt (Real.exp (2 * q.1 * J) * Real.sinh (q.1 * q.2) ^ 2 + Real.exp (-2 * q.1 * J)))
      p :=
    AnalyticAt.comp (g := Real.sqrt)
      (f := fun q : ℝ × ℝ =>
        Real.exp (2 * q.1 * J) * Real.sinh (q.1 * q.2) ^ 2 + Real.exp (-2 * q.1 * J))
      (analyticAt_sqrt_of_pos hrad_pos) hrad_a
  have hlp_a : AnalyticAt ℝ (fun q : ℝ × ℝ => lambdaPlus q.1 J q.2) p :=
    (hexp_a.mul hcosh_a).add hsqrt_rad
  have hlog_a : AnalyticAt ℝ (fun q : ℝ × ℝ => Real.log (lambdaPlus q.1 J q.2)) p :=
    AnalyticAt.comp (g := Real.log) (f := fun q : ℝ × ℝ => lambdaPlus q.1 J q.2)
      (analyticAt_log (lambdaPlus_pos p.1 J p.2)) hlp_a
  have hfull : AnalyticAt ℝ (freeEnergy J) p :=
    ((hfst.inv hp1.ne').mul hlog_a).neg
  exact hfull.analyticWithinAt

private lemma hasDerivAt_freeEnergy_h (J β h : ℝ) (hβ : 0 < β) :
    HasDerivAt (fun h' => freeEnergy J (β, h')) (-(magnetization J β h)) h := by
  let A : ℝ := Real.exp (β * J) * Real.cosh (β * h)
  let R : ℝ := Real.exp (2 * β * J) * Real.sinh (β * h) ^ 2 + Real.exp (-2 * β * J)
  let B : ℝ := Real.sqrt R
  have hR_pos : 0 < R := add_pos_of_nonneg_of_pos (by positivity) (Real.exp_pos _)
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hR_pos
  have hlp_pos : 0 < lambdaPlus β J h := lambdaPlus_pos β J h
  have hbh : HasDerivAt (fun h' => β * h') β h := by
    simpa using (hasDerivAt_id h).const_mul β
  have hA_d : HasDerivAt (fun h' => Real.exp (β * J) * Real.cosh (β * h'))
      (Real.exp (β * J) * (Real.sinh (β * h) * β)) h :=
    ((Real.hasDerivAt_cosh (β * h)).comp h hbh).const_mul _
  have hsinh_d : HasDerivAt (fun h' => Real.sinh (β * h')) (Real.cosh (β * h) * β) h :=
    (Real.hasDerivAt_sinh (β * h)).comp h hbh
  have hR_d : HasDerivAt (fun h' =>
      Real.exp (2 * β * J) * Real.sinh (β * h') ^ 2 + Real.exp (-2 * β * J))
      (Real.exp (2 * β * J) * (2 * Real.sinh (β * h) ^ 1 * (Real.cosh (β * h) * β))) h := by
    have h1 := ((hsinh_d.pow 2).const_mul (Real.exp (2 * β * J))).add_const (Real.exp (-2 * β * J))
    simpa using h1
  have hB_d : HasDerivAt (fun h' =>
      Real.sqrt (Real.exp (2 * β * J) * Real.sinh (β * h') ^ 2 + Real.exp (-2 * β * J)))
      (Real.exp (2 * β * J) * (2 * Real.sinh (β * h) ^ 1 * (Real.cosh (β * h) * β)) /
        (2 * B)) h := by
    have h1 : HasDerivAt (fun h' =>
        Real.sqrt (Real.exp (2 * β * J) * Real.sinh (β * h') ^ 2 + Real.exp (-2 * β * J)))
        (1 / (2 * B) *
          (Real.exp (2 * β * J) * (2 * Real.sinh (β * h) ^ 1 * (Real.cosh (β * h) * β)))) h :=
      (Real.hasDerivAt_sqrt hR_pos.ne').comp h hR_d
    convert h1 using 1
    ring
  have hlp_d : HasDerivAt (fun h' => lambdaPlus β J h')
      (Real.exp (β * J) * (Real.sinh (β * h) * β) +
        Real.exp (2 * β * J) * (2 * Real.sinh (β * h) ^ 1 * (Real.cosh (β * h) * β)) /
          (2 * B)) h :=
    hA_d.add hB_d
  have hlog_d : HasDerivAt (fun h' => Real.log (lambdaPlus β J h'))
      ((Real.exp (β * J) * (Real.sinh (β * h) * β) +
        Real.exp (2 * β * J) * (2 * Real.sinh (β * h) ^ 1 * (Real.cosh (β * h) * β)) /
          (2 * B)) / lambdaPlus β J h) h :=
    hlp_d.log hlp_pos.ne'
  have hf_d : HasDerivAt (fun h' => freeEnergy J (β, h'))
      (-(β⁻¹ * ((Real.exp (β * J) * (Real.sinh (β * h) * β) +
        Real.exp (2 * β * J) * (2 * Real.sinh (β * h) ^ 1 * (Real.cosh (β * h) * β)) /
          (2 * B)) / lambdaPlus β J h))) h :=
    (hlog_d.const_mul β⁻¹).neg
  convert hf_d using 1
  have hB_eq : B =
      Real.exp (β * J) * Real.sqrt (Real.sinh (β * h) ^ 2 + Real.exp (-4 * β * J)) := by
    dsimp only [B, R]
    rw [← Real.sqrt_sq (Real.exp_pos (β * J)).le, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    have h1 : Real.exp (β * J) ^ 2 = Real.exp (2 * β * J) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (2 * β * J) * Real.exp (-4 * β * J) = Real.exp (-2 * β * J) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1, mul_add, h2]
  have hM_pos : 0 < Real.sqrt (Real.sinh (β * h) ^ 2 + Real.exp (-4 * β * J)) :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (Real.exp_pos _))
  have hexp2 : Real.exp (2 * β * J) = Real.exp (β * J) * Real.exp (β * J) := by
    rw [← Real.exp_add]; congr 1; ring
  have hlp_eq : lambdaPlus β J h = Real.exp (β * J) * Real.cosh (β * h) + B := rfl
  unfold magnetization
  rw [hlp_eq, hB_eq] at hlp_pos ⊢
  rw [hexp2]
  field_simp [hβ.ne', hM_pos.ne', (Real.exp_pos (β * J)).ne', hlp_pos.ne']
  ring

private lemma tendsto_freeEnergy (J h β : ℝ) (hβ : 0 < β) :
    Tendsto (fun n : ℕ => -((β * (n + 1))⁻¹ * Real.log (chainZ (n + 1) J β h)))
      atTop (𝓝 (freeEnergy J (β, h))) := by
  have hlp_pos : 0 < lambdaPlus β J h := lambdaPlus_pos β J h
  let ρ : ℝ := lambdaMinus β J h / lambdaPlus β J h
  have hρ_lt : |ρ| < 1 := by
    dsimp only [ρ]
    rw [abs_div, abs_of_pos hlp_pos, div_lt_one hlp_pos]
    exact abs_lambdaMinus_lt_lambdaPlus β J h
  have hρ_tend : Tendsto (fun n : ℕ => ρ ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hρ_lt).comp (tendsto_add_atTop_nat 1)
  have h1ρ_tend : Tendsto (fun n : ℕ => 1 + ρ ^ (n + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hρ_tend
  have hlog1ρ_tend : Tendsto (fun n : ℕ => Real.log (1 + ρ ^ (n + 1))) atTop (𝓝 0) := by
    have h1 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1ρ_tend
    rw [Real.log_one] at h1
    exact h1
  have hdiv_tend : Tendsto (fun n : ℕ => Real.log (1 + ρ ^ (n + 1)) / ((n : ℝ) + 1))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv] using hlog1ρ_tend.mul hinv
  have hfull : Tendsto (fun n : ℕ =>
      -(β⁻¹ * (Real.log (lambdaPlus β J h) + Real.log (1 + ρ ^ (n + 1)) / ((n : ℝ) + 1))))
      atTop (𝓝 (-(β⁻¹ * (Real.log (lambdaPlus β J h) + 0)))) :=
    ((tendsto_const_nhds.add hdiv_tend).const_mul β⁻¹).neg
  rw [add_zero] at hfull
  refine hfull.congr' ?_
  filter_upwards [h1ρ_tend.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
  have hZ : chainZ (n + 1) J β h = lambdaPlus β J h ^ (n + 1) * (1 + ρ ^ (n + 1)) := by
    rw [chainZ_eq_trace_pow,
      trace_pow_eq_sum_eig_pow _ _ _ (trace_transferMatrix β J h) (det_transferMatrix β J h)]
    dsimp only [ρ]
    rw [div_pow]
    field_simp [(pow_pos hlp_pos (n + 1)).ne']
  rw [hZ, Real.log_mul (pow_pos hlp_pos (n + 1)).ne' (Set.mem_Ioi.mp hn).ne', Real.log_pow]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hβ.ne', hn1]

private lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_lt_one (Real.cosh_pos x), abs_lt]
  have h := Real.cosh_sq_sub_sinh_sq x
  constructor <;> nlinarith [Real.cosh_pos x]

end Helpers

/-- **Transfer-matrix solution of the periodic Ising chain.** For `N ≥ 1` spins on the
periodic chain (sites `ZMod N`, with `σ_{N+1} = σ_1`), coupling `J`, field `h` and inverse
temperature `β > 0`, let `H_N(σ) = -J ∑_i σ_i σ_{i+1} - h ∑_i σ_i` be `chainEnergy` (so the
bond term is `-J` for `N = 1` and counts `σ_1 σ_2` twice for `N = 2`) with partition function
`Z_N = chainZ`. Let `T = transferMatrix` be the symmetric `2 × 2` transfer matrix with
`T_{s s'} = exp (β J s s' + ½ β h (s + s'))`, and `λ± = lambdaPlus/lambdaMinus` its eigenvalues.

* `Z_N = tr T^N = λ₊^N + λ₋^N`, and `λ₊ > |λ₋| ≥ 0`.
* The free energy per spin `f(β, h) = -lim_{N → ∞} (βN)⁻¹ ln Z_N` exists and equals
  `-β⁻¹ ln λ₊` (`freeEnergy`); it is real-analytic on `(0, ∞) × ℝ`, so the chain has no phase
  transition.
* The magnetization per spin `m = -∂f/∂h` is `magnetization`, i.e.
  `sinh(βh) / √(sinh²(βh) + e^{-4βJ})`, continuous in `h` with `m(β, 0) = 0` for every
  `β > 0` and either sign of `J`: there is no spontaneous magnetization.
* At `h = 0`, with `t = tanh(βJ)`, the spin correlations are
  `⟨σ_i σ_{i+r}⟩_N = (t^r + t^{N-r}) / (1 + t^N)` for `0 ≤ r ≤ N`, tending to `t^r` as
  `N → ∞`; for `J ≠ 0` the correlation length `-1 / ln |t|` (`corrLength`) is positive, hence
  finite, at every `β > 0`.
* For `3 ≤ N` at unit coupling, `chainEnergy` and `chainZ` agree with
  `StatMech.Ising.hamiltonian` and `StatMech.Ising.isingZ` on Mathlib's `N`-cycle graph
  `SimpleGraph.cycleGraph N`, whose vertex type `Fin N` is `ZMod N` for `N ≥ 1`.

Sources: M. E. Peskin, "Solution of the 1-Dimensional Ising Model", Physics 212 (Statistical
Mechanics) lecture notes, Stanford University, Eqs. (10)–(12), (20)–(26) and (32)–(38);
K. K. Likharev, _Essential Graduate Physics: Statistical Mechanics_, Sec. 4.5; E. Ising,
_Beitrag zur Theorie des Ferromagnetismus_, Zeitschrift für Physik 31 (1925), 253–258;
H. A. Kramers and G. H. Wannier, _Physical Review_ 60 (1941), 252–262; L. Susskind, The
Theoretical Minimum, Statistical Mechanics, lecture 9. -/
public theorem ising_chain_transfer_matrix_solution :
    (∀ (N : ℕ) [NeZero N], 1 ≤ N → ∀ (J h β : ℝ), 0 < β →
      chainZ N J β h = Matrix.trace (transferMatrix β J h ^ N) ∧
      Matrix.trace (transferMatrix β J h ^ N) =
        lambdaPlus β J h ^ N + lambdaMinus β J h ^ N ∧
      (∀ b b' : Bool, transferMatrix β J h b b' = transferMatrix β J h b' b) ∧
      |lambdaMinus β J h| < lambdaPlus β J h ∧
      0 ≤ |lambdaMinus β J h| ∧
      (∀ (i : ZMod N) (r : ℕ), r ≤ N →
        gibbsAvg N J β 0 (fun σ => StatMech.Ising.spin σ i *
          StatMech.Ising.spin σ (i + (r : ZMod N))) =
          (reducedCoupling J β ^ r + reducedCoupling J β ^ (N - r)) /
            (1 + reducedCoupling J β ^ N))) ∧
    (∀ (n : ℕ) (h β : ℝ),
      (∀ σ : StatMech.ConfigSpace (Fin (n + 3)), chainEnergy (n + 3) 1 h σ =
        StatMech.Ising.hamiltonian (SimpleGraph.cycleGraph (n + 3)) h σ) ∧
      chainZ (n + 3) 1 β h = StatMech.Ising.isingZ (SimpleGraph.cycleGraph (n + 3)) β h) ∧
    (∀ (J h β : ℝ), 0 < β →
      Tendsto (fun n : ℕ => -((β * (n + 1))⁻¹ * Real.log (chainZ (n + 1) J β h)))
        atTop (𝓝 (freeEnergy J (β, h))) ∧
      AnalyticOn ℝ (freeEnergy J) (Set.prod (Set.Ioi 0) Set.univ) ∧
      HasDerivAt (fun h' => freeEnergy J (β, h')) (-(magnetization J β h)) h ∧
      Continuous (magnetization J β) ∧
      magnetization J β 0 = 0 ∧
      (∀ r : ℕ, Tendsto (fun n : ℕ => gibbsAvg (n + 1) J β 0
        (fun σ => StatMech.Ising.spin σ 0 * StatMech.Ising.spin σ (0 + (r : ZMod (n + 1)))))
        atTop (𝓝 (reducedCoupling J β ^ r))) ∧
      (J ≠ 0 → 0 < corrLength J β)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N _ _ J h β _
    refine ⟨chainZ_eq_trace_pow N J β h,
      trace_pow_eq_sum_eig_pow _ _ _ (trace_transferMatrix β J h) (det_transferMatrix β J h) N,
      transferMatrix_symm β J h,
      abs_lambdaMinus_lt_lambdaPlus β J h,
      abs_nonneg _,
      fun i r hr => gibbsAvg_spin_corr_zero N J β i r hr⟩
  · intro n h β
    refine ⟨chainEnergy_eq_cycleGraph_hamiltonian n h, ?_⟩
    unfold chainZ StatMech.Ising.isingZ StatMech.Ising.isingWeight
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [chainEnergy_eq_cycleGraph_hamiltonian n h σ]
  · intro J h β hβ
    refine ⟨tendsto_freeEnergy J h β hβ,
      analyticOn_freeEnergy J,
      hasDerivAt_freeEnergy_h J β h hβ,
      ?_, ?_, ?_, ?_⟩
    · -- Continuity of `magnetization J β`
      unfold magnetization
      refine (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
        (Real.continuous_sqrt.comp
          (((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).pow 2).add
            continuous_const)) fun x =>
        (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (Real.exp_pos _))).ne'
    · -- `magnetization J β 0 = 0`
      simp [magnetization]
    · -- Zero-field spin correlation limit `t^r`
      intro r
      have ht_lt : |reducedCoupling J β| < 1 := abs_tanh_lt_one (β * J)
      have hnum : Tendsto (fun n : ℕ => reducedCoupling J β ^ r + reducedCoupling J β ^ (n + 1 - r))
          atTop (𝓝 (reducedCoupling J β ^ r + 0)) := by
        refine tendsto_const_nhds.add ?_
        have h1 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one ht_lt
        refine h1.comp ?_
        rw [tendsto_atTop_atTop]
        exact fun b => ⟨b + r, fun n hn => by omega⟩
      have hden : Tendsto (fun n : ℕ => 1 + reducedCoupling J β ^ (n + 1)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add
          ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one ht_lt).comp (tendsto_add_atTop_nat 1))
      have hquot := hnum.div hden (by norm_num)
      rw [add_zero, add_zero, div_one] at hquot
      refine hquot.congr' ?_
      filter_upwards [eventually_ge_atTop r] with n hn
      exact (gibbsAvg_spin_corr_zero (n + 1) J β 0 r (by omega)).symm
    · -- Positivity of correlation length for `J ≠ 0`
      intro hJ
      unfold corrLength
      have hβJ : β * J ≠ 0 := mul_ne_zero hβ.ne' hJ
      have ht_pos : 0 < |Real.tanh (β * J)| := by
        rw [abs_pos, Real.tanh_eq_sinh_div_cosh]
        refine div_ne_zero ?_ (Real.cosh_pos _).ne'
        exact fun h0 => hβJ (Real.sinh_eq_zero.mp h0)
      have hlog_neg : Real.log |Real.tanh (β * J)| < 0 :=
        Real.log_neg ht_pos (abs_tanh_lt_one (β * J))
      exact div_pos_of_neg_of_neg (by norm_num) hlog_neg

end WantedExt.Analysis.IsingChainTransferMatrixWanted
