/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Subadditive

/-!
# Exponential growth rate of nonnegative matrix powers

For a finite nonnegative matrix `A` with positive diagonal (on the states reachable from `start`),
a positive vector `f` and a state `start`, the limit
`lim_{n → ∞} (1/n) log ((Aⁿ f)_start)` exists
(`exists_matrixCoefficient_log_div_tendsto_of_reachable_diag`).

The proof restricts `A` to the states reachable from `start`, where some power `A^K` is entrywise
positive in row `start`; then `(Aⁿ f)_start` is squeezed between constant multiples of `‖Aⁿ‖`
(the `ℓ^∞` operator norm), and `n ↦ log ‖Aⁿ‖` is subadditive, so Fekete's lemma
(`Subadditive.tendsto_lim`) gives the limit. The rate is only shown to exist: it equals
`lim (1/n) log ‖Aⁿ‖` for the restricted matrix, hence by Gelfand's formula
(`spectrum.gelfand_formula`) the log of its spectral radius, but neither identification is
formalized here, and no Perron–Frobenius statement is used. The positive-diagonal hypothesis
(an aperiodicity condition) is essential to the argument: it makes `(Aⁿ)_{ii} > 0` for every `n`.

## Main definitions

* `MatrixPositiveReachable A start target`: some power of `A` has a positive `(start, target)`
  entry.
* `matrixPositiveReachableRestriction A start`: `A` restricted to the states reachable from `start`.

## Main results

* `exists_matrixCoefficient_log_div_tendsto`: the limit exists when some `A^K` has a positive row
  `start`.
* `exists_matrixCoefficient_log_div_tendsto_of_reachable_diag`: the limit exists when `A` has
  positive diagonal on the states reachable from `start`.
* `exists_matrixCoefficient_log_div_tendsto_of_nonnegative`: the case of a positive diagonal.
-/

@[expose] public section

open Finset Matrix Filter Topology
open scoped Matrix.Norms.Operator NNReal

namespace StatMech

noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

omit [Nonempty α] in
/-- For a nonnegative matrix the `ℓ^∞` operator norm is the largest row sum, `‖A *ᵥ 1‖`. -/
lemma norm_mulVec_one (A : Matrix α α ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    ‖A‖ = ‖A *ᵥ (fun _ => (1 : ℝ))‖ := by
  rw [Matrix.linfty_opNorm_def, Pi.norm_def]
  congr 2 with i
  simp [Matrix.mulVec, dotProduct, abs_of_nonneg, hA, Finset.sum_nonneg]

end

noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

omit [Nonempty α] in
/-- A nonnegative matrix with positive diagonal has positive diagonal powers. -/
lemma pow_self_pos (A : Matrix α α ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hdiag : ∀ i, 0 < A i i) (n : ℕ) (i : α) :
    0 < (A ^ n) i i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_pos'
      · intro j hj
        exact mul_nonneg (Matrix.pow_apply_nonneg hA n i j) (hA j i)
      · exact ⟨i, Finset.mem_univ i, mul_pos ih (hdiag i)⟩

/-- Powers of a nonnegative matrix with positive diagonal are nonzero. -/
lemma norm_pow_pos (A : Matrix α α ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hdiag : ∀ i, 0 < A i i) (n : ℕ) : 0 < ‖A ^ n‖ :=
  norm_pos_iff.2 fun h => (pow_self_pos A hA hdiag n (Classical.arbitrary α)).ne' (by simp [h])

/-- `n ↦ log ‖Aⁿ‖` is subadditive (submultiplicativity of the operator norm). -/
lemma log_norm_pow_subadditive (A : Matrix α α ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hdiag : ∀ i, 0 < A i i) :
    Subadditive (fun n => Real.log ‖A ^ n‖) := by
  intro m n
  have hpos := norm_pow_pos A hA hdiag
  rw [← Real.log_mul (hpos m).ne' (hpos n).ne']
  refine Real.log_le_log (hpos (m + n)) ?_
  rw [pow_add]
  exact Matrix.linfty_opNorm_mul _ _

omit [Nonempty α] in
/-- `(A i i)ⁿ ≤ (Aⁿ) i i` for a nonnegative matrix. -/
lemma pow_self_ge_diag_pow (A : Matrix α α ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (n : ℕ) (i : α) : (A i i) ^ n ≤ (A ^ n) i i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply]
      exact le_trans (mul_le_mul_of_nonneg_right ih (hA i i))
        (Finset.single_le_sum
          (fun j _ => mul_nonneg (Matrix.pow_apply_nonneg hA n i j) (hA j i))
          (Finset.mem_univ i))

/-- `log ‖Aⁿ‖ / n` is bounded below (by `min 0 (log (A i i))`). -/
lemma log_norm_pow_ratio_bddBelow (A : Matrix α α ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hdiag : ∀ i, 0 < A i i) :
    BddBelow (Set.range fun n : ℕ => Real.log ‖A ^ n‖ / (n : ℝ)) := by
  let i : α := Classical.arbitrary α
  refine ⟨min 0 (Real.log (A i i)), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have h := (le_abs_self _).trans ((norm_le_pi_norm (A ^ n *ᵥ Pi.single i 1) i).trans
    (Matrix.linfty_opNorm_mulVec _ _))
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.norm_single, norm_one, mul_one] at h
  refine (min_le_right _ _).trans ((le_div_iff₀' (Nat.cast_pos.2 hn)).2 ?_)
  rw [← Real.log_pow]
  exact Real.log_le_log (pow_pos (hdiag i) n) ((pow_self_ge_diag_pow A hA n i).trans h)

end

noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

omit [DecidableEq α] in
/-- The sup norm of a nonnegative vector is at most the sum of its entries. -/
lemma norm_le_sum_of_nonneg (v : α → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ‖v‖ ≤ ∑ i, v i := by
  rw [pi_norm_le_iff_of_nonempty]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (hv i)]
  exact Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i)

omit [Nonempty α] in
/-- `(Aⁿ f)_start > 0` for positive diagonal and positive `f`. -/
lemma matrixCoefficient_pos (A : Matrix α α ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hdiag : ∀ i, 0 < A i i) (f : α → ℝ) (hf : ∀ i, 0 < f i)
    (start : α) (n : ℕ) :
    0 < ((A ^ n) *ᵥ f) start := by
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_pos'
  · intro j hj
    exact mul_nonneg (Matrix.pow_apply_nonneg hA n start j) (hf j).le
  · exact ⟨start, Finset.mem_univ start,
      mul_pos (pow_self_pos A hA hdiag n start) (hf start)⟩

omit [Nonempty α] in
/-- `(Aⁿ f)_start ≤ ‖Aⁿ‖ ‖f‖`. -/
lemma matrixCoefficient_le_norm (A : Matrix α α ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) (start : α) (n : ℕ) :
    ((A ^ n) *ᵥ f) start ≤ ‖A ^ n‖ * ‖f‖ := by
  have hc : 0 ≤ ((A ^ n) *ᵥ f) start :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Matrix.pow_apply_nonneg hA n start j) (hf j)
  rw [← Real.norm_of_nonneg hc]
  exact (norm_le_pi_norm _ start).trans (Matrix.linfty_opNorm_mulVec _ _)

/-- Lower bound `p b ‖Aⁿ‖ ≤ (A^(K+n) f)_start`, where `p = minᵢ (A^K)_{start,i} > 0` and
`b = min f`. -/
lemma matrixCoefficient_shift_ge_norm
    (A : Matrix α α ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (f : α → ℝ) (hf : ∀ i, 0 < f i) (start : α)
    (K : ℕ) (haccess : ∀ i, 0 < (A ^ K) start i) (n : ℕ) :
    let p := Finset.univ.inf' Finset.univ_nonempty (fun i => (A ^ K) start i)
    let b := Finset.univ.inf' Finset.univ_nonempty f
    p * b * ‖A ^ n‖ ≤ ((A ^ (K + n)) *ᵥ f) start := by
  intro p b
  have hp : 0 ≤ p := (Finset.le_inf'_iff _ _).2 fun i _ => (haccess i).le
  have hb : 0 ≤ b := (Finset.le_inf'_iff _ _).2 fun i _ => (hf i).le
  rw [norm_mulVec_one _ (Matrix.pow_apply_nonneg hA n), pow_add, ← Matrix.mulVec_mulVec]
  set v := A ^ n *ᵥ fun _ => (1 : ℝ)
  have hv (i : α) : 0 ≤ v i := by
    simpa [v, Matrix.mulVec, dotProduct] using
      Finset.sum_nonneg fun j _ => Matrix.pow_apply_nonneg hA n i j
  have hinner (i : α) : b * v i ≤ ((A ^ n) *ᵥ f) i := by
    simp only [v, Matrix.mulVec, dotProduct, mul_one, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ j))
      (Matrix.pow_apply_nonneg hA n i j)
  calc
    p * b * ‖v‖ ≤ p * b * ∑ i, v i := by
      gcongr
      exact norm_le_sum_of_nonneg v hv
    _ = ∑ i, p * (b * v i) := by simp only [Finset.mul_sum, mul_assoc]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul (Finset.inf'_le _ (Finset.mem_univ i))
      (hinner i) (mul_nonneg hb (hv i)) (Matrix.pow_apply_nonneg hA K start i)

end

noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- `n / (K + n) → 1`. See also `tendsto_natCast_div_add_atTop`. -/
lemma tendsto_natCast_div_natCast_add (K : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) / (K + n : ℕ)) atTop (nhds 1) := by
  simpa [add_comm] using tendsto_natCast_div_add_atTop (K : ℝ)

/-- If `A ≥ 0` has positive diagonal, `f > 0`, and some power `A^K` has an entrywise positive row
`start`, then `(1/n) log ((Aⁿ f)_start)` converges. The limit is `lim (1/n) log ‖Aⁿ‖` (Fekete). -/
theorem exists_matrixCoefficient_log_div_tendsto
    (A : Matrix α α ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hdiag : ∀ i, 0 < A i i) (f : α → ℝ) (hf : ∀ i, 0 < f i)
    (start : α) (K : ℕ) (haccess : ∀ i, 0 < (A ^ K) start i) :
    ∃ rate : ℝ, Tendsto (fun n : ℕ =>
      Real.log (((A ^ n) *ᵥ f) start) / (n : ℝ)) atTop (nhds rate) := by
  let u : ℕ → ℝ := fun n => Real.log ‖A ^ n‖
  have hsub : Subadditive u := log_norm_pow_subadditive A hA hdiag
  have hT (C : ℝ) : Tendsto (fun n : ℕ => (u n + C) / n) atTop (nhds hsub.lim) := by
    simpa [add_div] using (hsub.tendsto_lim (log_norm_pow_ratio_bddBelow A hA hdiag)).add
      (tendsto_const_div_atTop_nhds_zero_nat C)
  let p := Finset.univ.inf' Finset.univ_nonempty (fun i => (A ^ K) start i)
  let b := Finset.univ.inf' Finset.univ_nonempty f
  have hpb : 0 < p * b := mul_pos ((Finset.lt_inf'_iff _).2 fun i _ => haccess i)
    ((Finset.lt_inf'_iff _).2 fun i _ => hf i)
  have hfnorm : 0 < ‖f‖ := norm_pos_iff.2 fun h => (hf start).ne' (by simp [h])
  refine ⟨hsub.lim, tendsto_of_tendsto_of_tendsto_of_le_of_le' (hT (Real.log (p * b) - u K))
    (hT (Real.log ‖f‖)) ?_ (.of_forall fun n => ?_)⟩
  · filter_upwards [eventually_ge_atTop K] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hm := norm_pow_pos A hA hdiag m
    have h := Real.log_le_log (mul_pos hpb hm)
      (matrixCoefficient_shift_ge_norm A hA f hf start K haccess m)
    rw [Real.log_mul hpb.ne' hm.ne'] at h
    gcongr
    -- Subadditivity gives `u (K + m) - u K ≤ u m`.
    linarith [hsub K m]
  · gcongr
    rw [← Real.log_mul (norm_pow_pos A hA hdiag n).ne' hfnorm.ne']
    exact Real.log_le_log (matrixCoefficient_pos A hA hdiag f hf start n)
      (matrixCoefficient_le_norm A hA f (fun i => (hf i).le) start n)

end

noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `target` is reachable from `start`: some power of `A` has a positive `(start, target)` entry. -/
def MatrixPositiveReachable (A : Matrix α α ℝ) (start target : α) : Prop :=
  ∃ n : ℕ, 0 < (A ^ n) start target

/-- The states reachable from `start`. -/
abbrev MatrixPositiveReachableState (A : Matrix α α ℝ) (start : α) :=
  {target : α // MatrixPositiveReachable A start target}

/-- Reachability is decided classically. -/
noncomputable instance (A : Matrix α α ℝ) (start : α) :
    DecidablePred (MatrixPositiveReachable A start) := Classical.decPred _

/-- Classical decidable equality on reachable states. -/
noncomputable instance (A : Matrix α α ℝ) (start : α) :
    DecidableEq (MatrixPositiveReachableState A start) := Classical.decEq _

/-- `start`, as a reachable state. -/
def matrixPositiveReachableStart (A : Matrix α α ℝ) (start : α) :
    MatrixPositiveReachableState A start :=
  ⟨start, 0, by simp⟩

/-- `start` is reachable from itself. -/
instance (A : Matrix α α ℝ) (start : α) :
    Nonempty (MatrixPositiveReachableState A start) :=
  ⟨matrixPositiveReachableStart A start⟩

/-- `A` restricted to the states reachable from `start`. -/
def matrixPositiveReachableRestriction (A : Matrix α α ℝ) (start : α) :
    Matrix (MatrixPositiveReachableState A start)
      (MatrixPositiveReachableState A start) ℝ :=
  fun i j => A i.1 j.1

/-- Reachability is transitive along positive entries of powers. -/
lemma MatrixPositiveReachable.trans_pow
    (A : Matrix α α ℝ) (hA : ∀ i j, 0 ≤ A i j) (start x y : α)
    (hx : MatrixPositiveReachable A start x) {n : ℕ}
    (hxy : 0 < (A ^ n) x y) : MatrixPositiveReachable A start y := by
  obtain ⟨m, hm⟩ := hx
  refine ⟨m + n, ?_⟩
  rw [pow_add, Matrix.mul_apply]
  apply lt_of_lt_of_le (mul_pos hm hxy)
  exact Finset.single_le_sum
    (fun z _ => mul_nonneg (Matrix.pow_apply_nonneg hA m start z)
      (Matrix.pow_apply_nonneg hA n z y))
    (Finset.mem_univ x)

/-- Powers of the restriction are the restrictions of the powers. -/
lemma matrixPositiveReachableRestriction_pow_apply
    (A : Matrix α α ℝ) (hA : ∀ i j, 0 ≤ A i j) (start : α)
    (n : ℕ) (x y : MatrixPositiveReachableState A start) :
    (matrixPositiveReachableRestriction A start ^ n) x y =
      (A ^ n) x.1 y.1 := by
  induction n generalizing x y with
  | zero => simp [Matrix.one_apply, Subtype.ext_iff]
  | succ n ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      simp_rw [ih]
      refine Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun z hz => ?_) fun _ => rfl
      refine mul_eq_zero_of_left (by_contra fun h => hz ⟨⟨z, ?_⟩, rfl⟩) _
      exact .trans_pow A hA start x.1 z x.2 ((Matrix.pow_apply_nonneg hA n x.1 z).lt_of_ne' h)

/-- The restriction is nonnegative. -/
lemma matrixPositiveReachableRestriction_nonneg
    (A : Matrix α α ℝ) (hA : ∀ i j, 0 ≤ A i j) (start : α)
    (i j : MatrixPositiveReachableState A start) :
    0 ≤ matrixPositiveReachableRestriction A start i j := hA i.1 j.1

/-- The restriction has positive diagonal. -/
lemma matrixPositiveReachableRestriction_diag_pos
    (A : Matrix α α ℝ) (hdiag : ∀ i, 0 < A i i) (start : α)
    (i : MatrixPositiveReachableState A start) :
    0 < matrixPositiveReachableRestriction A start i i := hdiag i.1

/-- In the restriction every state is reachable from `start`. -/
lemma matrixPositiveReachableRestriction_accessible
    (A : Matrix α α ℝ) (hA : ∀ i j, 0 ≤ A i j) (start : α)
    (i : MatrixPositiveReachableState A start) :
    ∃ n : ℕ, 0 <
      (matrixPositiveReachableRestriction A start ^ n)
        (matrixPositiveReachableStart A start) i := by
  simp only [matrixPositiveReachableRestriction_pow_apply A hA]
  exact i.2

end

noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

omit [Nonempty α] in
/-- With positive diagonal, if every state is reachable from `start` then one power `A^K` has an
entrywise positive row `start`. -/
lemma exists_common_access_time
    (A : Matrix α α ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hdiag : ∀ i, 0 < A i i) (start : α)
    (haccess : ∀ i, ∃ n : ℕ, 0 < (A ^ n) start i) :
    ∃ K : ℕ, ∀ i, 0 < (A ^ K) start i := by
  choose steps hsteps using haccess
  refine ⟨∑ i, steps i, fun i => ?_⟩
  obtain ⟨m, hm⟩ := exists_add_of_le
    (Finset.single_le_sum (f := steps) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  rw [hm, pow_add, Matrix.mul_apply]
  exact (mul_pos (hsteps i) (pow_self_pos A hA hdiag m i)).trans_le (Finset.single_le_sum
    (fun j _ => mul_nonneg (Matrix.pow_apply_nonneg hA (steps i) start j)
      (Matrix.pow_apply_nonneg hA m j i)) (Finset.mem_univ i))

omit [Nonempty α] in
/-- `(Aⁿ f)_start` only involves states reachable from `start`. -/
lemma matrixPositiveReachableRestriction_coefficient
    (A : Matrix α α ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (f : α → ℝ) (start : α) (n : ℕ) :
    ((matrixPositiveReachableRestriction A start ^ n) *ᵥ
        (fun i : MatrixPositiveReachableState A start => f i.1))
        (matrixPositiveReachableStart A start) =
      ((A ^ n) *ᵥ f) start := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  simp_rw [matrixPositiveReachableRestriction_pow_apply A hA]
  refine Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun i hi => ?_) fun _ => rfl
  exact mul_eq_zero_of_left (by_contra fun h => hi ⟨⟨i, n,
    (Matrix.pow_apply_nonneg hA n start i).lt_of_ne' h⟩, rfl⟩) _

end

noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

omit [Nonempty α] in
/-- If `A ≥ 0` has positive diagonal entries at every state reachable from `start` and `f > 0`,
then `(1/n) log ((Aⁿ f)_start)` converges. The limit is not identified (it is the log spectral
radius of the restriction, by Gelfand's formula; not formalized). -/
theorem exists_matrixCoefficient_log_div_tendsto_of_reachable_diag
    (A : Matrix α α ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (start : α)
    (hdiag : ∀ i, MatrixPositiveReachable A start i → 0 < A i i)
    (f : α → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ rate : ℝ, Tendsto (fun n : ℕ =>
      Real.log (((A ^ n) *ᵥ f) start) / (n : ℝ)) atTop (nhds rate) := by
  have hAr := matrixPositiveReachableRestriction_nonneg A hA start
  obtain ⟨K, hK⟩ := exists_common_access_time _ hAr (fun i => hdiag i.1 i.2) _
    (matrixPositiveReachableRestriction_accessible A hA start)
  simpa only [matrixPositiveReachableRestriction_coefficient A hA] using
    exists_matrixCoefficient_log_div_tendsto _ hAr (fun i => hdiag i.1 i.2) (fun i => f i.1)
      (fun i => hf i.1) _ K hK

omit [Nonempty α] in
/-- If `A ≥ 0` has positive diagonal and `f > 0`, then `(1/n) log ((Aⁿ f)_start)` converges. -/
theorem exists_matrixCoefficient_log_div_tendsto_of_nonnegative
    (A : Matrix α α ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hdiag : ∀ i, 0 < A i i) (f : α → ℝ) (hf : ∀ i, 0 < f i)
    (start : α) :
    ∃ rate : ℝ, Tendsto (fun n : ℕ =>
      Real.log (((A ^ n) *ᵥ f) start) / (n : ℝ)) atTop (nhds rate) :=
  exists_matrixCoefficient_log_div_tendsto_of_reachable_diag A hA start (fun i _ => hdiag i) f hf

end

end StatMech
