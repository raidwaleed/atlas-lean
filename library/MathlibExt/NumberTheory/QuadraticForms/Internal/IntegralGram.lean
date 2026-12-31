/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.MarkedTernary
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Realising integral polar matrices by triples of integral vectors

The given form has a real matrix. `FifteenTheorem.gram` does the same for integral matrices only.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal

variable {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}

/- Twice the product on integral vectors induced by the real matrix. -/
noncomputable def pairing (M : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℤ) : ℝ :=
  2 * ((x · : _ → ℝ) ⬝ᵥ M *ᵥ (y · : _ → ℝ))

/- A triple has the specified integral polar matrix. -/
def HasGram (M : Matrix (Fin n) (Fin n) ℝ) (F : Fin 3 → Fin n → ℤ)
    (T : Matrix (Fin 3) (Fin 3) ℤ) : Prop := ∀ i j, pairing M (F i) (F j) = T i j

/- The integral linear combination with coefficients `c`. -/
def mix (F : Fin 3 → Fin n → ℤ) (c : Fin 3 → ℤ) : Fin n → ℤ := Fintype.linearCombination ℤ F c

variable {F : Fin 3 → Fin n → ℤ} {T : Matrix (Fin 3) (Fin 3) ℤ}

/- For positive definite `M`, the polar pairing is symmetric. -/
theorem pairing_symm (hm : M.PosDef) (x y : Fin n → ℤ) : pairing M x y = pairing M y x := by
  unfold pairing
  rw [hm.isHermitian.isSymm.dotProduct_mulVec_comm]

/- For positive definite `M`, the pairing satisfies the Cauchy bound. -/
theorem pairing_bound (hm : M.PosDef) {x y : Fin n → ℤ} {a b c : ℤ}
    (hx : pairing M x x = a) (hy : pairing M y y = b) (hc : pairing M x y = c) :
    c ^ 2 ≤ a * b := by
  have h := hm.star_dotProduct_mulVec_mul_le (x · : _ → ℝ) (y · : _ → ℝ)
  simp only [star_trivial] at h
  have h' : (c : ℝ) ^ 2 ≤ (a : ℝ) * b := by
    rw [← hc, ← hx, ← hy]
    unfold pairing
    nlinarith
  exact_mod_cast h'

/- Additivity in the first variable. -/
theorem pairing_add (x y z : Fin n → ℤ) : pairing M (x + y) z = pairing M x z + pairing M y z := by
  have e : ((x + y) · : _ → ℝ) = (x · : _ → ℝ) + (y · : _ → ℝ) := by ext; simp
  simp only [pairing, e, add_dotProduct, mul_add]

/- Homogeneity in the first variable. -/
theorem pairing_smul (a : ℤ) (x y : Fin n → ℤ) : pairing M (a • x) y = a * pairing M x y := by
  have e : ((a • x) · : _ → ℝ) = (a : ℝ) • (x · : _ → ℝ) := by ext; simp
  simp only [pairing, e, smul_dotProduct, smul_eq_mul]
  ring

/- For positive definite `M`, if every self-pairing on integral vectors is an even integer, then
every pairing on integral vectors is an integer. -/
theorem exists_pairing_int (hm : M.PosDef)
    (hi : ∀ v : Fin n → ℤ, ∃ z : ℤ, pairing M v v = 2 * (z : ℝ)) (x y : Fin n → ℤ) :
    ∃ z : ℤ, pairing M x y = z := by
  obtain ⟨a, ha⟩ := hi x
  obtain ⟨b, hb⟩ := hi y
  obtain ⟨c, hc⟩ := hi (x + y)
  rw [pairing_add, pairing_symm hm x, pairing_symm hm y, pairing_add, pairing_add,
    pairing_symm hm y x] at hc
  refine ⟨c - a - b, ?_⟩
  push_cast
  linarith

private theorem mix_pairing {z : Fin n → ℤ} (c b : Fin 3 → ℤ)
    (h : ∀ i, pairing M (F i) z = b i) : pairing M (mix F c) z = (c ⬝ᵥ b : ℤ) := by
  simp only [mix, Fintype.linearCombination_apply, pairing_add, pairing_smul, h, dotProduct,
    Fin.sum_univ_three, Int.cast_add, Int.cast_mul]

/- For positive definite `M`, the Gram matrix computes the pairing of two integral linear
combinations. -/
theorem HasGram.pairing_mix (h : HasGram M F T) (hm : M.PosDef) (x y : Fin 3 → ℤ) :
    pairing M (mix F x) (mix F y) = (x ⬝ᵥ T *ᵥ y : ℤ) := by
  apply mix_pairing
  intro i
  rw [pairing_symm hm]
  simpa only [mulVec, dotProduct_comm y] using
    (mix_pairing (M := M) (F := F) (z := F i) y (T i) fun j => by
      rw [pairing_symm hm]; exact h i j)

/- Apply an integral change of generators, given its three columns. -/
theorem HasGram.change (h : HasGram M F T) (hm : M.PosDef) (U : Fin 3 → Fin 3 → ℤ)
    (B : Matrix (Fin 3) (Fin 3) ℤ) (hb : ∀ i j, U i ⬝ᵥ T *ᵥ U j = B i j) :
    HasGram M (fun i => mix F (U i)) B := by
  intro i j
  rw [h.pairing_mix hm, hb]

/- A nonsingular Gram matrix of a triple in a positive space is positive definite. -/
theorem HasGram.posDef (h : HasGram M F T) (hm : M.PosDef) (hd : T.det ≠ 0) : T.PosDef := by
  have hs : T.IsSymm := by
    ext i j
    change T j i = T i j
    have h' : (T j i : ℝ) = T i j := by rw [← h, ← h, pairing_symm hm]
    exact_mod_cast h'
  refine Matrix.posDef_iff_posSemidef_and_mulVec_injective.mpr
    ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hs) ?_,
      Matrix.mulVec_injective_of_det_ne_zero hd⟩
  intro x
  rw [star_trivial]
  have hn := hm.posSemidef.dotProduct_mulVec_nonneg (mix F x · : _ → ℝ)
  rw [star_trivial] at hn
  have hn' : 0 ≤ ((x ⬝ᵥ T *ᵥ x : ℤ) : ℝ) := by
    rw [← h.pairing_mix hm]
    exact mul_nonneg (by norm_num) hn
  exact_mod_cast hn'

/- Adjoining a fourth vector realises the value of the bordered form. -/
theorem HasGram.extend (h : HasGram M F T) (hm : M.PosDef) (z : Fin n → ℤ)
    (b : Fin 3 → ℤ) (t : ℤ) (hz : pairing M z z = 2 * (t : ℝ))
    (hb : ∀ i, pairing M (F i) z = b i) (x : Fin 3 → ℤ) (w : ℤ) :
    pairing M (mix F x + w • z) (mix F x + w • z) = ((Extension.mk T b t).value x w : ℝ) := by
  rw [pairing_add, pairing_smul, pairing_symm hm (mix F x), pairing_symm hm z,
    pairing_add, pairing_add, pairing_smul, pairing_smul, pairing_symm hm z (mix F x),
    h.pairing_mix hm, mix_pairing x b hb, hz, dotProduct_comm x b]
  simp only [Extension.value, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  ring

/- A positive ternary determinant and nonnegativity of the bordered form imply a nonnegative
bordered determinant. -/
theorem Extension.discriminant_nonneg (A : Extension) (hd : 0 < A.T.det)
    (h : ∀ x w, 0 ≤ A.value x w) : 0 ≤ A.discriminant := by
  have hn := h (-(A.T.adjugate *ᵥ A.b)) A.T.det
  rw [Extension.value, mulVec_neg, mulVec_adjugate_mulVec, neg_dotProduct, dotProduct_neg,
    dotProduct_smul, dotProduct_neg, smul_eq_mul, dotProduct_comm A.b] at hn
  apply nonneg_of_mul_nonneg_right _ hd
  unfold Extension.discriminant
  rw [dotProduct_comm A.b]
  linarith only [hn]

end NumberTheory.QuadraticForms.Internal
