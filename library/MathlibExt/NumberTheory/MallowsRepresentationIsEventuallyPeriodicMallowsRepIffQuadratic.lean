/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import MathlibExt.Combinatorics.InfiniteWord.WordFactorComplexity
public import MathlibExt.NumberTheory.ContinuedFractions.LagrangePeriodic
public import MathlibExt.NumberTheory.MallowsTree
public import MathlibExt.NumberTheory.MallowsRepresentation

import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lagrange's theorem for Mallows representations

`MetaMathlibExt.isEventuallyPeriodic_mallowsRep_iff_quadratic` characterizes the
irrationals in `(0, 1)` with eventually periodic Mallows representations by the
degree of their minimal polynomial over the rationals. The proof uses the
unimodular basis of endpoints of each gap and the parity of their numerators.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*,
INTEGERS 25 (2025), Article A78, Corollary 2.
-/

namespace MetaMathlibExt

namespace MallowsPeriodicity

private abbrev Gap := (ℕ × ℕ) × (ℕ × ℕ)

-- The columns (a,b) and (c,d) give the weights of the new endpoints.
private structure Weights where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

private def weights (even : Bool) (letter : MallowsLetter) : Weights :=
  match even, letter with
  | true, .L => ⟨1, 0, 1, 1⟩
  | true, .M => ⟨1, 1, 1, 2⟩
  | true, .R => ⟨1, 2, 0, 1⟩
  | false, .L => ⟨1, 0, 2, 1⟩
  | false, .M => ⟨2, 1, 1, 1⟩
  | false, .R => ⟨1, 1, 0, 1⟩

private def evenLeft (I : Gap) : Bool := decide (I.1.1 % 2 = 0)

private def mix (I : Gap) (a b : ℕ) : ℕ × ℕ :=
  (a * I.1.1 + b * I.2.1, a * I.1.2 + b * I.2.2)

private lemma child_eq (I : Gap) (letter : MallowsLetter) :
    mallowsChild I letter =
      let w := weights (evenLeft I) letter
      (mix I w.a w.b, mix I w.c w.d) := by
  by_cases h : I.1.1 % 2 = 0 <;> cases letter <;>
    simp [mallowsChild, mallowsInsert, evenLeft, h, weights, mix]

private def gapDet (I : Gap) : ℤ :=
  (I.1.2 : ℤ) * I.2.1 - (I.1.1 : ℤ) * I.2.2

private lemma det_child (I : Gap) (letter : MallowsLetter) :
    gapDet (mallowsChild I letter) = gapDet I := by
  rw [child_eq]
  cases evenLeft I <;> cases letter <;> simp [gapDet, weights, mix] <;> ring

private lemma interval_denoms (α : ℝ) (n : ℕ) :
    0 < (mallowsInterval α n).1.2 ∧ 0 < (mallowsInterval α n).2.2 := by
  induction n with
  | zero => simp [mallowsInterval]
  | succ n ih =>
    rw [mallowsInterval, child_eq]
    cases evenLeft (mallowsInterval α n) <;>
      cases mallowsChoose α (mallowsInterval α n) <;>
      simp only [weights, mix] <;> omega

private lemma interval_det (α : ℝ) (n : ℕ) : gapDet (mallowsInterval α n) = 1 := by
  induction n with
  | zero => simp [mallowsInterval, gapDet]
  | succ n ih => rw [mallowsInterval, det_child, ih]

private def parity (I : Gap) : Fin 2 × Fin 2 :=
  (⟨I.1.1 % 2, Nat.mod_lt _ (by decide)⟩, ⟨I.2.1 % 2, Nat.mod_lt _ (by decide)⟩)

private lemma parity_child {I J : Gap} (h : parity I = parity J) (c : MallowsLetter) :
    parity (mallowsChild I c) = parity (mallowsChild J c) := by
  have hl := congrArg (fun p : Fin 2 × Fin 2 => p.1.val) h
  have hr := congrArg (fun p : Fin 2 × Fin 2 => p.2.val) h
  change I.1.1 % 2 = J.1.1 % 2 at hl
  change I.2.1 % 2 = J.2.1 % 2 at hr
  have he : evenLeft I = evenLeft J := by simp [evenLeft, hl]
  rw [child_eq, child_eq, ← he]
  cases evenLeft I <;> cases c <;>
    simp only [weights, mix, parity, Prod.mk.injEq, Fin.mk.injEq] <;> omega

private noncomputable def leftError (α : ℝ) (I : Gap) : ℝ :=
  α * I.1.2 - I.1.1

private noncomputable def rightError (α : ℝ) (I : Gap) : ℝ :=
  I.2.1 - α * I.2.2

private noncomputable def chooseError (even : Bool) (u v : ℝ) : MallowsLetter :=
  if (if even then u else 2 * u) < v then .L
  else if u < (if even then 2 * v else v) then .M else .R

private lemma choose_eq (α : ℝ) (I : Gap) (hl : 0 < I.1.2) (hr : 0 < I.2.2) :
    mallowsChoose α I = chooseError (evenLeft I) (leftError α I) (rightError α I) := by
  have h (a b : ℕ) (hp : 0 < a * I.1.2 + b * I.2.2) :
      α < natPairToReal (mix I a b) ↔ (a : ℝ) * leftError α I < b * rightError α I := by
    rw [natPairToReal, lt_div_iff₀ (by exact_mod_cast hp)]
    simp only [mix, leftError, rightError, Nat.cast_add, Nat.cast_mul]
    constructor <;> intro hh <;> linarith
  have h₁ := h 1 1 (by omega)
  have h₂ := h 1 2 (by omega)
  have h₃ := h 2 1 (by omega)
  simp only [mix, Nat.cast_one, Nat.cast_ofNat, one_mul] at h₁ h₂ h₃
  by_cases he : I.1.1 % 2 = 0 <;>
    simp [mallowsChoose, mallowsInsert, evenLeft, he, chooseError, h₁, h₂, h₃]

private lemma error_child (α : ℝ) (I : Gap) (letter : MallowsLetter) :
    let w := weights (evenLeft I) letter
    leftError α (mallowsChild I letter) = w.a * leftError α I - w.b * rightError α I ∧
    rightError α (mallowsChild I letter) = w.d * rightError α I - w.c * leftError α I := by
  rw [child_eq]
  dsimp only [leftError, rightError, mix]
  constructor <;> push_cast <;> ring

private lemma error_pos (α : ℝ) (hα : α ∈ Set.Ioo 0 1) (hirr : Irrational α) (n : ℕ) :
    0 < leftError α (mallowsInterval α n) ∧ 0 < rightError α (mallowsInterval α n) := by
  induction n with
  | zero => simpa [mallowsInterval, leftError, rightError, sub_pos] using hα
  | succ n ih =>
    set I := mallowsInterval α n
    obtain ⟨hl, hr⟩ := interval_denoms α n
    change 0 < I.1.2 at hl
    change 0 < I.2.2 at hr
    have hne (a b : ℕ) (hp : 0 < a * I.1.2 + b * I.2.2) :
        (a : ℝ) * leftError α I ≠ b * rightError α I := by
      intro heq
      apply hirr.ne_rational (a * I.1.1 + b * I.2.1) (a * I.1.2 + b * I.2.2)
      apply (eq_div_iff (by exact_mod_cast hp.ne' : ((a * I.1.2 + b * I.2.2 : ℕ) : ℝ) ≠ 0)).2
      push_cast
      simp only [leftError, rightError] at heq
      linarith
    have h₁ := hne 1 1 (by omega)
    have h₂ := hne 1 2 (by omega)
    have h₃ := hne 2 1 (by omega)
    simp only [Nat.cast_one, Nat.cast_ofNat, one_mul] at h₁ h₂ h₃
    rw [mallowsInterval, choose_eq α I hl hr]
    obtain ⟨hu, hv⟩ := error_child α I (chooseError (evenLeft I) (leftError α I) (rightError α I))
    rw [hu, hv]
    cases evenLeft I <;> simp only [chooseError, Bool.false_eq_true, ↓reduceIte] <;> split
    all_goals try split
    all_goals
      norm_num [weights]
      constructor <;> grind

private lemma even_eq_of_parity_eq {I J : Gap} (h : parity I = parity J) :
    evenLeft I = evenLeft J := by
  have hl := congrArg (fun p : Fin 2 × Fin 2 => p.1.val) h
  change I.1.1 % 2 = J.1.1 % 2 at hl
  simp [evenLeft, hl]

private lemma interval_succ (α : ℝ) (n : ℕ) :
    mallowsInterval α (n + 1) = mallowsChild (mallowsInterval α n) (mallowsRep α n) := rfl

-- Equal choices and endpoint parities preserve the determinant of two error vectors.
-- A nonzero determinant would force their total error to decrease by a fixed amount at each step.
private lemma same_future_cross (α : ℝ) (hα : α ∈ Set.Ioo 0 1) (hirr : Irrational α)
    {i j : ℕ} (hp : parity (mallowsInterval α i) = parity (mallowsInterval α j))
    (hw : ∀ k, mallowsRep α (i + k) = mallowsRep α (j + k)) :
    leftError α (mallowsInterval α i) * rightError α (mallowsInterval α j) =
    leftError α (mallowsInterval α j) * rightError α (mallowsInterval α i) := by
  let I k := mallowsInterval α (i + k)
  let J k := mallowsInterval α (j + k)
  let u k := leftError α (I k) + leftError α (J k)
  let v k := rightError α (I k) + rightError α (J k)
  let cross k := leftError α (I k) * rightError α (J k) -
    leftError α (J k) * rightError α (I k)
  let letter k := mallowsRep α (i + k)
  have hi k : I (k + 1) = mallowsChild (I k) (letter k) :=
    interval_succ α (i + k)
  have hj k : J (k + 1) = mallowsChild (J k) (letter k) := by
    change mallowsInterval α (j + k + 1) = mallowsChild (J k) (mallowsRep α (i + k))
    rw [hw k]
    exact interval_succ α (j + k)
  have hpar k : parity (I k) = parity (J k) := by
    induction k with
    | zero => exact hp
    | succ k ih => rw [hi, hj]; exact parity_child ih _
  have hstep k :
      let w := weights (evenLeft (I k)) (letter k)
      cross (k + 1) = cross k ∧
        u (k + 1) = w.a * u k - w.b * v k ∧
        v (k + 1) = w.d * v k - w.c * u k := by
    obtain ⟨hiu, hiv⟩ := error_child α (I k) (letter k)
    obtain ⟨hju, hjv⟩ := error_child α (J k) (letter k)
    rw [← even_eq_of_parity_eq (hpar k)] at hju hjv
    dsimp only [cross, u, v]
    rw [hi, hj, hiu, hiv, hju, hjv]
    cases evenLeft (I k) <;> cases letter k <;>
      simp only [weights, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] <;>
      refine ⟨?_, ?_, ?_⟩ <;> ring
  have hposI k := error_pos α hα hirr (i + k)
  have hposJ k := error_pos α hα hirr (j + k)
  have huv k : 0 < u k ∧ 0 < v k :=
    ⟨add_pos (hposI k).1 (hposJ k).1, add_pos (hposI k).2 (hposJ k).2⟩
  have hdrop k : u (k + 1) + v (k + 1) ≤ u k + v k - min (u k) (v k) := by
    rw [(hstep k).2.1, (hstep k).2.2]
    cases evenLeft (I k) <;> cases letter k <;>
      simp only [weights, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] <;>
      linarith [min_le_left (u k) (v k), min_le_right (u k) (v k), (huv k).1, (huv k).2]
  have hcross k : cross k = cross 0 := by
    induction k with
    | zero => rfl
    | succ k ih => exact (hstep k).1.trans ih
  have hbound k : u k + v k ≤ u 0 + v 0 := by
    induction k with
    | zero => rfl
    | succ k ih => linarith [hdrop k, lt_min (huv k).1 (huv k).2]
  suffices cross 0 = 0 by exact sub_eq_zero.mp this
  by_contra hne
  let S := u 0 + v 0
  let δ := |cross 0| / S
  have hS : 0 < S := add_pos (huv 0).1 (huv 0).2
  have hδ : 0 < δ := div_pos (abs_pos.mpr hne) hS
  have hmin k : δ ≤ min (u k) (v k) := by
    have habs : |cross 0| ≤ u k * v k := by
      rw [← hcross k, abs_le]
      have ⟨hiu, hiv⟩ := hposI k
      have ⟨hju, hjv⟩ := hposJ k
      change 0 < leftError α (I k) at hiu
      change 0 < rightError α (I k) at hiv
      change 0 < leftError α (J k) at hju
      change 0 < rightError α (J k) at hjv
      dsimp only [cross, u, v]
      constructor <;>
        nlinarith [mul_pos hiu hiv, mul_pos hju hjv, mul_pos hiu hjv, mul_pos hju hiv]
    have hu : u k ≤ S := by linarith [hbound k, (huv k).2]
    have hv : v k ≤ S := by linarith [hbound k, (huv k).1]
    exact le_min
      ((div_le_iff₀ hS).2 (habs.trans (mul_le_mul_of_nonneg_left hv (huv k).1.le)))
      ((div_le_iff₀ hS).2 (by
        rw [mul_comm (v k)]
        exact habs.trans (mul_le_mul_of_nonneg_right hu (huv k).2.le)))
  have hlinear k : u k + v k + k * δ ≤ S := by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      push_cast
      linarith [hdrop k, hmin k]
  obtain ⟨k, hk⟩ := exists_nat_gt (S / δ)
  have hk' := (div_lt_iff₀ hδ).mp hk
  linarith [hlinear k, (huv k).1, (huv k).2]

private lemma repeat_parity (α : ℝ) (h : IsEventuallyPeriodic (mallowsRep α)) :
    ∃ i j : ℕ, i < j ∧ parity (mallowsInterval α i) = parity (mallowsInterval α j) ∧
      ∀ k, mallowsRep α (i + k) = mallowsRep α (j + k) := by
  obtain ⟨p, N, hp, hper⟩ := h
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun a : ℕ => parity (mallowsInterval α (N + a * p)))
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm heq.symm (by omega)
  have hshift (a k : ℕ) : mallowsRep α (N + a * p + k) = mallowsRep α (N + k) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [show N + (a + 1) * p + k = N + a * p + k + p by rw [Nat.succ_mul]; omega,
        hper _ (by omega), ih]
  refine ⟨N + a * p, N + b * p, ?_, heq, fun k => (hshift a k).trans (hshift b k).symm⟩
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hlt hp) N

private lemma gap_width (I : Gap) (hl : 0 < I.1.2) (hr : 0 < I.2.2) (hd : gapDet I = 1) :
    natPairToReal I.2 - natPairToReal I.1 = 1 / ((I.1.2 : ℝ) * I.2.2) := by
  have hd' : (I.1.2 : ℝ) * I.2.1 - (I.1.1 : ℝ) * I.2.2 = 1 := by
    change (I.1.2 : ℤ) * I.2.1 - (I.1.1 : ℤ) * I.2.2 = 1 at hd
    exact_mod_cast hd
  unfold natPairToReal
  have hL : (I.1.2 : ℝ) ≠ 0 := by positivity
  have hR : (I.2.2 : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

private lemma interval_prod_strict (α : ℝ) :
    StrictMono (fun n => (mallowsInterval α n).1.2 * (mallowsInterval α n).2.2) := by
  apply strictMono_nat_of_lt_succ
  intro n
  set I := mallowsInterval α n
  obtain ⟨hl, hr⟩ := interval_denoms α n
  change 0 < I.1.2 at hl
  change 0 < I.2.2 at hr
  change I.1.2 * I.2.2 < (mallowsChild I (mallowsChoose α I)).1.2 *
    (mallowsChild I (mallowsChoose α I)).2.2
  rw [child_eq]
  cases evenLeft I <;> cases mallowsChoose α I <;>
    simp only [weights, mix, zero_mul, one_mul, zero_add, add_zero] <;>
    nlinarith [Nat.mul_pos hl hl, Nat.mul_pos hr hr, Nat.mul_pos hl hr]

open Polynomial

private noncomputable def leftLine (I : Gap) : ℚ[X] := C (I.1.2 : ℚ) * X - C (I.1.1 : ℚ)

private noncomputable def rightLine (I : Gap) : ℚ[X] := C (I.2.1 : ℚ) - C (I.2.2 : ℚ) * X

private lemma aeval_lines (I : Gap) (x : ℝ) :
    aeval x (leftLine I) = leftError x I ∧ aeval x (rightLine I) = rightError x I := by
  constructor <;>
    simp [leftLine, rightLine, leftError, rightError, mul_comm]

private lemma quadratic_of_repeat (α : ℝ) (hirr : Irrational α) {i j : ℕ} (hij : i < j)
    (h : leftError α (mallowsInterval α i) * rightError α (mallowsInterval α j) =
      leftError α (mallowsInterval α j) * rightError α (mallowsInterval α i)) :
    IsRealQuadraticIrrational α := by
  let I := mallowsInterval α i
  let J := mallowsInterval α j
  let P := leftLine I * rightLine J - leftLine J * rightLine I
  have hP (x : ℝ) : aeval x P =
      leftError x I * rightError x J - leftError x J * rightError x I := by
    simp only [P, map_sub, map_mul, (aeval_lines I x).1, (aeval_lines I x).2,
      (aeval_lines J x).1, (aeval_lines J x).2]
  obtain ⟨hil, hir⟩ := interval_denoms α i
  obtain ⟨hjl, hjr⟩ := interval_denoms α j
  have hiw := gap_width I hil hir (interval_det α i)
  have hjw := gap_width J hjl hjr (interval_det α j)
  have hne : P ≠ 0 := by
    intro hz
    have hcross (x : ℝ) :
        leftError x I * rightError x J = leftError x J * rightError x I := by
      apply sub_eq_zero.mp
      rw [← hP, hz, map_zero]
    have hL (K : Gap) (x : ℝ) (hd : 0 < K.1.2) :
        leftError x K = 0 ↔ x = natPairToReal K.1 := by
      rw [leftError, sub_eq_zero, natPairToReal, eq_div_iff (by positivity)]
    have hR (K : Gap) (x : ℝ) (hd : 0 < K.2.2) :
        rightError x K = 0 ↔ x = natPairToReal K.2 := by
      rw [rightError, sub_eq_zero, natPairToReal, eq_div_iff (by positivity), eq_comm]
    have hwidth : natPairToReal I.1 < natPairToReal I.2 := by
      apply sub_pos.mp
      rw [hiw]
      positivity
    have heL : natPairToReal I.1 = natPairToReal J.1 := by
      have hc := hcross (natPairToReal I.1)
      rw [(hL I _ hil).2 rfl, zero_mul] at hc
      exact (hL J _ hjl).1 ((mul_eq_zero.mp hc.symm).resolve_right
        (mt (hR I _ hir).1 hwidth.ne))
    have heR : natPairToReal I.2 = natPairToReal J.2 := by
      have hc := hcross (natPairToReal I.2)
      rw [(hR I _ hir).2 rfl, mul_zero] at hc
      exact (hR J _ hjr).1 ((mul_eq_zero.mp hc).resolve_left
        (mt (hL I _ hil).1 hwidth.ne'))
    rw [heL, heR, hjw] at hiw
    have hprod := interval_prod_strict α hij
    have hc : ((I.1.2 : ℝ) * I.2.2) < (J.1.2 : ℝ) * J.2.2 := by exact_mod_cast hprod
    exact (one_div_lt_one_div_of_lt (by positivity) hc).ne hiw
  have hroot : aeval α P = 0 := by rw [hP, sub_eq_zero]; exact h
  have hdegL (K : Gap) : (leftLine K).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_mul_le).trans (by simp)) (by simp)
  have hdegR (K : Gap) : (rightLine K).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (by simp) ((natDegree_mul_le).trans (by simp))
  have hdegP : P.natDegree ≤ 2 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;>
      exact natDegree_mul_le.trans (Nat.add_le_add (hdegL _) (hdegR _))
  have halg : IsAlgebraic ℚ α := ⟨P, hne, hroot⟩
  have hint := halg.isIntegral
  have hupper := (natDegree_le_of_dvd (minpoly.dvd ℚ α hroot) hne).trans hdegP
  have hlower := (minpoly.two_le_natDegree_iff hint).2 hirr
  exact ⟨hint, le_antisymm hupper hlower⟩

@[ext] private structure Form where
  a : ℤ
  b : ℤ
  c : ℤ

private noncomputable def formValue (q : Form) (x y : ℝ) : ℝ :=
  q.a * x ^ 2 + q.b * x * y + q.c * y ^ 2

private lemma integral_form (α : ℝ) (h : IsRealQuadraticIrrational α) :
    ∃ q : Form, q.a ≠ 0 ∧ formValue q α 1 = 0 := by
  let p := minpoly ℚ α
  let B := p.coeff 1
  let C₀ := p.coeff 0
  have hlead : p.coeff 2 = 1 := by
    have hd : p.natDegree = 2 := h.2
    rw [← hd]
    exact minpoly.monic h.1
  have hp : p = C C₀ + C B * X + X ^ 2 := by
    conv_lhs => rw [p.as_sum_range, h.2]
    simp [Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial, hlead, B, C₀]
  have hr : α ^ 2 + (B : ℝ) * α + (C₀ : ℝ) = 0 := by
    have hh : aeval α p = 0 := minpoly.aeval ℚ α
    rw [hp] at hh
    simp only [map_add, map_mul, map_pow, aeval_C, aeval_X] at hh
    change (C₀ : ℝ) + (B : ℝ) * α + α ^ 2 = 0 at hh
    linarith
  let q : Form := ⟨(B.den : ℤ) * C₀.den, B.num * C₀.den, C₀.num * B.den⟩
  have hB : (B : ℝ) * (B.den : ℝ) = B.num := by exact_mod_cast Rat.mul_den_eq_num B
  have hC : (C₀ : ℝ) * (C₀.den : ℝ) = C₀.num := by exact_mod_cast Rat.mul_den_eq_num C₀
  have hden (r : ℚ) : (0 : ℤ) < r.den := by exact_mod_cast r.pos
  refine ⟨q, (mul_pos (hden B) (hden C₀)).ne', ?_⟩
  simp only [q, formValue, Int.cast_mul, Int.cast_natCast, mul_one, one_pow]
  rw [← hB, ← hC]
  linear_combination (B.den : ℝ) * (C₀.den : ℝ) * hr

private def transform (q : Form) (I : Gap) : Form :=
  let n : ℤ := I.1.1
  let d : ℤ := I.1.2
  let m : ℤ := I.2.1
  let e : ℤ := I.2.2
  ⟨q.a * n ^ 2 + q.b * n * d + q.c * d ^ 2,
    2 * q.a * n * m + q.b * (n * e + m * d) + 2 * q.c * d * e,
    q.a * m ^ 2 + q.b * m * e + q.c * e ^ 2⟩

private lemma transform_value (q : Form) (I : Gap) (x y : ℝ) :
    formValue (transform q I) x y =
      formValue q (I.1.1 * x + I.2.1 * y) (I.1.2 * x + I.2.2 * y) := by
  simp only [formValue, transform, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast, Int.cast_ofNat]
  ring

private def transformWeights (q : Form) (w : Weights) : Form :=
  let a : ℤ := w.a
  let b : ℤ := w.b
  let c : ℤ := w.c
  let d : ℤ := w.d
  ⟨q.a * a ^ 2 + q.b * a * b + q.c * b ^ 2,
    2 * q.a * a * c + q.b * (a * d + c * b) + 2 * q.c * b * d,
    q.a * c ^ 2 + q.b * c * d + q.c * d ^ 2⟩

private lemma transform_child (q : Form) (I : Gap) (c : MallowsLetter) :
    transform q (mallowsChild I c) =
      transformWeights (transform q I) (weights (evenLeft I) c) := by
  rw [child_eq]
  simp only [transform, transformWeights, mix, Nat.cast_add, Nat.cast_mul, Form.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

private def discriminant (q : Form) : ℤ := q.b ^ 2 - 4 * q.a * q.c

private lemma discriminant_transform (q : Form) (I : Gap) :
    discriminant (transform q I) = discriminant q * gapDet I ^ 2 := by
  simp only [discriminant, transform, gapDet]
  ring

private lemma transform_error_root (q : Form) (α : ℝ) (I : Gap)
    (h : formValue q α 1 = 0) (hv : rightError α I ≠ 0) :
    formValue (transform q I) 1 (leftError α I / rightError α I) = 0 := by
  rw [transform_value]
  have he :
      (I.1.1 : ℝ) * 1 + I.2.1 * (leftError α I / rightError α I) =
      α * (I.1.2 * 1 + I.2.2 * (leftError α I / rightError α I)) := by
    field_simp
    simp only [leftError, rightError]
    ring
  rw [he]
  simp only [formValue, mul_one, one_pow] at h
  simp only [formValue]
  linear_combination (I.1.2 * 1 + I.2.2 * (leftError α I / rightError α I)) ^ 2 * h

private lemma positive_root_unique (q : Form) {x y : ℝ}
    (hneg : q.a * q.c < 0) (hx : 0 < x) (hy : 0 < y)
    (h₁ : formValue q 1 x = 0) (h₂ : formValue q 1 y = 0) : x = y := by
  by_contra hxy
  simp only [formValue, one_pow, mul_one] at h₁ h₂
  have hfactor : (x - y) * ((q.b : ℝ) + q.c * (x + y)) = 0 := by
    linear_combination h₁ - h₂
  have hsum := (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hxy)
  have hprod : (q.a : ℝ) = q.c * x * y := by
    linear_combination h₁ - x * hsum
  have hnonneg : 0 ≤ (q.c : ℝ) ^ 2 * (x * y) := by positivity
  have hneg' : (q.a : ℝ) * (q.c : ℝ) < 0 := by exact_mod_cast hneg
  rw [hprod] at hneg'
  nlinarith only [hnonneg, hneg']

private lemma choose_ratio (e : Bool) {u v : ℝ} (hv : 0 < v) :
    chooseError e u v = chooseError e (u / v) 1 := by
  have h₁ : u / v < 1 ↔ u < v := by rw [div_lt_iff₀ hv, one_mul]
  have h₂ : u / v < 2 ↔ u < 2 * v := div_lt_iff₀ hv
  have h₃ : 2 * (u / v) < 1 ↔ 2 * u < v := by
    rw [← mul_div_assoc, div_lt_iff₀ hv, one_mul]
  cases e <;> simp [chooseError, h₁, h₂, h₃]

private lemma gap_eventually_narrow (α : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N,
      natPairToReal (mallowsInterval α n).2 - natPairToReal (mallowsInterval α n).1 < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun n hn => ?_⟩
  let I := mallowsInterval α n
  obtain ⟨hl, hr⟩ := interval_denoms α n
  have hw := gap_width I hl hr (interval_det α n)
  have hprod (k : ℕ) : k + 1 ≤ (mallowsInterval α k).1.2 * (mallowsInterval α k).2.2 := by
    induction k with
    | zero => simp [mallowsInterval]
    | succ k ih =>
      have hstep := interval_prod_strict α (Nat.lt_succ_self k)
      dsimp at hstep
      omega
  have hp : (N : ℝ) ≤ (I.1.2 : ℝ) * I.2.2 := by
    exact_mod_cast hn.trans ((Nat.le_succ n).trans (hprod n))
  rw [hw]
  apply (div_lt_iff₀ (by positivity)).2
  rw [mul_comm, ← div_lt_iff₀ hδ]
  exact hN.trans_le hp

-- Once the gap excludes the conjugate, the form takes opposite signs at its endpoints.
private lemma transformed_opposite (α : ℝ) (hα : α ∈ Set.Ioo 0 1) (hirr : Irrational α)
    (q : Form) (ha : q.a ≠ 0) (hroot : formValue q α 1 = 0) :
    ∃ N : ℕ, ∀ n ≥ N,
      (transform q (mallowsInterval α n)).a * (transform q (mallowsInterval α n)).c < 0 := by
  have ha' : (q.a : ℝ) ≠ 0 := by exact_mod_cast ha
  let β := -(q.b : ℝ) / q.a - α
  have hβ : α ≠ β := by
    intro h
    apply hirr.ne_rational (-q.b) (2 * q.a)
    push_cast
    apply (eq_div_iff (mul_ne_zero (by norm_num) ha')).2
    have hh : α = -(q.b : ℝ) / q.a - α := h
    field_simp at hh
    linarith
  have hfac (x : ℝ) : formValue q x 1 = (q.a : ℝ) * (x - α) * (x - β) := by
    have hsum : (q.a : ℝ) * (α + β) = -q.b := by
      dsimp only [β]
      field_simp
      ring
    simp only [formValue, mul_one, one_pow] at hroot ⊢
    have hp : (q.a : ℝ) * α * β = q.c := by
      linear_combination α * hsum - hroot
    linear_combination x * hsum - hp
  obtain ⟨N, hN⟩ := gap_eventually_narrow α (abs_pos.mpr (sub_ne_zero.mpr hβ))
  refine ⟨N, fun n hn => ?_⟩
  let I := mallowsInterval α n
  let l := natPairToReal I.1
  let r := natPairToReal I.2
  obtain ⟨hl, hr⟩ := interval_denoms α n
  obtain ⟨hu, hv⟩ := error_pos α hα hirr n
  have hal : l < α := by
    apply (div_lt_iff₀ (by positivity)).2
    exact sub_pos.mp hu
  have har : α < r := by
    apply (lt_div_iff₀ (by positivity)).2
    exact sub_pos.mp hv
  have hwidth : r - l < |α - β| := hN n hn
  have hside : 0 < (l - β) * (r - β) := by
    rcases lt_or_gt_of_ne hβ with h | h
    · rw [abs_of_neg (sub_neg.mpr h)] at hwidth
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · rw [abs_of_pos (sub_pos.mpr h)] at hwidth
      exact mul_pos (by linarith) (by linarith)
  have htl : ((transform q I).a : ℝ) = (I.1.2 : ℝ) ^ 2 * formValue q l 1 := by
    simp only [l, natPairToReal, transform, formValue, Int.cast_add, Int.cast_mul,
      Int.cast_pow, Int.cast_natCast, mul_one, one_pow]
    field_simp [show (I.1.2 : ℝ) ≠ 0 by positivity]
  have htr : ((transform q I).c : ℝ) = (I.2.2 : ℝ) ^ 2 * formValue q r 1 := by
    simp only [r, natPairToReal, transform, formValue, Int.cast_add, Int.cast_mul,
      Int.cast_pow, Int.cast_natCast, mul_one, one_pow]
    field_simp [show (I.2.2 : ℝ) ≠ 0 by positivity]
  have hcast : ((transform q I).a : ℝ) * ((transform q I).c : ℝ) < 0 := by
    rw [htl, htr, hfac, hfac]
    have hmul :
        (I.1.2 : ℝ) ^ 2 * ((q.a : ℝ) * (l - α) * (l - β)) *
          ((I.2.2 : ℝ) ^ 2 * ((q.a : ℝ) * (r - α) * (r - β))) =
        ((I.1.2 : ℝ) * I.2.2 * q.a) ^ 2 * ((l - β) * (r - β)) *
          ((l - α) * (r - α)) := by ring
    rw [hmul]
    refine mul_neg_of_pos_of_neg (mul_pos ?_ hside)
      (mul_neg_of_neg_of_pos (sub_neg.mpr hal) (sub_pos.mpr har))
    exact sq_pos_of_ne_zero (mul_ne_zero (by positivity) ha')
  exact_mod_cast hcast

private lemma bounded_form (q : Form) (h : q.a * q.c < 0) :
    |q.a| ≤ discriminant q ∧ |q.b| ≤ discriminant q ∧ |q.c| ≤ discriminant q := by
  have ha : 1 ≤ |q.a| := by
    have hn : q.a ≠ 0 := (mul_ne_zero_iff.mp h.ne).1
    have := abs_pos.mpr hn
    omega
  have hc : 1 ≤ |q.c| := by
    have hn : q.c ≠ 0 := (mul_ne_zero_iff.mp h.ne).2
    have := abs_pos.mpr hn
    omega
  have hac : |q.a| * |q.c| = -(q.a * q.c) := by rw [← abs_mul, abs_of_neg h]
  have hla : |q.a| ≤ |q.a| * |q.c| := le_mul_of_one_le_right (by omega) hc
  have hlc : |q.c| ≤ |q.a| * |q.c| := le_mul_of_one_le_left (by omega) ha
  have hb : |q.b| ≤ q.b ^ 2 := by
    rw [← sq_abs]
    by_cases hz : |q.b| = 0
    · simp [hz]
    · exact le_self_pow₀ (by have := abs_nonneg q.b; omega) (by decide)
  unfold discriminant
  constructor
  · nlinarith [sq_nonneg q.b]
  constructor <;> nlinarith [sq_nonneg q.b]

-- After the conjugate leaves the gap, its endpoint form and parities determine the future.
private lemma periodic_of_form (α : ℝ) (hα : α ∈ Set.Ioo 0 1) (hirr : Irrational α)
    (q : Form) (ha : q.a ≠ 0) (hroot : formValue q α 1 = 0) :
    IsEventuallyPeriodic (mallowsRep α) := by
  obtain ⟨N, hN⟩ := transformed_opposite α hα hirr q ha hroot
  let Q n := transform q (mallowsInterval α n)
  let bound := Set.Icc (-discriminant q) (discriminant q)
  have hb (n : ℕ) (hn : N ≤ n) : (Q n).a ∈ bound ∧
      (Q n).b ∈ bound ∧ (Q n).c ∈ bound := by
    have hd : discriminant (Q n) = discriminant q := by
      simp only [Q, discriminant_transform, interval_det, one_pow, mul_one]
    obtain ⟨h₁, h₂, h₃⟩ := bounded_form (Q n) (hN n hn)
    rw [hd] at h₁ h₂ h₃
    exact ⟨abs_le.mp h₁, abs_le.mp h₂, abs_le.mp h₃⟩
  let instFiniteBound : Finite bound := (Set.finite_Icc _ _).to_subtype
  let code (n : ℕ) : (Fin 2 × Fin 2) × bound × bound × bound :=
    (parity (mallowsInterval α (N + n)),
      ⟨(Q (N + n)).a, (hb _ (by omega)).1⟩,
      ⟨(Q (N + n)).b, (hb _ (by omega)).2.1⟩,
      ⟨(Q (N + n)).c, (hb _ (by omega)).2.2⟩)
  obtain ⟨a, b, hab, hcode⟩ := Finite.exists_ne_map_eq_of_infinite code
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hcode.symm (by omega)
  have hQ : Q (N + a) = Q (N + b) := by
    have h₁ := congrArg (fun p : (Fin 2 × Fin 2) × bound × bound × bound => p.2.1.val) hcode
    have h₂ := congrArg
      (fun p : (Fin 2 × Fin 2) × bound × bound × bound => p.2.2.1.val) hcode
    have h₃ := congrArg
      (fun p : (Fin 2 × Fin 2) × bound × bound × bound => p.2.2.2.val) hcode
    exact Form.ext h₁ h₂ h₃
  have hp : parity (mallowsInterval α (N + a)) = parity (mallowsInterval α (N + b)) :=
    congrArg Prod.fst hcode
  have same_letter {i j : ℕ} (hi : N ≤ i) (hQ : Q i = Q j)
      (hp : parity (mallowsInterval α i) = parity (mallowsInterval α j)) :
      mallowsRep α i = mallowsRep α j := by
    let I := mallowsInterval α i
    let J := mallowsInterval α j
    obtain ⟨hiu, hiv⟩ := error_pos α hα hirr i
    obtain ⟨hju, hjv⟩ := error_pos α hα hirr j
    have h₁ := transform_error_root q α I hroot hiv.ne'
    have h₂ := transform_error_root q α J hroot hjv.ne'
    change transform q I = transform q J at hQ
    rw [← hQ] at h₂
    have heq := positive_root_unique _ (hN i hi) (div_pos hiu hiv) (div_pos hju hjv) h₁ h₂
    obtain ⟨hil, hir⟩ := interval_denoms α i
    obtain ⟨hjl, hjr⟩ := interval_denoms α j
    simp only [mallowsRep]
    rw [choose_eq α I hil hir, choose_eq α J hjl hjr, choose_ratio _ hiv,
      choose_ratio _ hjv, even_eq_of_parity_eq hp, heq]
  have hall (k : ℕ) : Q (N + a + k) = Q (N + b + k) ∧
      parity (mallowsInterval α (N + a + k)) = parity (mallowsInterval α (N + b + k)) := by
    induction k with
    | zero => exact ⟨hQ, hp⟩
    | succ k ih =>
      have heq := same_letter (i := N + a + k) (j := N + b + k) (by omega) ih.1 ih.2
      constructor
      · have hform := ih.1
        dsimp only [Q] at hform
        simp only [Q, Nat.add_succ, interval_succ, transform_child]
        rw [heq, even_eq_of_parity_eq ih.2, hform]
      · simp only [Nat.add_succ, interval_succ, heq]
        exact parity_child ih.2 _
  refine ⟨b - a, N + a, by omega, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show N + a + k + (b - a) = N + b + k by omega]
  exact (same_letter (by omega) (hall k).1 (hall k).2).symm

end MallowsPeriodicity

open MallowsPeriodicity in
/-- **Lagrange's theorem for Mallows representations.** For every irrational $\alpha \in (0, 1)$,
the Mallows representation $M(\alpha)$ is eventually periodic if and only if $\alpha$ is a real
quadratic irrational, that is, algebraic of degree $2$ over $\mathbb{Q}$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Corollary 2 (`integers-2025-A78-cor-2`). -/
public theorem isEventuallyPeriodic_mallowsRep_iff_quadratic (α : ℝ) (hα : α ∈ Set.Ioo 0 1)
    (hirr : Irrational α) :
    IsEventuallyPeriodic (mallowsRep α) ↔ IsRealQuadraticIrrational α := by
  constructor
  · intro h
    obtain ⟨i, j, hij, hp, hw⟩ := repeat_parity α h
    exact quadratic_of_repeat α hirr hij (same_future_cross α hα hirr hp hw)
  · intro h
    obtain ⟨q, ha, hroot⟩ := integral_form α h
    exact periodic_of_form α hα hirr q ha hroot

end MetaMathlibExt
