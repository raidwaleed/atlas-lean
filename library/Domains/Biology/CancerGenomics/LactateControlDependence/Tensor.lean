/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateDamageControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elastic stress estimates

Bound the action of a fourth-order tensor by summing squared component bounds.
The displacement error and the change of the elastic coefficients are kept separate.
-/

namespace Domains.Biology.CancerGenomics.LactateDamageControl

open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl
  (Tensor2 Tensor4 contract frobSq apply4)

variable {d : ℕ}

/-- Taking symmetric parts commutes with matrix subtraction. -/
public theorem symPart_sub (U V : Tensor2 d) : symPart (U - V) = symPart U - symPart V := by
  funext i j
  simp only [symPart, Pi.sub_apply]
  ring

/-- The action of a fixed fourth-order tensor commutes with matrix subtraction. -/
public theorem apply4_sub (A : Tensor4 d) (X Y : Tensor2 d) :
    apply4 A (X - Y) = apply4 A X - apply4 A Y := by
  funext i j
  simp only [apply4, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- The squared Frobenius norm of a symmetric part is no larger than that of the matrix. -/
public theorem symPart_le (X : Tensor2 d) : frobSq (symPart X) ≤ frobSq X := by
  simp only [frobSq, contract, ← sq, symPart]
  have h (i j) : ((X i j + X j i) / 2) ^ 2 ≤ (X i j ^ 2 + X j i ^ 2) / 2 := by
    nlinarith [sq_nonneg (X i j - X j i)]
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j
  simp only [← Finset.sum_div, Finset.sum_add_distrib] at hb
  have he : (∑ i, ∑ j, X i j ^ 2) = ∑ i, ∑ j, X j i ^ 2 := Finset.sum_comm
  linarith only [hb, he]

private theorem action_bound {A : Tensor4 d} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i j k l, A i j k l ^ 2 ≤ B) (U : Tensor2 d) :
    frobSq (apply4 A (symPart U)) ≤ (d : ℝ) ^ 4 * B * frobSq U := by
  let X := symPart U
  have hA (i j) : (∑ k, ∑ l, A i j k l ^ 2) ≤ (d : ℝ) ^ 2 * B := by
    have hi := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
      Finset.sum_le_sum (s := Finset.univ) fun l _ => h i j k l
    simpa [sq, mul_assoc] using hi
  have he (i j) : (apply4 A X i j) ^ 2 ≤ (d : ℝ) ^ 2 * B * frobSq U := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : Fin d × Fin d => A i j p.1 p.2) (fun p => X p.1 p.2)
    simp only [Fintype.sum_prod_type] at hcs
    have hx : (∑ k, ∑ l, X k l ^ 2) ≤ frobSq U := by
      simpa only [X, frobSq, contract, sq] using symPart_le U
    exact hcs.trans (mul_le_mul (hA i j) hx
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => he i j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  refine le_trans (le_of_eq ?_) (ht.trans_eq (by ring))
  simp only [X, frobSq, contract, sq]

private theorem add_bound (X Y : Tensor2 d) :
    frobSq (X + Y) ≤ 2 * (frobSq X + frobSq Y) := by
  simp only [frobSq, contract, Pi.add_apply, ← sq, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    nlinarith [sq_nonneg (X i j - Y i j)]

namespace Model

variable {P : Model d}

private theorem coeff_bound (hP : P.Hypotheses) : ∃ L ≥ (0 : ℝ),
    ∀ a b a' b' : ℝ, ∀ i j k l,
      (P.B a b i j k l - P.B a' b' i j k l) ^ 2 ≤
        L * ((a - a') ^ 2 + (b - b') ^ 2) := by
  choose K hK using hP.B_lipschitz
  let r (p : Fin d × Fin d × Fin d × Fin d) := (K p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ) ^ 2
  refine ⟨∑ p, r p, Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  intro a b a' b' i j k l
  have hm : dist (a,b) (a',b') ^ 2 ≤ (a-a') ^ 2 + (b-b') ^ 2 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    rcases le_total |a-a'| |b-b'| with h|h
    · rw [max_eq_right h, sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h, sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)
  have h := pow_le_pow_left₀ dist_nonneg ((hK i j k l).dist_le_mul (a,b) (a',b')) 2
  rw [Real.dist_eq, sq_abs, mul_pow] at h
  have hr : (K i j k l : ℝ) ^ 2 ≤ ∑ p, r p :=
    Finset.single_le_sum (f := r) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ (i,j,k,l))
  exact h.trans (mul_le_mul hr hm (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Under (H1)–(H9) a single positive model constant bounds the squared elastic stress
by the squared gradient norm. It also bounds a squared stress difference by the squared
gradient difference plus the squared change of the phase and damage times the second
squared gradient norm. These are pointwise Frobenius norm estimates for all inputs. -/
public theorem elastic_bounds (hP : P.Hypotheses) : ∃ C > (0 : ℝ),
    (∀ a b : ℝ, ∀ X : Tensor2 d, frobSq (apply4 (P.B a b) (symPart X)) ≤ C * frobSq X) ∧
    ∀ a b a' b' : ℝ, ∀ X Y : Tensor2 d,
      frobSq (apply4 (P.B a b) (symPart X) - apply4 (P.B a' b') (symPart Y)) ≤
        C * (frobSq (X - Y) + ((a - a') ^ 2 + (b - b') ^ 2) * frobSq Y) := by
  obtain ⟨L, hl, hL⟩ := coeff_bound hP
  obtain ⟨M, hM⟩ := hP.B_bounded
  let C := 1 + 2 * (d : ℝ) ^ 4 * (M ^ 2 + L)
  have h₁ (a b) (X : Tensor2 d) : frobSq (apply4 (P.B a b) (symPart X)) ≤
      (d : ℝ) ^ 4 * M ^ 2 * frobSq X := by
    apply action_bound (sq_nonneg M) _ X
    intro i j k l
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hM a b i j k l) 2
  have hcm : 2 * (d : ℝ) ^ 4 * M ^ 2 ≤ C := by
    unfold C; nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) ^ 4 by positivity) hl]
  have hcl : 2 * (d : ℝ) ^ 4 * L ≤ C := by
    unfold C; nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) ^ 4 by positivity) (sq_nonneg M)]
  refine ⟨C, by unfold C; positivity, fun a b X => (h₁ a b X).trans ?_, ?_⟩
  · apply mul_le_mul_of_nonneg_right _ (contract_self_nonneg _)
    linarith only [hcm, show 0 ≤ (d : ℝ) ^ 4 * M ^ 2 by positivity]
  intro a b a' b' X Y
  let r := (a - a') ^ 2 + (b - b') ^ 2
  have hr : 0 ≤ r := by unfold r; positivity
  have h₂ := action_bound (A := P.B a b - P.B a' b') (mul_nonneg hl hr) (hL a b a' b') Y
  have he : apply4 (P.B a b) (symPart X) - apply4 (P.B a' b') (symPart Y) =
      apply4 (P.B a b) (symPart (X-Y)) + apply4 (P.B a b - P.B a' b') (symPart Y) := by
    rw [symPart_sub, apply4_sub]
    funext i j
    simp only [apply4, Pi.sub_apply, Pi.add_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [he]
  refine (add_bound _ _).trans ?_
  change _ ≤ C * (frobSq (X-Y) + r * frobSq Y)
  linarith only [h₁ a b (X-Y), h₂,
    mul_le_mul_of_nonneg_right hcm (show 0 ≤ frobSq (X-Y) from contract_self_nonneg _),
    mul_le_mul_of_nonneg_right hcl (mul_nonneg hr
      (show 0 ≤ frobSq Y from contract_self_nonneg _))]

end Model
end Domains.Biology.CancerGenomics.LactateDamageControl
