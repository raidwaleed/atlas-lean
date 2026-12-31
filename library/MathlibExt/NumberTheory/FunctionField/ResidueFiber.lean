/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FunctionField.ResidueIndependence
import MathlibExt.NumberTheory.FunctionField.ResidueScaledCoefficients
import MathlibExt.NumberTheory.FunctionField.ResidueConstraints

/-!
# Bounds on matrix orbit fibers

Combine separation at the origin with low-degree constraints at the points of a fiber.
-/

open Polynomial Matrix Finset

namespace MetaMathlibExt.PolynomialCharacter

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Field E]

private lemma orbit_entry_degree (q : ℕ) (hq : 1 < q) (A : Matrix ι ι E) (a : E) (n : ℕ) :
    ∀ i j, (orbitMatrix q (C.mapMatrix A) (X + C a) n i j).natDegree ≤ q ^ n := by
  induction n with
  | zero =>
    intro i j
    simp only [orbitMatrix, range_zero, prod_empty, map_one, Matrix.one_apply]
    split <;> simp
  | succ n ih =>
    intro i j
    rw [orbitMatrix_succ, Matrix.mul_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    apply natDegree_mul_le.trans
    refine (Nat.add_le_add (ih i k) ?_).trans
      (show q ^ n + q ^ n ≤ q ^ (n+1) by
        rw [pow_succ, ← mul_two]; exact Nat.mul_le_mul_left _ hq)
    rw [Matrix.sub_apply, algebraMap_matrix_apply]
    apply (natDegree_sub_le _ _).trans
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, natDegree_C, zero_le, max_eq_right,
      Algebra.algebraMap_self_apply]
    split <;> simp [natDegree_pow]

private lemma indicator_degree (q : ℕ) (hq : 1 < q) (A U : Matrix ι ι E) (a : E) (n : ℕ) :
    (matrixIndicator q (C.mapMatrix U) (orbitMatrix q (C.mapMatrix A) (X + C a) n)).natDegree ≤
      q ^ n * (Fintype.card ι * Fintype.card ι * (q - 1)) := by
  let W := orbitMatrix q (C.mapMatrix A) (X + C a) n
  have h (i j) : (1 - (W i j - C (U i j)) ^ (q - 1)).natDegree ≤ (q - 1) * q ^ n := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_pow_le.trans ?_))
    exact Nat.mul_le_mul_left _ ((natDegree_sub_le _ _).trans
      (max_le (orbit_entry_degree q hq A a n i j) (by simp)))
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, (q - 1) * q ^ n :=
      sum_le_sum fun i _ => (natDegree_prod_le _ _).trans (sum_le_sum fun j _ => h i j)
    _ = _ := by simp only [sum_const, card_univ, smul_eq_mul]; ring

private lemma initial_det {K : Type*} [Field K] (q : ℕ) (A : Matrix ι ι E[X]) (t : E[X])
    (n : ℕ) (hn : 0 < n) (π : E[X] →+* K) (hu : IsUnit (π.mapMatrix (orbitMatrix q A t n))) :
    π (A - algebraMap E[X] (Matrix ι ι E[X]) t).det ≠ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  rw [Nat.succ_eq_add_one, Nat.add_comm, orbitMatrix_add, map_mul, Matrix.det_mul] at hdet
  rw [RingHom.map_det]
  simpa [orbitMatrix_succ, show orbitMatrix q A t 0 = 1 by simp [orbitMatrix]] using
    left_ne_zero_of_mul hdet

variable {F : Type*} [Field F] [Fintype F] [Fintype E] [Algebra F E]
    {m : F[X]} [Fintype (AdjoinRoot m)ˣ]

/-- Let `ρ` be a faithful matrix representation modulo a monic polynomial over a field
of size `q`. Let `a` in the extension of size `q^e` give a unit value `v` of the orbit
product of length `e`, with `v^r = 1`, where `e,r` are positive and the `e`-th power fixes
all units. There exist `b,c,d` such that in any extension of size `Q=q^(n*r*e)` with
`n*r*e>0`, each unit fiber on input `x+a` has size at most `Q*(B+d+1)/M` in the displayed
cross-multiplied sense whenever `A≤Q`, `M≤Q`, `b*(A+1)<Q`, and `M*(A+B+c*M)<B*|G|*A`.
Here `G` is the unit group of the quotient. -/
public theorem orbit_fiber_bound (hm : m.Monic) (ρ : AdjoinRoot m →ₐ[F] Matrix ι ι F)
    (hρ : Function.Injective ρ) (a : E) (v : (AdjoinRoot m)ˣ) (e r : ℕ)
    (he₀ : 0 < e) (hr : 0 < r) (he : ∀ u : (AdjoinRoot m)ˣ, u ^ e = u)
    (hc : Fintype.card E = Fintype.card F ^ e) (hrv : v ^ r = 1)
    (hv : orbitMatrix (Fintype.card F) ((algebraMap F E).mapMatrix (ρ (AdjoinRoot.root m))) a e =
      (algebraMap F E).mapMatrix (ρ v)) :
    let q := Fintype.card F
    let T := fun x => (algebraMap F E).mapMatrix (ρ x)
    let U := orbitMatrix q (C.mapMatrix (T (AdjoinRoot.root m))) (X + C a)
    ∃ b c d : ℕ, ∀ (n A B M : ℕ) (K : Type) [Field K] [Fintype K] (f : E →+* K)
      (y : (AdjoinRoot m)ˣ) (S : Finset K),
      let Q := Fintype.card K
      0 < n * r * e → Q = q ^ (n * r * e) → A ≤ Q → M ≤ Q → b * (A + 1) < Q →
      M * (A + B + c * M) < B * Fintype.card (AdjoinRoot m)ˣ * A →
      (∀ x ∈ S, (eval₂RingHom f x).mapMatrix (U (n * r * e)) =
        (eval₂RingHom f x).mapMatrix (C.mapMatrix (T y))) → S.card * M ≤ Q * (B + d + 1) := by
  intro q T U
  obtain ⟨b, hb⟩ := orbit_jet_independence hm ρ hρ a v e r he₀ hr he hc hrv hv
  obtain ⟨c, hC⟩ := scaled_coefficients (ρ (AdjoinRoot.root m)) a
  refine ⟨b, c, Fintype.card ι * Fintype.card ι * (q - 1), ?_⟩
  intro n A B M K _ _ f y S Q hn hQ hA hM hsmall hdim hS
  let D := (C.mapMatrix (T (AdjoinRoot.root m)) -
    algebraMap E[X] (Matrix ι ι E[X]) (X + C a)).det
  let W (g : (AdjoinRoot m)ˣ) := matrixIndicator q (C.mapMatrix (T g)) (U (n * r * e))
  refine fiber_constraints f S W D Q A B M c _ hA ?_ ?_ ?_ ?_ hdim
  · intro g
    rw [hQ]
    exact indicator_degree q Fintype.one_lt_card _ _ _ _
  · rw [hQ]
    exact hb n A (hsmall.trans_eq hQ)
  · intro x hx
    apply initial_det q _ _ _ hn (eval₂RingHom f x)
    rw [hS x hx]
    exact (((y.isUnit.map ρ).map (algebraMap F E).mapMatrix).map C.mapMatrix).map
      (eval₂RingHom f x).mapMatrix
  · intro l j g i
    obtain ⟨p, hp, h⟩ := hC (n * r * e) (T g) (T y) i.val j.val l.val
    exact ⟨p, hp, fun x hx => h K f x (l.isLt.trans_le hM) (hS x hx)⟩

end MetaMathlibExt.PolynomialCharacter
