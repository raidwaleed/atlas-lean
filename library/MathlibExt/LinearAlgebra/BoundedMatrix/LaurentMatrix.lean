/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.BoundedMatrix.HyperplaneCut
public import Mathlib.Algebra.Polynomial.Laurent
import MathlibExt.LinearAlgebra.Matrix.LocallyFinite.BlockDiagonal
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.NoncommRing
/-!
# Matrices over the Laurent polynomials as periodic matrices

Let `X` be a pseudometric space and `R` a ring. If every bounded unit over `X` with entries in
`R[T;T⁻¹]` is stably monomial, then every bounded idempotent `e` over `X` with entries in `R` is,
after adding a coordinate projection as a block, conjugate by a bounded unit to a coordinate
projection. Here all families of points, including those added in stabilizations, are locally
finite.

For the proof, a matrix over `R[T;T⁻¹]` with finite rows and columns, indexed by `J`, is read as a
periodic matrix over `R`, indexed by `J × ℤ`, whose propagation is measured in `X`, ignoring the
degree. If the matrix over `R[T;T⁻¹]` is a product of bounded elementary matrices, then its periodic
matrix conjugates the projection onto the nonnegative degrees to the same matrix as some bounded
unit that differs from the identity in only finitely many degrees over each index of `J`. This
applies to `T * (1 - e) + e` after adding an identity block and permuting the columns; restricting
to these degrees and to degree zero gives the conjugacy for `e`. The calculation takes place in the
ring `Matrix.LocallyFinite` of the matrices with finite rows and finite columns.
-/

@[expose] public section

open Set Function

open scoped LaurentPolynomial

namespace MathlibExt.LinearAlgebra.BoundedMatrix

open Internal

-- The ring of the matrices with finite rows and finite columns.
private abbrev LFMatrix (K S : Type*) [Zero S] := Matrix.LocallyFinite K K S

section Ring

variable {X K S : Type*} [PseudoMetricSpace X] [Ring S]

private theorem toMatrix_mul (M N : LFMatrix K S) :
    (M * N).toMatrix = bmul M.toMatrix N.toMatrix := by
  ext i j
  refine (Matrix.LocallyFinite.mul_apply M N i j).trans (Eq.symm ?_)
  refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
  simpa using left_ne_zero_of_mul hk

private theorem toMatrix_one [DecidableEq K] : (1 : LFMatrix K S).toMatrix = 1 := by
  ext i j
  rw [Matrix.LocallyFinite.one_apply, Matrix.one_apply]
  congr

private theorem toMatrix_one_sub [DecidableEq K] (M : LFMatrix K S) :
    (1 - M).toMatrix = 1 + -M.toMatrix := by
  rw [← toMatrix_one, ← sub_eq_add_neg]
  ext i k
  simp

private theorem mul_eq_zero_of_forall {M N : LFMatrix K S} (h : ∀ i j k, M i j * N j k = 0) :
    M * N = 0 := by
  refine Matrix.LocallyFinite.toMatrix_injective ?_
  rw [toMatrix_mul]
  exact funext fun i => funext fun k => (finsum_congr fun j => h i j k).trans finsum_zero

-- A bounded matrix over a locally finite family, as an element of the ring.
private def ofBounded {p : K → X} (hp : LocallyFiniteFamily p) {A : Matrix K K S}
    (hA : IsBoundedMatrix p p A) : LFMatrix K S := ⟨A, hA.finite_row hp, hA.finite_col hp⟩

end Ring

variable {J : Type*} {R : Type*} [Ring R]

section Periodic

-- The matrix over `R` with index set `J × ℤ` defined by a matrix over the Laurent polynomials.
private def periodic (A : LFMatrix J R[T;T⁻¹]) : LFMatrix (J × ℤ) R where
  toMatrix x y := (A x.1 y.1).coeff (x.2 - y.2)
  row_finite x := by
    refine ((A.row_finite x.1).biUnion fun k _ => ((A x.1 k).coeff.support.finite_toSet.image
      fun c => (k, x.2 - c))).subset ?_
    rintro ⟨k, b⟩ h
    refine mem_biUnion (fun h' => h (by simp [h'])) ⟨x.2 - b, Finsupp.mem_support_iff.2 h, ?_⟩
    simp
  column_finite y := by
    refine ((A.column_finite y.1).biUnion fun j _ => ((A j y.1).coeff.support.finite_toSet.image
      fun c => (j, y.2 + c))).subset ?_
    rintro ⟨j, a⟩ h
    refine mem_biUnion (fun h' => h (by simp [h'])) ⟨a - y.2, Finsupp.mem_support_iff.2 h, ?_⟩
    simp

private theorem periodic_ne_zero {A : LFMatrix J R[T;T⁻¹]} {x y : J × ℤ} (h : periodic A x y ≠ 0) :
    A x.1 y.1 ≠ 0 := fun h' => h (by simp [periodic, h'])

private theorem coeff_mul_eq_finsum (f g : R[T;T⁻¹]) (a c : ℤ) :
    (f * g).coeff (a - c) = ∑ᶠ b : ℤ, f.coeff (a - b) * g.coeff (b - c) := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left, ← finsum_comp_equiv (Equiv.subLeft a)
    (f := fun b => f.coeff (a - b) * g.coeff (b - c))]
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [finsum_eq_sum_of_support_subset _ (s := f.coeff.support) fun m hm =>
    Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hm)]
  exact Finset.sum_congr rfl fun m _ => by simp only [show -m + (a - c) = a - m - c by omega]

private theorem periodic_mul (A B : LFMatrix J R[T;T⁻¹]) :
    periodic (A * B) = periodic A * periodic B := by
  refine Matrix.LocallyFinite.toMatrix_injective ?_
  rw [toMatrix_mul]
  ext ⟨i, a⟩ ⟨m, c⟩
  have hfin : (support fun z : J × ℤ => periodic A (i, a) z * periodic B z (m, c)).Finite :=
    ((periodic A).row_finite (i, a)).subset fun z hz => left_ne_zero_of_mul hz
  change ((A * B) i m).coeff (a - c) = ∑ᶠ z : J × ℤ, periodic A (i, a) z * periodic B z (m, c)
  rw [finsum_curry _ hfin, toMatrix_mul]
  let φ : R[T;T⁻¹] →+ R :=
    { toFun := fun f => f.coeff (a - c)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact (φ.map_finsum ((A.row_finite i).subset fun k hk => left_ne_zero_of_mul hk)).trans
    (finsum_congr fun k => coeff_mul_eq_finsum _ _ _ _)

private theorem periodic_add (A B : LFMatrix J R[T;T⁻¹]) :
    periodic (A + B) = periodic A + periodic B := rfl

private theorem periodic_one : periodic (1 : LFMatrix J R[T;T⁻¹]) = 1 := by
  classical
  ext ⟨i, a⟩ ⟨k, b⟩
  change ((1 : LFMatrix J R[T;T⁻¹]) i k).coeff (a - b) = _
  rw [toMatrix_one, toMatrix_one, Matrix.one_apply, Matrix.one_apply]
  by_cases h : i = k
  · subst h
    rw [ite_eq_left rfl, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases hab : a = b
    · simp [hab]
    · have h1 : (0 : ℤ) ≠ a - b := fun h => hab (by omega)
      simp [hab, h1]
      omega
  · simp [h]

end Periodic

section Strip

-- A set of indices with finitely many degrees over each index of `J`.
private def FiberFinite (Z : Set (J × ℤ)) : Prop := ∀ j, {a | (j, a) ∈ Z}.Finite

private theorem FiberFinite.union {Z Z' : Set (J × ℤ)} (h : FiberFinite Z) (h' : FiberFinite Z') :
    FiberFinite (Z ∪ Z') := fun j => ((h j).union (h' j)).subset fun _ ha => ha

-- The nonzero entries of `M` lie in finitely many degrees over each index of `J`.
private def IsStrip (M : LFMatrix (J × ℤ) R) : Prop :=
  ∃ Z : Set (J × ℤ), FiberFinite Z ∧ ∀ x y, M x y ≠ 0 → x ∈ Z ∧ y ∈ Z

namespace IsStrip

private theorem add {M N : LFMatrix (J × ℤ) R} (hM : IsStrip M) (hN : IsStrip N) :
    IsStrip (M + N) := by
  obtain ⟨Z, hZ, h⟩ := hM
  obtain ⟨Z', hZ', h'⟩ := hN
  refine ⟨Z ∪ Z', hZ.union hZ', fun x y hxy => ?_⟩
  by_cases h1 : M x y = 0
  · have h2 : N x y ≠ 0 := fun h2 => hxy (by
      rw [Matrix.LocallyFinite.add_apply, h1, h2, add_zero])
    exact ⟨Or.inr (h' x y h2).1, Or.inr (h' x y h2).2⟩
  · exact ⟨Or.inl (h x y h1).1, Or.inl (h x y h1).2⟩

private theorem mul {M N : LFMatrix (J × ℤ) R} (hM : IsStrip M) (hN : IsStrip N) :
    IsStrip (M * N) := by
  obtain ⟨Z, hZ, h⟩ := hM
  obtain ⟨Z', hZ', h'⟩ := hN
  refine ⟨Z ∪ Z', hZ.union hZ', fun x y hxy => ?_⟩
  obtain ⟨z, hz, hz'⟩ := Matrix.LocallyFinite.exists_comp_term M N x y hxy
  exact ⟨Or.inl (h x z hz).1, Or.inr (h' z y hz').2⟩

private theorem neg {M : LFMatrix (J × ℤ) R} (hM : IsStrip M) : IsStrip (-M) := by
  obtain ⟨Z, hZ, h⟩ := hM
  exact ⟨Z, hZ, fun x y hxy => h x y fun h1 => hxy (by
    rw [Matrix.LocallyFinite.neg_apply, h1, neg_zero])⟩

private theorem periodic_mul_mul {M : LFMatrix (J × ℤ) R} (hM : IsStrip M)
    (A B : LFMatrix J R[T;T⁻¹]) : IsStrip (periodic A * M * periodic B) := by
  obtain ⟨Z, hZ, h⟩ := hM
  let Z₁ : Set (J × ℤ) := {x | ∃ z ∈ Z, periodic A x z ≠ 0}
  let Z₂ : Set (J × ℤ) := {y | ∃ z ∈ Z, periodic B z y ≠ 0}
  have hZ₁ : FiberFinite Z₁ := by
    intro j
    refine ((A.row_finite j).biUnion fun k _ => ((hZ k).prod
      (A j k).coeff.support.finite_toSet).image fun q => q.1 + q.2).subset ?_
    rintro a ⟨⟨k, b⟩, hz, hne⟩
    refine mem_biUnion (periodic_ne_zero hne) ⟨(b, a - b), ⟨hz, Finsupp.mem_support_iff.2 hne⟩, ?_⟩
    change b + (a - b) = a
    ring
  have hZ₂ : FiberFinite Z₂ := by
    intro k
    refine ((B.column_finite k).biUnion fun j _ => ((hZ j).prod
      (B j k).coeff.support.finite_toSet).image fun q => q.1 - q.2).subset ?_
    rintro b ⟨⟨j, a⟩, hz, hne⟩
    refine mem_biUnion (periodic_ne_zero hne) ⟨(a, a - b), ⟨hz, Finsupp.mem_support_iff.2 hne⟩, ?_⟩
    change a - (a - b) = b
    ring
  refine ⟨Z₁ ∪ Z₂, hZ₁.union hZ₂, fun x y hxy => ?_⟩
  obtain ⟨z, hz, hz'⟩ := Matrix.LocallyFinite.exists_comp_term _ _ x y hxy
  obtain ⟨w, hw, hw'⟩ := Matrix.LocallyFinite.exists_comp_term _ _ x z hz
  exact ⟨Or.inl ⟨w, (h w z hw').1, hw⟩, Or.inr ⟨z, (h w z hw').2, hz'⟩⟩

end IsStrip

end Strip

section Projection

-- The projection onto the nonnegative degrees.
private noncomputable def nonnegProj (J R : Type*) [Ring R] : LFMatrix (J × ℤ) R :=
  .diagonal fun x => if 0 ≤ x.2 then 1 else 0

private theorem mul_nonnegProj (M : LFMatrix (J × ℤ) R) (x y : J × ℤ) :
    (M * nonnegProj J R) x y = if 0 ≤ y.2 then M x y else 0 :=
  (Matrix.LocallyFinite.comp_diagonal_apply M _ x y).trans (by split_ifs <;> simp)

private theorem nonnegProj_mul (M : LFMatrix (J × ℤ) R) (x y : J × ℤ) :
    (nonnegProj J R * M) x y = if 0 ≤ x.2 then M x y else 0 :=
  (Matrix.LocallyFinite.diagonal_comp_apply _ M x y).trans (by split_ifs <;> simp)

private theorem nonnegProj_mul_self : nonnegProj J R * nonnegProj J R = nonnegProj J R := by
  ext x y
  rw [mul_nonnegProj, nonnegProj, Matrix.LocallyFinite.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    split_ifs <;> rfl
  · simp [hxy]

end Projection

section Conjugation

variable {X : Type*} [PseudoMetricSpace X] {p : J → X}

-- The matrix `M` has bounded propagation over `X`, for the family `p` of points.
private def IsBoundedOver (p : J → X) (M : LFMatrix (J × ℤ) R) : Prop :=
  IsBoundedMatrix (p ∘ Prod.fst) (p ∘ Prod.fst) M.toMatrix

namespace IsBoundedOver

private theorem mul {M N : LFMatrix (J × ℤ) R} (hM : IsBoundedOver p M) (hN : IsBoundedOver p N) :
    IsBoundedOver p (M * N) := by
  rw [IsBoundedOver, toMatrix_mul]
  exact IsBoundedMatrix.bmul hM hN

private theorem add {M N : LFMatrix (J × ℤ) R} (hM : IsBoundedOver p M) (hN : IsBoundedOver p N) :
    IsBoundedOver p (M + N) := IsBoundedMatrix.add hM hN

private theorem neg {M : LFMatrix (J × ℤ) R} (hM : IsBoundedOver p M) : IsBoundedOver p (-M) :=
  IsBoundedMatrix.neg hM

private theorem sub {M N : LFMatrix (J × ℤ) R} (hM : IsBoundedOver p M) (hN : IsBoundedOver p N) :
    IsBoundedOver p (M - N) := by
  rw [sub_eq_add_neg]
  exact hM.add hN.neg

private theorem one : IsBoundedOver p (1 : LFMatrix (J × ℤ) R) := by
  classical
  rw [IsBoundedOver, toMatrix_one]
  exact isBoundedMatrix_one _

private theorem nonnegProj : IsBoundedOver p (nonnegProj J R) := by
  refine ⟨0, fun x y h => ?_⟩
  by_cases hxy : x = y
  · rw [hxy, dist_self]
  · exact absurd ((Matrix.LocallyFinite.diagonal_apply _ x y).trans (ite_eq_right hxy)) h

private theorem periodic {A : LFMatrix J R[T;T⁻¹]} (hA : IsBoundedMatrix p p A.toMatrix) :
    IsBoundedOver p (periodic A) := by
  obtain ⟨d, hd⟩ := hA
  exact ⟨d, fun x y h => hd x.1 y.1 (periodic_ne_zero h)⟩

end IsBoundedOver

-- The part of a periodic elementary matrix that changes the sign of the degree is a strip.
private theorem isStrip_crossing {N : LFMatrix J R[T;T⁻¹]} {M : LFMatrix (J × ℤ) R}
    (hM : ∀ x y, M x y ≠ 0 → periodic N x y ≠ 0 ∧ ¬ (0 ≤ x.2 ↔ 0 ≤ y.2)) : IsStrip M := by
  have key : ∀ a b : ℤ, ¬ (0 ≤ a ↔ 0 ≤ b) → |a| ≤ |a - b| ∧ |b| ≤ |a - b| := by
    intro a b h
    rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
    · exact absurd ⟨fun _ => hb, fun _ => ha⟩ h
    · rw [abs_of_nonneg ha, abs_of_neg hb, abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_neg ha, abs_of_nonneg hb, abs_of_neg (by omega)]
      omega
    · exact absurd ⟨fun h1 => by omega, fun h1 => by omega⟩ h
  have hball : ∀ c : ℤ, {a : ℤ | |a| ≤ |c|}.Finite := fun c =>
    (finite_Icc (-|c|) |c|).subset fun a ha => abs_le.1 ha
  let Z₁ : Set (J × ℤ) := {x | ∃ y, M x y ≠ 0}
  let Z₂ : Set (J × ℤ) := {y | ∃ x, M x y ≠ 0}
  have hZ₁ : FiberFinite Z₁ := by
    intro j
    refine ((N.row_finite j).biUnion fun k _ => (N j k).coeff.support.finite_toSet.biUnion
      fun c _ => hball c).subset ?_
    rintro a ⟨⟨k, b⟩, h⟩
    obtain ⟨h1, h2⟩ := hM _ _ h
    exact mem_biUnion (periodic_ne_zero h1) (mem_biUnion (Finsupp.mem_support_iff.2 h1)
      (key a b h2).1)
  have hZ₂ : FiberFinite Z₂ := by
    intro k
    refine ((N.column_finite k).biUnion fun j _ => (N j k).coeff.support.finite_toSet.biUnion
      fun c _ => hball c).subset ?_
    rintro b ⟨⟨j, a⟩, h⟩
    obtain ⟨h1, h2⟩ := hM _ _ h
    exact mem_biUnion (periodic_ne_zero h1) (mem_biUnion (Finsupp.mem_support_iff.2 h1)
      (key a b h2).2)
  exact ⟨Z₁ ∪ Z₂, hZ₁.union hZ₂, fun x y h => ⟨Or.inl ⟨y, h⟩, Or.inr ⟨x, h⟩⟩⟩

-- The algebra behind `hasStripConj_elementary`.
private theorem crossing_identities {S : Type*} [Ring S] {ν P c : S} (h0 : ν * ν = 0)
    (h1 : ν * (P * ν) = 0) (hP : P * P = P) (hc : c = P * ν + ν * P - P * ν * P - P * ν * P) :
    c * c = 0 ∧ (1 + ν) * P = (1 + c) * P * (1 - c) * (1 + ν) := by
  have h0' : ∀ x, ν * (ν * x) = 0 := fun x => by rw [← mul_assoc, h0, zero_mul]
  have h1' : ∀ x, ν * (P * (ν * x)) = 0 := fun x => by
    rw [← mul_assoc P, ← mul_assoc, h1, zero_mul]
  have hP' : ∀ x, P * (P * x) = P * x := fun x => by rw [← mul_assoc, hP]
  subst hc
  constructor
  · simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, h1, h0', h1', hP', mul_zero, add_zero,
      sub_zero]
  · simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, h0, h1, h1', hP,
      hP', mul_zero, add_zero, sub_zero]
    abel

private theorem one_add_mul_one_sub {S : Type*} [Ring S] {c : S} (h : c * c = 0) :
    (1 + c) * (1 - c) = 1 ∧ (1 - c) * (1 + c) = 1 :=
  ⟨by rw [show (1 + c) * (1 - c) = 1 - c * c by noncomm_ring, h, sub_zero],
    by rw [show (1 - c) * (1 + c) = 1 - c * c by noncomm_ring, h, sub_zero]⟩

private theorem mul_sub_one_eq {S : Type*} [Ring S] (x y : S) :
    x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) := by
  noncomm_ring

-- The periodic matrix of `A` conjugates the projection onto the nonnegative degrees like a unit
-- that differs from the identity in finitely many degrees over each index.
private def HasStripConj (p : J → X) (A : LFMatrix J R[T;T⁻¹]) : Prop :=
  ∃ W W' : LFMatrix (J × ℤ) R, W * W' = 1 ∧ W' * W = 1 ∧ IsStrip (W - 1) ∧ IsStrip (W' - 1) ∧
    IsBoundedOver p W ∧ IsBoundedOver p W' ∧
    periodic A * nonnegProj J R = W * nonnegProj J R * W' * periodic A

-- Elementary matrices conjugate the projection like a strip unit.
private theorem hasStripConj_elementary [DecidableEq J] {a : LFMatrix J R[T;T⁻¹]}
    (h : IsBoundedElementary p a.toMatrix) :
    HasStripConj p a ∧ ∃ a' : LFMatrix J R[T;T⁻¹], IsBoundedMatrix p p a'.toMatrix ∧ a * a' = 1 ∧
      a' * a = 1 := by
  obtain ⟨hA, S, hS⟩ := h
  let n := a - 1
  have hnval : n.toMatrix = a.toMatrix - 1 := by rw [← toMatrix_one]; ext i k; simp [n]
  have hnS : ∀ i k, n i k ≠ 0 → i ∈ S ∧ k ∉ S := fun i k h => hS i k (by rwa [← hnval])
  have hnn : n * n = 0 := mul_eq_zero_of_forall fun i j k => by
    by_contra h1
    exact (hnS i j (left_ne_zero_of_mul h1)).2 (hnS j k (right_ne_zero_of_mul h1)).1
  have ha : a = 1 + n := by simp [n]
  have hnb : IsBoundedMatrix p p n.toMatrix := by
    rw [hnval, sub_eq_add_neg]
    exact hA.add (isBoundedMatrix_one p).neg
  constructor
  · let ν := periodic n
    let P := nonnegProj J R
    have hνS : ∀ x y, ν x y ≠ 0 → x.1 ∈ S ∧ y.1 ∉ S := fun x y hxy =>
      hnS _ _ (periodic_ne_zero hxy)
    have h0 : ν * ν = 0 := mul_eq_zero_of_forall fun x z y => by
      by_contra h1
      exact (hνS x z (left_ne_zero_of_mul h1)).2 (hνS z y (right_ne_zero_of_mul h1)).1
    have h1 : ν * (P * ν) = 0 := mul_eq_zero_of_forall fun x z y => by
      rw [nonnegProj_mul]
      by_contra h1
      have h3 : ν z y ≠ 0 := fun h3 => right_ne_zero_of_mul h1 (by rw [h3, ite_self])
      exact (hνS x z (left_ne_zero_of_mul h1)).2 (hνS z y h3).1
    let c := P * ν + ν * P - P * ν * P - P * ν * P
    obtain ⟨hcc, hconj⟩ := crossing_identities h0 h1 nonnegProj_mul_self (c := c) rfl
    have hνb : IsBoundedOver p ν := .periodic hnb
    have hPb : IsBoundedOver p P := .nonnegProj
    have hcb : IsBoundedOver p c := (((hPb.mul hνb).add (hνb.mul hPb)).sub
      ((hPb.mul hνb).mul hPb)).sub ((hPb.mul hνb).mul hPb)
    have hcs : IsStrip c := by
      refine isStrip_crossing (N := n) fun x y hxy => ?_
      have h2 : c x y = (if 0 ≤ x.2 then ν x y else 0) + (if 0 ≤ y.2 then ν x y else 0) -
          (if 0 ≤ y.2 then if 0 ≤ x.2 then ν x y else 0 else 0) -
          (if 0 ≤ y.2 then if 0 ≤ x.2 then ν x y else 0 else 0) := by
        change (P * ν + ν * P - P * ν * P - P * ν * P) x y = _
        rw [Matrix.LocallyFinite.sub_apply, Matrix.LocallyFinite.sub_apply,
          Matrix.LocallyFinite.add_apply, mul_nonnegProj, mul_nonnegProj, nonnegProj_mul]
      rw [h2] at hxy
      by_cases hx : 0 ≤ x.2 <;> by_cases hy : 0 ≤ y.2
      · simp [hx, hy] at hxy
      · simp only [hx, hy, ite_true, ite_false, add_zero, sub_zero] at hxy
        exact ⟨hxy, fun h3 => hy (h3.1 hx)⟩
      · simp only [hx, hy, ite_true, ite_false, zero_add, sub_zero] at hxy
        exact ⟨hxy, fun h3 => hx (h3.2 hy)⟩
      · simp [hx, hy] at hxy
    refine ⟨1 + c, 1 - c, (one_add_mul_one_sub hcc).1, (one_add_mul_one_sub hcc).2, ?_, ?_,
      IsBoundedOver.one.add hcb, IsBoundedOver.one.sub hcb, ?_⟩
    · rwa [add_sub_cancel_left]
    · rw [sub_sub_cancel_left]
      exact hcs.neg
    · rw [ha, periodic_add, periodic_one]
      exact hconj
  · refine ⟨1 - n, ?_, by rw [ha]; exact (one_add_mul_one_sub hnn).1,
      by rw [ha]; exact (one_add_mul_one_sub hnn).2⟩
    rw [toMatrix_one_sub]
    exact (isBoundedMatrix_one p).add hnb.neg

-- Products of bounded elementary matrices conjugate the projection like a strip unit.
private theorem IsElementaryProduct.hasStripConj [DecidableEq J] (hp : LocallyFiniteFamily p)
    {A : Matrix J J R[T;T⁻¹]} (h : IsElementaryProduct p A) :
    ∀ m : LFMatrix J R[T;T⁻¹], m.toMatrix = A → HasStripConj p m := by
  induction h with
  | one =>
    intro m hm
    obtain rfl : m = 1 :=
      Matrix.LocallyFinite.toMatrix_injective (hm.trans toMatrix_one.symm)
    have h1 : IsStrip (1 - 1 : LFMatrix (J × ℤ) R) := by
      rw [sub_self]
      exact ⟨∅, fun j => by simp, fun x y h => absurd rfl h⟩
    exact ⟨1, 1, one_mul 1, one_mul 1, h1, h1, .one, .one, by rw [periodic_one]; simp⟩
  | @mul A B hA hB ih =>
    intro m hm
    let a₀ := ofBounded hp hA.1
    let b₀ := ofBounded hp hB.isBoundedMatrix
    obtain rfl : m = a₀ * b₀ :=
      Matrix.LocallyFinite.toMatrix_injective (hm.trans (toMatrix_mul a₀ b₀).symm)
    obtain ⟨⟨W₁, W₁', h1, h1', h2, h2', h3, h3', h4⟩, c₀, hc₀, hac, hca⟩ :=
      hasStripConj_elementary (a := a₀) hA
    obtain ⟨W₂, W₂', k1, k1', k2, k2', k3, k3', k4⟩ := ih b₀ rfl
    let a := periodic a₀
    let a' := periodic c₀
    have haa' : a * a' = 1 := by rw [← periodic_mul, hac, periodic_one]
    have ha'a : a' * a = 1 := by rw [← periodic_mul, hca, periodic_one]
    have hab : IsBoundedOver p a := .periodic hA.1
    have ha'b : IsBoundedOver p a' := .periodic hc₀
    have r1 : ∀ x, W₁ * (W₁' * x) = x := fun x => by rw [← mul_assoc, h1, one_mul]
    have r2 : ∀ x, W₂ * (W₂' * x) = x := fun x => by rw [← mul_assoc, k1, one_mul]
    have r2' : ∀ x, W₂' * (W₂ * x) = x := fun x => by rw [← mul_assoc, k1', one_mul]
    have r3 : ∀ x, a * (a' * x) = x := fun x => by rw [← mul_assoc, haa', one_mul]
    have r3' : ∀ x, a' * (a * x) = x := fun x => by rw [← mul_assoc, ha'a, one_mul]
    have h6 : ∀ V, a * (V - 1) * a' = a * V * a' - 1 := fun V => by
      rw [mul_sub, sub_mul, mul_one, haa']
    refine ⟨a * W₂ * a' * W₁, W₁' * a * W₂' * a', ?_, ?_, ?_, ?_,
      ((hab.mul k3).mul ha'b).mul h3, ((h3'.mul hab).mul k3').mul ha'b, ?_⟩
    · simp only [mul_assoc, r1, r3', r2, haa']
    · simp only [mul_assoc, r3', r2', r3, h1']
    · have h7 := k2.periodic_mul_mul a₀ c₀
      rw [h6] at h7
      rw [mul_sub_one_eq]
      exact ((h7.mul h2).add h7).add h2
    · have h7 := k2'.periodic_mul_mul a₀ c₀
      rw [h6] at h7
      rw [show W₁' * a * W₂' * a' = W₁' * (a * W₂' * a') by simp only [mul_assoc], mul_sub_one_eq]
      exact ((h2'.mul h7).add h2').add h7
    · rw [periodic_mul, mul_assoc, k4]
      have h5 : W₁ * (nonnegProj J R * (W₁' * a)) = a * nonnegProj J R := by
        rw [h4]
        simp only [mul_assoc]
        rfl
      change a * (W₂ * nonnegProj J R * W₂' * periodic b₀) =
        a * W₂ * a' * W₁ * nonnegProj J R * (W₁' * a * W₂' * a') * (a * periodic b₀)
      calc a * (W₂ * nonnegProj J R * W₂' * periodic b₀) =
            a * W₂ * a' * (a * nonnegProj J R) * W₂' * periodic b₀ := by
              simp only [mul_assoc, r3']
        _ = _ := by
              rw [← h5]
              simp only [mul_assoc, r3']

end Conjugation

section Restrict

-- The restriction of a product along an injection whose range is respected by the left factor.
private theorem bmul_submatrix_of_injective {ι κ S : Type*} [Ring S] {g : κ → ι} (hg : Injective g)
    {M N : Matrix ι ι S} (hM : ∀ a k, M (g a) k ≠ 0 → k ∈ range g) :
    bmul (M.submatrix g g) (N.submatrix g g) = (bmul M N).submatrix g g := by
  ext a b
  exact (bmul_apply_of_injective hg (hM a) (g b)).symm

end Restrict

section Idempotent

variable {X : Type} [PseudoMetricSpace X] {R : Type} [Ring R]

-- The matrix `T ^ c * M`.
private noncomputable def monomial {ι : Type} (c : ℤ) (M : LFMatrix ι R) : LFMatrix ι R[T;T⁻¹] :=
  .map ⟨fun x => .single c x, AddMonoidAlgebra.single_zero _⟩ M

private theorem monomial_add {ι : Type} (c : ℤ) (M N : LFMatrix ι R) :
    monomial c (M + N) = monomial c M + monomial c N := by
  ext i k : 1
  exact AddMonoidAlgebra.single_add _ _ _

private theorem monomial_zero {ι : Type} (c : ℤ) : monomial c (0 : LFMatrix ι R) = 0 := by
  ext i k : 1
  exact AddMonoidAlgebra.single_zero _

private theorem monomial_one {ι : Type} : monomial 0 (1 : LFMatrix ι R) = 1 := by
  classical
  ext i k : 1
  change AddMonoidAlgebra.single 0 ((1 : LFMatrix ι R) i k) = _
  rw [toMatrix_one, toMatrix_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · rfl
  · exact AddMonoidAlgebra.single_zero _

private theorem monomial_mul {ι : Type} (a b : ℤ) (M N : LFMatrix ι R) :
    monomial a M * monomial b N = monomial (a + b) (M * N) := by
  ext i k : 1
  let φ : R →+ R[T;T⁻¹] :=
    { toFun := fun x => .single (a + b) x
      map_zero' := AddMonoidAlgebra.single_zero _
      map_add' := fun x y => AddMonoidAlgebra.single_add _ _ _ }
  change _ = φ ((M * N) i k)
  rw [toMatrix_mul, toMatrix_mul]
  refine Eq.trans ?_
    (φ.map_finsum ((M.row_finite i).subset fun j hj => left_ne_zero_of_mul hj)).symm
  exact finsum_congr fun j => AddMonoidAlgebra.single_mul_single _ _ _ _

-- The unit `T ^ c * (1 - e) + e` attached to an idempotent.
private noncomputable def laurentUnit {ι : Type} (e : LFMatrix ι R) (c : ℤ) :
    LFMatrix ι R[T;T⁻¹] := monomial c (1 - e) + monomial 0 e

private theorem laurentUnit_mul {ι : Type} {e : LFMatrix ι R} (he : e * e = e) (c : ℤ) :
    laurentUnit e c * laurentUnit e (-c) = 1 := by
  have h1 : (1 - e) * (1 - e) = 1 - e := by rw [mul_sub, sub_mul, sub_mul, he]; simp
  have h2 : (1 - e) * e = 0 := by rw [sub_mul, he, one_mul, sub_self]
  have h3 : e * (1 - e) = 0 := by rw [mul_sub, he, mul_one, sub_self]
  rw [laurentUnit, laurentUnit, add_mul, mul_add, mul_add, monomial_mul, monomial_mul, monomial_mul,
    monomial_mul, h1, h2, h3, he, monomial_zero, monomial_zero, add_zero, zero_add,
    add_neg_cancel, add_zero, ← monomial_add, sub_add_cancel, monomial_one]

private theorem isBoundedMatrix_laurentUnit {ι : Type} {p : ι → X} {e : LFMatrix ι R}
    (he : IsBoundedMatrix p p e.toMatrix) (c : ℤ) :
    IsBoundedMatrix p p (laurentUnit e c).toMatrix := by
  classical
  have h (c : ℤ) {M : LFMatrix ι R} (hM : IsBoundedMatrix p p M.toMatrix) :
      IsBoundedMatrix p p (monomial c M).toMatrix := by
    obtain ⟨d, hd⟩ := hM
    refine ⟨d, fun i k hik => hd i k fun h0 => hik ?_⟩
    change AddMonoidAlgebra.single c (M i k) = 0
    rw [h0, AddMonoidAlgebra.single_zero]
  refine (h c ?_).add (h 0 he)
  rw [toMatrix_one_sub]
  exact (isBoundedMatrix_one p).add he.neg

-- The conjugate of the projection onto the nonnegative degrees by the periodic matrix of
-- `T * (1 - ê) + ê`: it is `ê` in degree `0`.
private noncomputable def cutIdempotent {J : Type} (ê : LFMatrix J R) : LFMatrix (J × ℤ) R :=
  (Matrix.LocallyFinite.blockDiagonal fun a : ℤ =>
    if a = 0 then ê else if 0 < a then 1 else 0).reindex (.prodComm _ _) (.prodComm _ _)

private theorem cutIdempotent_apply {J : Type} (ê : LFMatrix J R) (x y : J × ℤ) :
    cutIdempotent ê x y = if x.2 = y.2 then
      (if x.2 = 0 then ê else if 0 < x.2 then 1 else 0 : LFMatrix J R) x.1 y.1 else 0 := by
  rw [cutIdempotent, Matrix.LocallyFinite.reindex_apply, Matrix.LocallyFinite.blockDiagonal_apply]
  congr

private theorem cutIdempotent_mul {J : Type} {ê : LFMatrix J R} (hê : ê * ê = ê) :
    cutIdempotent ê * periodic (laurentUnit ê 1) =
      periodic (laurentUnit ê 1) * nonnegProj J R := by
  ext ⟨j, a⟩ ⟨k, b⟩
  rw [mul_nonnegProj]
  -- the coefficients of the unit
  let L : LFMatrix J R := if a - b = 1 then 1 - ê else if a - b = 0 then ê else 0
  have hL (l : J) : periodic (laurentUnit ê 1) (l, a) (k, b) = L l k := by
    change (AddMonoidAlgebra.single 1 ((1 - ê) l k) + AddMonoidAlgebra.single 0 (ê l k)
      : R[T;T⁻¹]).coeff (a - b) = _
    rw [AddMonoidAlgebra.coeff_add, add_apply, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h1 : a - b = 1
    · simp [L, h1]
    · by_cases h0 : a - b = 0
      · simp [L, h0]
      · simp [L, h1, h0, Ne.symm h1, Ne.symm h0]
  let D : LFMatrix J R := if a = 0 then ê else if 0 < a then 1 else 0
  have h1 : (cutIdempotent ê * periodic (laurentUnit ê 1)) (j, a) (k, b) = (D * L) j k := by
    rw [toMatrix_mul, toMatrix_mul]
    refine (bmul_apply_of_injective (g := fun l : J => (l, a)) (fun l l' h => congrArg Prod.fst h)
      ?_ _).trans (finsum_congr fun l => ?_)
    · rintro ⟨l, c⟩ hz
      by_cases hc : a = c
      · exact ⟨l, Prod.ext rfl hc⟩
      · exact absurd ((cutIdempotent_apply ê (j, a) (l, c)).trans (ite_eq_right hc)) hz
    · rw [hL, cutIdempotent_apply, ite_eq_left rfl]
  rw [h1, hL]
  have h3 : ê * (1 - ê) = 0 := by rw [mul_sub, hê, mul_one, sub_self]
  have h2 : D * L = if 0 ≤ b then L else 0 := by
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · have hD : D = 0 := by simp [D, ha.ne, ha.not_gt]
      by_cases hb : 0 ≤ b
      · have hL0 : L = 0 := by
          simp [L, show a - b ≠ 1 by omega, show a - b ≠ 0 by omega]
        rw [hL0]
        simp
      · rw [hD, ite_eq_right hb, zero_mul]
    · have hD : D = ê := by simp [D]
      rw [hD]
      by_cases hb1 : 0 - b = 1
      · rw [ite_eq_right (by omega)]
        simp only [L, hb1, ite_true, h3]
      · by_cases hb0 : 0 - b = 0
        · obtain rfl : b = 0 := by omega
          simp [L, hê]
        · simp only [L, hb1, hb0, ite_false, mul_zero, ite_self]
    · have hD : D = 1 := by simp [D, ha.ne', ha]
      by_cases hb : 0 ≤ b
      · rw [hD, one_mul, ite_eq_left hb]
      · have hL0 : L = 0 := by
          simp [L, show a - b ≠ 1 by omega, show a - b ≠ 0 by omega]
        rw [hL0]
        simp
  rw [h2]
  split_ifs <;> rfl

private theorem HasStripConj.of_submatrix {J : Type} {p : J → X} {M : LFMatrix J R[T;T⁻¹]}
    (σ : Equiv.Perm J) (h : HasStripConj p (M.submatrix (.refl J) σ.toEmbedding)) :
    HasStripConj p M := by
  obtain ⟨W, W', h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨W, W', h1, h2, h3, h4, h5, h6, ?_⟩
  ext x y
  have h8 := congrArg (fun m : LFMatrix (J × ℤ) R => m x (σ.symm y.1, y.2)) h7
  have h9 : ∀ x, periodic (M.submatrix (.refl J) σ.toEmbedding) x (σ.symm y.1, y.2) =
      periodic M x y := fun x => by
    change (M x.1 (σ (σ.symm y.1))).coeff (x.2 - y.2) = (M x.1 y.1).coeff (x.2 - y.2)
    rw [Equiv.apply_symm_apply]
  simp only [mul_nonnegProj, h9] at h8
  rw [mul_nonnegProj, h8, toMatrix_mul (W * _ * W'), toMatrix_mul (W * _ * W')]
  exact finsum_congr fun z => by rw [h9]

private theorem laurentUnit_apply {ι : Type} (e : LFMatrix ι R) (c : ℤ) (i k : ι)
    [Decidable (i = k)] :
    laurentUnit e c i k = .single c ((if i = k then 1 else 0) - e i k) + .single 0 (e i k) := by
  change AddMonoidAlgebra.single c ((1 - e) i k) + AddMonoidAlgebra.single 0 (e i k) = _
  rw [Matrix.LocallyFinite.sub_apply, Matrix.LocallyFinite.one_apply]
  congr

/-- **Idempotents from units over the Laurent polynomials.** Let $X$ be a pseudometric space and $R$
a ring. Assume that every bounded unit over a locally finite family of points of $X$, with entries
in the Laurent polynomial ring $R[T,T^{-1}]$, is stably monomial. Then every bounded idempotent
matrix over a locally finite family of points of $X$, with entries in $R$, is conjugate by a bounded
unit to a coordinate projection after adjoining a coordinate projection over another locally finite
family in $X$. -/
theorem idempotentsStablyTrivial_of_laurentPolynomial (h : UnitsStablyMonomial X R[T;T⁻¹]) :
    IdempotentsStablyTrivial X R := by
  classical
  intro ι p e₀ hp he₀ hee₀
  -- the unit, and its stabilization
  let e := ofBounded hp he₀
  have hee : e * e = e := Matrix.LocallyFinite.toMatrix_injective ((toMatrix_mul e e).trans hee₀)
  have hA'A : laurentUnit e (-1) * laurentUnit e 1 = 1 := by
    have h1 := laurentUnit_mul hee (-1)
    rwa [neg_neg] at h1
  obtain ⟨κ, q, σ, d, hq, -, hprod⟩ := h ι p (laurentUnit e 1).toMatrix hp
    ⟨isBoundedMatrix_laurentUnit he₀ 1, _, isBoundedMatrix_laurentUnit (e := e) he₀ (-1),
      by rw [← toMatrix_mul, laurentUnit_mul hee, toMatrix_one],
      by rw [← toMatrix_mul, hA'A, toMatrix_one]⟩
  have hpq := hp.sumElim hq
  let J := ι ⊕ κ
  let pJ : J → X := Sum.elim p q
  have hêb : IsBoundedMatrix pJ pJ (Matrix.fromBlocks e₀ 0 0 1) :=
    isBoundedMatrix_fromBlocks he₀ (isBoundedMatrix_zero _ _) (isBoundedMatrix_zero _ _)
      (isBoundedMatrix_one q)
  let ê : LFMatrix J R := ofBounded hpq hêb
  have hêê : ê * ê = ê := by
    refine Matrix.LocallyFinite.toMatrix_injective ((toMatrix_mul ê ê).trans ?_)
    change bmul (Matrix.fromBlocks e₀ 0 0 1) (Matrix.fromBlocks e₀ 0 0 1) =
      Matrix.fromBlocks e₀ 0 0 1
    rw [bmul_fromBlocks (he₀.finite_row hp) finite_row_zero finite_row_zero finite_row_one]
    simp only [bmul_zero, zero_bmul, bmul_one, add_zero, zero_add, hee₀]
  have hstab : stabilize (laurentUnit e 1).toMatrix κ = (laurentUnit ê 1).toMatrix := by
    refine funext fun i => funext fun k => ?_
    rw [laurentUnit_apply]
    rcases i with i | i <;> rcases k with k | k
    · refine (laurentUnit_apply e 1 i k).trans ?_
      rw [show (if (Sum.inl i : J) = Sum.inl k then (1 : R) else 0) = if i = k then 1 else 0 from
        ite_congr (propext Sum.inl_injective.eq_iff) (fun _ => rfl) fun _ => rfl]
      rfl
    · simp [stabilize, ê, ofBounded]
    · simp [stabilize, ê, ofBounded]
    · change (1 : Matrix κ κ R[T;T⁻¹]) i k =
        .single 1 (_ - (1 : Matrix κ κ R) i k) + .single 0 ((1 : Matrix κ κ R) i k)
      rw [show (if (Sum.inr i : J) = Sum.inr k then (1 : R) else 0) = (1 : Matrix κ κ R) i k from
        ite_congr (propext Sum.inr_injective.eq_iff) (fun _ => rfl) fun _ => rfl, sub_self,
        AddMonoidAlgebra.single_zero, zero_add, Matrix.one_apply, Matrix.one_apply]
      split_ifs
      · rfl
      · exact (AddMonoidAlgebra.single_zero _).symm
  obtain ⟨W, W', hWW', hW'W, hWs, hW's, hWb, hW'b, hconj⟩ :=
    HasStripConj.of_submatrix σ (IsElementaryProduct.hasStripConj hpq hprod
      ((laurentUnit ê 1).submatrix (.refl J) σ.toEmbedding) (by rw [hstab]; rfl))
  -- the conjugate of the projection
  let F := cutIdempotent ê
  have hF : W * nonnegProj J R * W' = F := by
    have h1 : periodic (laurentUnit ê 1) * periodic (laurentUnit ê (-1)) = 1 := by
      rw [← periodic_mul, laurentUnit_mul hêê, periodic_one]
    calc W * nonnegProj J R * W' = W * nonnegProj J R * W' * (periodic (laurentUnit ê 1) *
          periodic (laurentUnit ê (-1))) := by rw [h1, mul_one]
      _ = F * (periodic (laurentUnit ê 1) * periodic (laurentUnit ê (-1))) := by
          rw [← mul_assoc, ← hconj, ← cutIdempotent_mul hêê, mul_assoc]
      _ = F := by rw [h1, mul_one]
  have hFW : W' * F * W = nonnegProj J R := by
    rw [← hF]
    calc W' * (W * nonnegProj J R * W') * W = W' * W * nonnegProj J R * (W' * W) := by
          simp only [mul_assoc]
      _ = _ := by rw [hW'W, one_mul, mul_one]
  -- the strip that contains all differences
  obtain ⟨Z₁, hZ₁, hWZ⟩ := hWs
  obtain ⟨Z₂, hZ₂, hW'Z⟩ := hW's
  let Z : Set (J × ℤ) := Z₁ ∪ Z₂ ∪ {x | x.2 = 0}
  have hZ : FiberFinite Z := by
    refine (hZ₁.union hZ₂).union fun j => ?_
    exact (finite_singleton (0 : ℤ)).subset fun a ha => ha
  let κ' := {x : J × ℤ // x ∈ Z ∧ ¬ ∃ i : ι, x = (Sum.inl i, 0)}
  let g : ι ⊕ κ' → J × ℤ := Sum.elim (fun i => (Sum.inl i, 0)) Subtype.val
  have hg : Injective g := by
    rintro (i | x) (k | y) hxy
    · exact congrArg Sum.inl (Sum.inl_injective (congrArg Prod.fst hxy))
    · exact absurd ⟨i, hxy.symm⟩ y.2.2
    · exact absurd ⟨k, hxy⟩ x.2.2
    · exact congrArg Sum.inr (Subtype.ext hxy)
  have hgZ : ∀ x, x ∈ range g ↔ x ∈ Z := by
    intro x
    constructor
    · rintro ⟨i | y, rfl⟩
      · exact Or.inr rfl
      · exact y.2.1
    · intro hx
      by_cases h1 : ∃ i : ι, x = (Sum.inl i, 0)
      · obtain ⟨i, rfl⟩ := h1
        exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr ⟨x, hx, h1⟩, rfl⟩
  have hrange : ∀ {V : LFMatrix (J × ℤ) R} {Z' : Set (J × ℤ)}, Z' ⊆ Z →
      (∀ x y, (V - 1) x y ≠ 0 → x ∈ Z' ∧ y ∈ Z') → ∀ a k, V (g a) k ≠ 0 → k ∈ range g := by
    intro V Z' hZ' hV a k hak
    by_cases hk : g a = k
    · exact ⟨a, hk⟩
    · refine (hgZ k).2 (hZ' (hV (g a) k ?_).2)
      rwa [Matrix.LocallyFinite.sub_apply, Matrix.LocallyFinite.one_apply, ite_eq_right hk,
        sub_zero]
  have hWg := hrange (Z' := Z₁) (fun x hx => Or.inl (Or.inl hx)) hWZ
  have hW'g := hrange (Z' := Z₂) (fun x hx => Or.inl (Or.inr hx)) hW'Z
  have hFval : ∀ x y, F x y = if x.2 = y.2 then if x.2 = 0 then ê x.1 y.1 else
      if 0 < x.2 then if x.1 = y.1 then 1 else 0 else 0 else 0 := fun x y =>
    (cutIdempotent_apply ê x y).trans (by
      split_ifs <;> first | rfl | simp [Matrix.LocallyFinite.one_apply, *])
  have hFg : ∀ a k, F (g a) k ≠ 0 → k ∈ range g := by
    intro a k hak
    rw [hgZ]
    rw [hFval] at hak
    by_cases h1 : (g a).2 = k.2
    · by_cases h2 : (g a).2 = 0
      · exact Or.inr (h1.symm.trans h2)
      · rw [ite_eq_left h1, ite_eq_right h2] at hak
        have h3 : g a = k := by
          refine Prod.ext ?_ h1
          by_contra h3
          exact hak (by rw [ite_eq_right h3, ite_self])
        exact h3 ▸ (hgZ _).1 (mem_range_self a)
    · exact absurd (ite_eq_right h1) hak
  -- the new family
  let q' : κ' → X := fun x => pJ x.1.1
  have hfam : Sum.elim p q' = (pJ ∘ Prod.fst) ∘ g := by
    funext x
    rcases x with i | x <;> rfl
  have hq' : LocallyFiniteFamily q' := by
    intro x r
    refine Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    refine ((hpq x r).biUnion fun j _ => (hZ j).image fun a => (j, a)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    exact mem_biUnion (show y.1.1 ∈ {i | dist (pJ i) x ≤ r} from hy) ⟨y.1.2, y.2.1, rfl⟩
  have hbd : ∀ {V : LFMatrix (J × ℤ) R}, IsBoundedOver pJ V →
      IsBoundedMatrix (Sum.elim p q') (Sum.elim p q') (V.toMatrix.submatrix g g) := by
    rintro V ⟨c, hc⟩
    rw [hfam]
    exact ⟨c, fun x y hxy => hc (g x) (g y) hxy⟩
  have hone : (1 : Matrix (J × ℤ) (J × ℤ) R).submatrix g g = 1 := Matrix.submatrix_one g hg
  refine ⟨κ', q', {x | 0 ≤ x.1.2}, {x | 0 ≤ (g x).2}, W'.toMatrix.submatrix g g,
    W.toMatrix.submatrix g g, hq', hbd hW'b, hbd hWb, ?_, ?_, ?_⟩
  · rw [bmul_submatrix_of_injective hg hW'g, ← toMatrix_mul, hW'W, toMatrix_one, hone]
    congr!
  · rw [bmul_submatrix_of_injective hg hWg, ← toMatrix_mul, hWW', toMatrix_one, hone]
    congr!
  · have h1 : Matrix.fromBlocks e₀ 0 0 (indicatorMatrix R {x : κ' | 0 ≤ x.1.2}) =
        F.toMatrix.submatrix g g := by
      refine funext fun x => funext fun y => ?_
      rw [Matrix.submatrix_apply, hFval]
      rcases x with i | x <;> rcases y with k | y
      · simp [g, ê, ofBounded]
      · by_cases h2 : (0 : ℤ) = y.1.2
        · obtain ⟨⟨j | j, a⟩, hy, hy'⟩ := y
          · exact absurd ⟨j, Prod.ext rfl h2.symm⟩ hy'
          · simp [g, ê, ofBounded]
        · simp [g, h2]
      · by_cases h2 : x.1.2 = 0
        · obtain ⟨⟨j | j, a⟩, hx, hx'⟩ := x
          · exact absurd ⟨j, Prod.ext rfl h2⟩ hx'
          · have h3 : a = 0 := h2
            subst h3
            simp [g, ê, ofBounded]
        · simp [g, h2]
      · rw [Matrix.fromBlocks_apply₂₂, indicatorMatrix_apply]
        change _ = if x.1.2 = y.1.2 then if x.1.2 = 0 then ê x.1.1 y.1.1 else if 0 < x.1.2 then
          if x.1.1 = y.1.1 then 1 else 0 else 0 else 0
        by_cases hxy : x = y
        · subst hxy
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
          by_cases h2 : x.1.2 = 0
          · obtain ⟨⟨j | j, a⟩, hx, hx'⟩ := x
            · exact absurd ⟨j, Prod.ext rfl h2⟩ hx'
            · have h3 : a = 0 := h2
              simp [ê, ofBounded, h3]
          · rw [ite_eq_right h2]
            by_cases h4 : 0 ≤ x.1.2
            · rw [ite_eq_left (show 0 < x.1.2 by omega)]
              exact ite_eq_left h4
            · rw [ite_eq_right (show ¬ 0 < x.1.2 by omega)]
              exact ite_eq_right h4
        · rw [ite_eq_right hxy]
          by_cases h2 : x.1.2 = y.1.2
          · have h3 : x.1.1 ≠ y.1.1 := fun h3 => hxy (Subtype.ext (Prod.ext h3 h2))
            rw [ite_eq_left h2, ite_eq_right h3, ite_self]
            by_cases h4 : x.1.2 = 0
            · rw [ite_eq_left h4]
              obtain ⟨⟨j | j, a⟩, hx, hx'⟩ := x
              · exact absurd ⟨j, Prod.ext rfl h4⟩ hx'
              · obtain ⟨⟨k | k, b⟩, hy, hy'⟩ := y
                · exact absurd ⟨k, Prod.ext rfl (h2.symm.trans h4)⟩ hy'
                · have h5 : j ≠ k := fun h5 => h3 (congrArg Sum.inr h5)
                  simp [ê, ofBounded, h5]
            · rw [ite_eq_right h4]
          · rw [ite_eq_right h2]
    have h2 : (nonnegProj J R).toMatrix.submatrix g g = indicatorMatrix R {x | 0 ≤ (g x).2} := by
      refine funext fun x => funext fun y => ?_
      rw [Matrix.submatrix_apply, indicatorMatrix_apply]
      refine (Matrix.LocallyFinite.diagonal_apply _ _ _).trans ?_
      simp only [hg.eq_iff]
      congr
    have h3 : ∀ a k, (W' * F) (g a) k ≠ 0 → k ∈ range g := by
      intro a k hak
      obtain ⟨z, hz, hz'⟩ := Matrix.LocallyFinite.exists_comp_term _ _ _ _ hak
      obtain ⟨b, rfl⟩ := hW'g a z hz
      exact hFg b k hz'
    rw [h1, bmul_submatrix_of_injective hg hW'g, ← toMatrix_mul,
      bmul_submatrix_of_injective hg h3, ← toMatrix_mul, hFW, h2]

end Idempotent

end MathlibExt.LinearAlgebra.BoundedMatrix
