/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Topology.MetricSpace.Basic
/-!
# Matrices of bounded propagation over a metric space

Let `X` be a pseudometric space. A family of points `p : ι → X` is locally finite if every bounded
set contains only finitely many of its members. A matrix whose rows and columns are indexed by
families of points has bounded propagation if its nonzero entries join points at bounded distance.
Over locally finite families such matrices have finite rows and columns, so they can be multiplied.
For mutually inverse bounded matrices `A` and `B` over such families, the block matrix with the rows
`(0, A)` and `(-B, 0)` is a product of bounded elementary matrices (Whitehead's lemma).
-/

@[expose] public section

open Set Function

namespace MathlibExt.LinearAlgebra.BoundedMatrix

variable {X : Type*} [PseudoMetricSpace X] {ι κ μ ν : Type*}

/-- A family $p$ of points of a pseudometric space is locally finite if every closed ball contains
$p_i$ for only finitely many indices $i$. -/
def LocallyFiniteFamily (p : ι → X) : Prop :=
  ∀ (x : X) (r : ℝ), {i | dist (p i) x ≤ r}.Finite

namespace LocallyFiniteFamily

variable {p : ι → X} {q : κ → X}

/-- The disjoint union of two locally finite families of points of a pseudometric space is locally
finite. -/
theorem sumElim (hp : LocallyFiniteFamily p) (hq : LocallyFiniteFamily q) :
    LocallyFiniteFamily (Sum.elim p q) := by
  intro x r
  refine (((hp x r).image Sum.inl).union ((hq x r).image Sum.inr)).subset ?_
  rintro (i | k) h
  · exact Or.inl ⟨i, h, rfl⟩
  · exact Or.inr ⟨k, h, rfl⟩

/-- Let $p$ be a locally finite family of points of a pseudometric space and $e$ an injective map
from a type to its index set. Then the family $p\circ e$ is locally finite. -/
theorem comp_injective (hp : LocallyFiniteFamily p) {e : κ → ι} (he : Injective e) :
    LocallyFiniteFamily (p ∘ e) := fun x r => (hp x r).preimage he.injOn

end LocallyFiniteFamily

variable {R : Type*} [Semiring R]

/-- A matrix $A$, with rows and columns indexed by two families $p$ and $q$ of points of a
pseudometric space, has propagation at most $d$ if the distance of $p_i$ and $q_k$ is at most $d$
whenever $A_{ik}\ne0$. -/
def HasPropagation (p : ι → X) (q : κ → X) (d : ℝ) (A : Matrix ι κ R) : Prop :=
  ∀ i k, A i k ≠ 0 → dist (p i) (q k) ≤ d

/-- A matrix with rows and columns indexed by two families of points of a pseudometric space is
bounded if it has propagation at most $d$ for some real number $d$. -/
def IsBoundedMatrix (p : ι → X) (q : κ → X) (A : Matrix ι κ R) : Prop :=
  ∃ d : ℝ, HasPropagation p q d A

/-- The product of two matrices over a semiring with arbitrary index sets has entries
$\sum_k A_{ik} B_{km}$, where a sum with infinitely many nonzero terms counts as zero. -/
noncomputable def bmul (A : Matrix ι κ R) (B : Matrix κ μ R) : Matrix ι μ R :=
  fun i m => ∑ᶠ k, A i k * B k m

section Mul

variable {p : ι → X} {q : κ → X} {r : μ → X} {s : ν → X} {A : Matrix ι κ R} {B : Matrix κ μ R}
  {C : Matrix μ ν R}

/-- A matrix with propagation at most $d$ has propagation at most $d'$ for every $d'\ge d$. -/
theorem HasPropagation.mono {d d' : ℝ} (h : HasPropagation p q d A) (hd : d ≤ d') :
    HasPropagation p q d' A := fun i k hik => (h i k hik).trans hd

/-- If the columns of a bounded matrix are indexed by a locally finite family, then each row has
only finitely many nonzero entries. -/
theorem IsBoundedMatrix.finite_row (hA : IsBoundedMatrix p q A) (hq : LocallyFiniteFamily q)
    (i : ι) : {k | A i k ≠ 0}.Finite := by
  obtain ⟨d, hd⟩ := hA
  refine (hq (p i) d).subset fun k hk => ?_
  rw [mem_ofPred_eq, dist_comm]
  exact hd i k hk

/-- If the rows of a bounded matrix are indexed by a locally finite family, then each column has
only finitely many nonzero entries. -/
theorem IsBoundedMatrix.finite_col (hA : IsBoundedMatrix p q A) (hp : LocallyFiniteFamily p)
    (k : κ) : {i | A i k ≠ 0}.Finite := by
  obtain ⟨d, hd⟩ := hA
  exact (hp (q k) d).subset fun i hi => hd i k hi

private theorem HasPropagation.bmul {d d' : ℝ} (hA : HasPropagation p q d A)
    (hB : HasPropagation q r d' B) :
    HasPropagation p r (d + d') (bmul A B) := by
  intro i m him
  obtain ⟨k, hk⟩ : ∃ k, A i k * B k m ≠ 0 := by
    by_contra! h
    exact him (by simp only [BoundedMatrix.bmul, h, finsum_zero])
  exact (dist_triangle _ (q k) _).trans (add_le_add (hA i k (left_ne_zero_of_mul hk))
    (hB k m (right_ne_zero_of_mul hk)))

/-- Let $A$ be a bounded matrix with rows and columns indexed by families $p$ and $q$ of points of a
pseudometric space, and $B$ a bounded matrix with rows and columns indexed by $q$ and $r$. Then the
product $AB$ (`bmul`) is bounded. -/
theorem IsBoundedMatrix.bmul (hA : IsBoundedMatrix p q A) (hB : IsBoundedMatrix q r B) :
    IsBoundedMatrix p r (bmul A B) := by
  obtain ⟨d, hd⟩ := hA
  obtain ⟨d', hd'⟩ := hB
  exact ⟨d + d', hd.bmul hd'⟩

/-- The sum of two bounded matrices with rows and columns indexed by the same two families of points
is bounded. -/
theorem IsBoundedMatrix.add {A' : Matrix ι κ R} (hA : IsBoundedMatrix p q A)
    (hA' : IsBoundedMatrix p q A') : IsBoundedMatrix p q (A + A') := by
  obtain ⟨d, hd⟩ := hA
  obtain ⟨d', hd'⟩ := hA'
  refine ⟨max d d', fun i k hik => ?_⟩
  by_cases h : A i k = 0
  · have h' : A' i k ≠ 0 := fun h' => hik (by rw [Matrix.add_apply, h, h', add_zero])
    exact (hd' i k h').trans (le_max_right _ _)
  · exact (hd i k h).trans (le_max_left _ _)

-- Multiplication of matrices with finite rows is associative.
private theorem bmul_assoc_of_finite_row {A : Matrix ι κ R} {B : Matrix κ μ R} {C : Matrix μ ν R}
    (hA : ∀ i, {k | A i k ≠ 0}.Finite) (hB : ∀ k, {m | B k m ≠ 0}.Finite) :
    bmul (bmul A B) C = bmul A (bmul B C) := by
  classical
  ext i l
  let S := (hA i).toFinset
  have hS (N : Matrix κ μ R) (j : μ) : bmul A N i j = ∑ k ∈ S, A i k * N k j :=
    finsum_eq_sum_of_support_subset _ fun k hk => (hA i).mem_toFinset.2 (left_ne_zero_of_mul hk)
  calc bmul (bmul A B) C i l = ∑ᶠ m, ∑ k ∈ S, A i k * (B k m * C m l) := by
        refine finsum_congr fun m => ?_
        rw [hS, Finset.sum_mul]
        simp only [mul_assoc]
    _ = ∑ k ∈ S, ∑ᶠ m, A i k * (B k m * C m l) :=
        finsum_sum_comm S _ fun k _ => (hB k).subset fun m hm =>
          left_ne_zero_of_mul (right_ne_zero_of_mul hm)
    _ = bmul A (bmul B C) i l := by
        refine Eq.trans ?_ (finsum_eq_sum_of_support_subset _ (s := S) fun k hk =>
          (hA i).mem_toFinset.2 (left_ne_zero_of_mul hk)).symm
        exact Finset.sum_congr rfl fun k _ =>
          (mul_finsum' _ _ ((hB k).subset fun m hm => left_ne_zero_of_mul hm)).symm

/-- Let $p$, $q$ and $r$ be families of points of a pseudometric space, $q$ and $r$ locally finite.
Let $A$ and $B$ be bounded matrices over a semiring, $A$ with rows indexed by $p$ and columns by
$q$, and $B$ with rows indexed by $q$ and columns by $r$. Then $(AB)C=A(BC)$ for the product `bmul`
and every matrix $C$ with rows indexed by $r$. -/
theorem bmul_assoc (hA : IsBoundedMatrix p q A) (hB : IsBoundedMatrix q r B)
    (hq : LocallyFiniteFamily q) (hr : LocallyFiniteFamily r) :
    bmul (bmul A B) C = bmul A (bmul B C) :=
  bmul_assoc_of_finite_row (hA.finite_row hq) (hB.finite_row hr)

/-- For the product `bmul`, every matrix $A$ satisfies $A\cdot1=A$. -/
theorem bmul_one [DecidableEq κ] (A : Matrix ι κ R) : bmul A 1 = A := by
  ext i k
  rw [bmul, finsum_eq_single _ k fun l hl => by rw [Matrix.one_apply_ne hl, mul_zero],
    Matrix.one_apply_eq, mul_one]

/-- For the product `bmul`, every matrix $A$ satisfies $1\cdot A=A$. -/
theorem one_bmul [DecidableEq ι] (A : Matrix ι κ R) : bmul 1 A = A := by
  ext i k
  rw [bmul, finsum_eq_single _ i fun l hl => by rw [Matrix.one_apply_ne hl.symm, zero_mul],
    Matrix.one_apply_eq, one_mul]

/-- The identity matrix, with rows and columns indexed by any family of points of a pseudometric
space, is bounded. -/
theorem isBoundedMatrix_one [DecidableEq ι] (p : ι → X) :
    IsBoundedMatrix p p (1 : Matrix ι ι R) := by
  refine ⟨0, fun i k hik => ?_⟩
  by_cases h : i = k
  · rw [h, dist_self]
  · exact absurd (Matrix.one_apply_ne h) hik

end Mul

/-- A square matrix, with rows and columns indexed by a family of points of a pseudometric space, is
a bounded unit if it is bounded and has a bounded two-sided inverse. -/
def IsBoundedUnit [DecidableEq ι] (p : ι → X) (A : Matrix ι ι R) : Prop :=
  IsBoundedMatrix p p A ∧ ∃ B, IsBoundedMatrix p p B ∧ bmul A B = 1 ∧ bmul B A = 1

/-- A square matrix $A$, with rows and columns indexed by a family of points of a pseudometric
space, is bounded elementary if it is bounded and, for some set $S$ of indices, every nonzero entry
of $A-1$ has its row index in $S$ and its column index outside $S$. -/
def IsBoundedElementary {R : Type*} [Ring R] [DecidableEq ι] (p : ι → X) (A : Matrix ι ι R) :
    Prop :=
  IsBoundedMatrix p p A ∧ ∃ S : Set ι, ∀ i k, (A - 1) i k ≠ 0 → i ∈ S ∧ k ∉ S

/-- A square matrix over a family of points of a pseudometric space is an elementary product if it
is a finite right-associated `bmul` product of bounded elementary matrices, with the identity matrix
as the empty product. -/
inductive IsElementaryProduct {R : Type*} [Ring R] [DecidableEq ι] (p : ι → X) :
    Matrix ι ι R → Prop
  | one : IsElementaryProduct p 1
  | mul {A B : Matrix ι ι R} : IsBoundedElementary p A → IsElementaryProduct p B →
      IsElementaryProduct p (bmul A B)

/-- The block matrix with diagonal blocks $A$ and an identity matrix, and with zero blocks off the
diagonal. -/
def stabilize (A : Matrix ι ι R) (κ : Type*) [DecidableEq κ] :
    Matrix (ι ⊕ κ) (ι ⊕ κ) R := Matrix.fromBlocks A 0 0 1

section Blocks

variable {p : ι → X} {q : κ → X} {r : μ → X} {s : ν → X}

/-- The zero matrix, with rows and columns indexed by any two families of points of a pseudometric
space, is bounded. -/
theorem isBoundedMatrix_zero (p : ι → X) (q : κ → X) : IsBoundedMatrix p q (0 : Matrix ι κ R) :=
  ⟨0, fun _ _ h => absurd rfl h⟩

/-- A block matrix with two rows and two columns of bounded blocks is bounded, its rows and columns
being indexed by the disjoint unions of the families of the blocks. -/
theorem isBoundedMatrix_fromBlocks {A : Matrix ι μ R} {B : Matrix ι ν R} {C : Matrix κ μ R}
    {D : Matrix κ ν R} (hA : IsBoundedMatrix p r A) (hB : IsBoundedMatrix p s B)
    (hC : IsBoundedMatrix q r C) (hD : IsBoundedMatrix q s D) :
    IsBoundedMatrix (Sum.elim p q) (Sum.elim r s) (Matrix.fromBlocks A B C D) := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨c, hc⟩ := hC
  obtain ⟨d, hd⟩ := hD
  refine ⟨max (max a b) (max c d), ?_⟩
  rintro (i | k) (m | l) h
  · exact (ha i m h).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hb i l h).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (hc k m h).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hd k l h).trans ((le_max_right _ _).trans (le_max_right _ _))

-- Products of block matrices with finite rows.
theorem Internal.bmul_fromBlocks {ι' κ' : Type*} {A : Matrix ι κ R} {B : Matrix ι μ R}
    {C : Matrix ν κ R} {D : Matrix ν μ R} {A' : Matrix κ ι' R} {B' : Matrix κ κ' R}
    {C' : Matrix μ ι' R} {D' : Matrix μ κ' R} (hA : ∀ i, {k | A i k ≠ 0}.Finite)
    (hB : ∀ i, {k | B i k ≠ 0}.Finite) (hC : ∀ i, {k | C i k ≠ 0}.Finite)
    (hD : ∀ i, {k | D i k ≠ 0}.Finite) :
    bmul (Matrix.fromBlocks A B C D) (Matrix.fromBlocks A' B' C' D') =
      Matrix.fromBlocks (bmul A A' + bmul B C') (bmul A B' + bmul B D')
        (bmul C A' + bmul D C') (bmul C B' + bmul D D') := by
  classical
  -- a finite sum over a disjoint union splits
  have key : ∀ (f : κ ⊕ μ → R) (S : Finset κ) (T : Finset μ), (∀ k, f (Sum.inl k) ≠ 0 → k ∈ S) →
      (∀ m, f (Sum.inr m) ≠ 0 → m ∈ T) →
      ∑ᶠ x, f x = (∑ᶠ k, f (Sum.inl k)) + ∑ᶠ m, f (Sum.inr m) := by
    intro f S T hS hT
    rw [finsum_eq_sum_of_support_subset (s := S.disjSum T) f, Finset.sum_disjSum,
      finsum_eq_sum_of_support_subset (s := S) (fun k => f (Sum.inl k)) fun k hk => hS k hk,
      finsum_eq_sum_of_support_subset (s := T) (fun m => f (Sum.inr m)) fun m hm => hT m hm]
    rintro (k | m) h
    · exact Finset.mem_coe.2 (Finset.inl_mem_disjSum.2 (hS k h))
    · exact Finset.mem_coe.2 (Finset.inr_mem_disjSum.2 (hT m h))
  ext (i | i) (j | j)
  · exact key _ (hA i).toFinset (hB i).toFinset
      (fun k hk => (hA i).mem_toFinset.2 (left_ne_zero_of_mul hk))
      fun m hm => (hB i).mem_toFinset.2 (left_ne_zero_of_mul hm)
  · exact key _ (hA i).toFinset (hB i).toFinset
      (fun k hk => (hA i).mem_toFinset.2 (left_ne_zero_of_mul hk))
      fun m hm => (hB i).mem_toFinset.2 (left_ne_zero_of_mul hm)
  · exact key _ (hC i).toFinset (hD i).toFinset
      (fun k hk => (hC i).mem_toFinset.2 (left_ne_zero_of_mul hk))
      fun m hm => (hD i).mem_toFinset.2 (left_ne_zero_of_mul hm)
  · exact key _ (hC i).toFinset (hD i).toFinset
      (fun k hk => (hC i).mem_toFinset.2 (left_ne_zero_of_mul hk))
      fun m hm => (hD i).mem_toFinset.2 (left_ne_zero_of_mul hm)

end Blocks

section Whitehead

variable {R : Type*} [Ring R] {p : ι → X} {q : κ → X}

-- The product with the zero matrix on the right is zero.
theorem Internal.bmul_zero (A : Matrix ι κ R) : bmul A (0 : Matrix κ μ R) = 0 := by
  ext i m
  simp [bmul]

-- The product with the zero matrix on the left is zero.
theorem Internal.zero_bmul (B : Matrix κ μ R) : bmul (0 : Matrix ι κ R) B = 0 := by
  ext i m
  simp [bmul]

-- The product is compatible with the negative of the second factor.
theorem Internal.bmul_neg (A : Matrix ι κ R) (B : Matrix κ μ R) : bmul A (-B) = -bmul A B := by
  ext i m
  simp only [bmul, Matrix.neg_apply, mul_neg]
  exact finsum_neg_distrib _

-- The product is compatible with the negative of the first factor.
theorem Internal.neg_bmul (A : Matrix ι κ R) (B : Matrix κ μ R) : bmul (-A) B = -bmul A B := by
  ext i m
  simp only [bmul, Matrix.neg_apply, neg_mul]
  exact finsum_neg_distrib _

/-- The negative of a bounded matrix is bounded. -/
theorem IsBoundedMatrix.neg {A : Matrix ι κ R} (hA : IsBoundedMatrix p q A) :
    IsBoundedMatrix p q (-A) := by
  obtain ⟨d, hd⟩ := hA
  exact ⟨d, fun i k h => hd i k fun h' => h (by rw [Matrix.neg_apply, h', neg_zero])⟩

/-- A finite product of bounded elementary matrices is bounded. -/
theorem IsElementaryProduct.isBoundedMatrix [DecidableEq ι] {A : Matrix ι ι R}
    (h : IsElementaryProduct p A) : IsBoundedMatrix p p A := by
  induction h with
  | one => exact isBoundedMatrix_one p
  | mul hA _ ih => exact hA.1.bmul ih

private theorem IsBoundedElementary.isElementaryProduct [DecidableEq ι] {A : Matrix ι ι R}
    (h : IsBoundedElementary p A) : IsElementaryProduct p A := by
  have h1 := IsElementaryProduct.mul h .one
  rwa [bmul_one] at h1

/-- Over a locally finite family of points of a pseudometric space, the product of two finite
products of bounded elementary matrices is again a finite product of bounded elementary matrices. -/
theorem IsElementaryProduct.bmul [DecidableEq ι] (hp : LocallyFiniteFamily p) {A B : Matrix ι ι R}
    (hA : IsElementaryProduct p A) (hB : IsElementaryProduct p B) :
    IsElementaryProduct p (bmul A B) := by
  induction hA with
  | one => rwa [one_bmul]
  | mul hA hA' ih =>
    rw [bmul_assoc hA.1 hA'.isBoundedMatrix hp hp]
    exact .mul hA ih

variable [DecidableEq ι] [DecidableEq κ]

private theorem isBoundedElementary_upper {N : Matrix ι κ R} (hN : IsBoundedMatrix p q N) :
    IsBoundedElementary (Sum.elim p q) (Matrix.fromBlocks 1 N 0 1) := by
  refine ⟨isBoundedMatrix_fromBlocks (isBoundedMatrix_one p) hN (isBoundedMatrix_zero _ _)
    (isBoundedMatrix_one q), range Sum.inl, ?_⟩
  rintro (i | i) (k | k) h
  · exact absurd (by simp [Matrix.one_apply]) h
  · exact ⟨mem_range_self i, by simp⟩
  · exact absurd (by simp) h
  · exact absurd (by simp [Matrix.one_apply]) h

private theorem isBoundedElementary_lower {N : Matrix κ ι R} (hN : IsBoundedMatrix q p N) :
    IsBoundedElementary (Sum.elim p q) (Matrix.fromBlocks 1 0 N 1) := by
  refine ⟨isBoundedMatrix_fromBlocks (isBoundedMatrix_one p) (isBoundedMatrix_zero _ _) hN
    (isBoundedMatrix_one q), range Sum.inr, ?_⟩
  rintro (i | i) (k | k) h
  · exact absurd (by simp [Matrix.one_apply]) h
  · exact absurd (by simp) h
  · exact ⟨mem_range_self i, by simp⟩
  · exact absurd (by simp [Matrix.one_apply]) h

omit [DecidableEq κ] in
-- The rows of the identity matrix have finite support.
theorem Internal.finite_row_one (i : ι) : {k | (1 : Matrix ι ι R) i k ≠ 0}.Finite :=
  (finite_singleton i).subset fun k hk => by
    by_contra h
    exact hk (Matrix.one_apply_ne fun h' => h h'.symm)

omit [DecidableEq ι] [DecidableEq κ] in
-- The rows of the zero matrix have finite support.
theorem Internal.finite_row_zero (i : ι) : {k | (0 : Matrix ι κ R) i k ≠ 0}.Finite := by simp

/-- **Whitehead's lemma for bounded matrices.** Let $p$ and $q$ be locally finite families of points
of a pseudometric space, and let $A$ and $B$ be bounded matrices over a ring, $A$ with rows indexed
by $p$ and columns by $q$, and $B$ with rows indexed by $q$ and columns by $p$, such that $AB=1$ and
$BA=1$. Then the block matrix with the rows $(0,A)$ and $(-B,0)$ is a finite product of bounded
elementary matrices. -/
theorem isElementaryProduct_fromBlocks_inverse {A : Matrix ι κ R} {B : Matrix κ ι R}
    (hp : LocallyFiniteFamily p) (hq : LocallyFiniteFamily q) (hA : IsBoundedMatrix p q A)
    (hB : IsBoundedMatrix q p B) (hAB : bmul A B = 1) (hBA : bmul B A = 1) :
    IsElementaryProduct (Sum.elim p q) (Matrix.fromBlocks 0 A (-B) 0) := by
  have h1 : bmul (Matrix.fromBlocks (1 : Matrix ι ι R) 0 (-B) (1 : Matrix κ κ R))
      (Matrix.fromBlocks (1 : Matrix ι ι R) A 0 (1 : Matrix κ κ R)) =
      Matrix.fromBlocks 1 A (-B) 0 := by
    rw [Internal.bmul_fromBlocks Internal.finite_row_one Internal.finite_row_zero
      (hB.neg.finite_row hp) Internal.finite_row_one]
    simp [bmul_one, one_bmul, Internal.bmul_zero, Internal.neg_bmul, hBA]
  have h2 := IsElementaryProduct.mul (isBoundedElementary_upper hA)
    (.mul (isBoundedElementary_lower hB.neg) (isBoundedElementary_upper hA).isElementaryProduct)
  rw [h1, Internal.bmul_fromBlocks Internal.finite_row_one (hA.finite_row hq)
    Internal.finite_row_zero Internal.finite_row_one] at h2
  simpa [bmul_one, one_bmul, Internal.bmul_zero, Internal.zero_bmul, Internal.bmul_neg, hAB]
    using h2

end Whitehead

end MathlibExt.LinearAlgebra.BoundedMatrix
