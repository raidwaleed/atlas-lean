/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.BoundedMatrix.Basic
/-!
# Stably elementary bounded matrices

A matrix is stably elementary if adding an identity block over a locally finite family makes it a
finite product of bounded elementary matrices. Over locally finite families this property is closed
under products and block sums. Reindexing along bijections of bounded displacement preserves it.
By an Eilenberg swindle, a matrix with a two-sided inverse is stably elementary if the points of its
family can be moved to infinity in steps of length at most one, such that all positions together
form a locally finite family and both matrices keep one propagation bound at every step.
-/

@[expose] public section

open Set Function

namespace MathlibExt.LinearAlgebra.BoundedMatrix

open Internal

variable {X : Type*} [PseudoMetricSpace X] {R : Type*} [Ring R]

section Reindex

variable {ι κ μ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] {p : ι → X} {q : κ → X}

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] in
-- The product of two matrices with reindexed rows and columns.
theorem Internal.bmul_submatrix {ι' κ' μ' : Type*} (A : Matrix ι κ R) (B : Matrix κ μ R)
    (f : ι' → ι) (e : κ' ≃ κ) (g : μ' → μ) :
    bmul (A.submatrix f e) (B.submatrix e g) = (bmul A B).submatrix f g := by
  ext i m
  exact finsum_comp_equiv e (f := fun k => A (f i) k * B k (g m))

/-- Let $A$ be a finite product of bounded elementary matrices over the family $p$ of points of a
pseudometric space. Let $q$ be a second family and $e$ a bijection from its index set to that of $p$
such that the distance of $p_{e(k)}$ and $q_k$ is at most $d$ for every $k$. Then the matrix with
the entries $A_{e(k)e(l)}$ is a finite product of bounded elementary matrices over $q$. -/
theorem IsElementaryProduct.submatrix {A : Matrix ι ι R} (h : IsElementaryProduct p A) (e : κ ≃ ι)
    {d : ℝ} (he : ∀ k, dist (p (e k)) (q k) ≤ d) :
    IsElementaryProduct q (A.submatrix e e) := by
  induction h with
  | one =>
    rw [Matrix.submatrix_one_equiv]
    exact .one
  | @mul A B hA hB ih =>
    rw [← bmul_submatrix A B e e e]
    refine .mul ?_ ih
    obtain ⟨⟨a, ha⟩, S, hS⟩ := hA
    refine ⟨⟨d + a + d, fun i k hik => ?_⟩, e ⁻¹' S, fun i k hik => ?_⟩
    · have h1 := ha (e i) (e k) hik
      have h2 := he i
      have h3 := he k
      calc dist (q i) (q k) ≤ dist (q i) (p (e i)) + dist (p (e i)) (p (e k)) +
            dist (p (e k)) (q k) := dist_triangle4 _ _ _ _
        _ ≤ d + a + d := add_le_add (add_le_add (by rwa [dist_comm]) h1) h3
    · refine hS (e i) (e k) ?_
      rw [Matrix.sub_apply] at hik ⊢
      rw [Matrix.submatrix_apply, Matrix.one_apply] at hik
      rw [Matrix.one_apply]
      simpa [e.injective.eq_iff] using hik

-- Elementary products remain so after adding an identity block.
private theorem IsElementaryProduct.stabilize (hp : LocallyFiniteFamily p) {A : Matrix ι ι R}
    (h : IsElementaryProduct p A) (q : κ → X) :
    IsElementaryProduct (Sum.elim p q) (stabilize A κ) := by
  induction h with
  | one =>
    unfold BoundedMatrix.stabilize
    rw [Matrix.fromBlocks_one]
    exact .one
  | @mul A B hA hB ih =>
    have h1 : BoundedMatrix.stabilize (BoundedMatrix.bmul A B) κ =
        BoundedMatrix.bmul (BoundedMatrix.stabilize A κ) (BoundedMatrix.stabilize B κ) := by
      unfold BoundedMatrix.stabilize
      rw [bmul_fromBlocks (hA.1.finite_row hp) finite_row_zero finite_row_zero finite_row_one]
      simp [bmul_zero, zero_bmul, bmul_one]
    rw [h1]
    refine .mul ⟨isBoundedMatrix_fromBlocks hA.1 (isBoundedMatrix_zero _ _)
      (isBoundedMatrix_zero _ _) (isBoundedMatrix_one q), ?_⟩ ih
    obtain ⟨-, S, hS⟩ := hA
    refine ⟨Sum.inl '' S, ?_⟩
    unfold BoundedMatrix.stabilize
    rw [← Matrix.fromBlocks_one]
    rintro (i | i) (k | k) hik
    · obtain ⟨h2, h3⟩ := hS i k hik
      exact ⟨⟨i, h2, rfl⟩, by simpa using h3⟩
    · exact absurd (by simp) hik
    · exact absurd (by simp) hik
    · exact absurd (by simp [Matrix.one_apply]) hik

end Reindex

/-- A square matrix $A$ over a family of points of a pseudometric space is stably elementary if, for
some locally finite family $q$, the block sum of $A$ and the identity matrix over $q$ is a finite
product of bounded elementary matrices. -/
def IsStablyElementary {ι : Type} [DecidableEq ι] (p : ι → X) (A : Matrix ι ι R) : Prop :=
  open Classical in
  ∃ (κ : Type) (q : κ → X), LocallyFiniteFamily q ∧
    IsElementaryProduct (Sum.elim p q) (stabilize A κ)

namespace IsStablyElementary

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {p : ι → X} {q : κ → X}

/-- Over any family of points of a pseudometric space, a finite product of bounded elementary
matrices is stably elementary. -/
theorem of_isElementaryProduct {A : Matrix ι ι R} (h : IsElementaryProduct p A) :
    IsStablyElementary p A := by
  classical
  refine ⟨Empty, fun x => x.elim, fun _ _ => toFinite _, ?_⟩
  convert h.submatrix (q := Sum.elim p fun x : Empty => x.elim) (Equiv.sumEmpty ι Empty) (d := 0)
    (by rintro (i | i); exacts [(dist_self _).le, i.elim]) using 1
  ext (i | i) (k | k) <;> first | rfl | exact i.elim | exact k.elim

/-- A stably elementary matrix is bounded. -/
theorem isBoundedMatrix {A : Matrix ι ι R} (h : IsStablyElementary p A) :
    IsBoundedMatrix p p A := by
  classical
  obtain ⟨κ, q, -, h⟩ := h
  obtain ⟨d, hd⟩ := h.isBoundedMatrix
  exact ⟨d, fun i k hik => hd (Sum.inl i) (Sum.inl k) hik⟩

-- A stably elementary matrix is a product of elementary ones after adding any larger identity
-- block.
private theorem exists_forall {A : Matrix ι ι R} (hp : LocallyFiniteFamily p)
    (h : IsStablyElementary p A) : open Classical in
    ∃ (κ : Type) (q : κ → X), LocallyFiniteFamily q ∧ ∀ (μ : Type) (r : μ → X),
      IsElementaryProduct (Sum.elim p (Sum.elim q r)) (stabilize A (κ ⊕ μ)) := by
  classical
  obtain ⟨κ, q, hq, hA⟩ := h
  refine ⟨κ, q, hq, fun μ r => ?_⟩
  have h1 := (hA.stabilize (hp.sumElim hq) r).submatrix (q := Sum.elim p (Sum.elim q r))
    (Equiv.sumAssoc ι κ μ).symm (d := 0) (by rintro (i | k | m) <;> simp)
  convert h1 using 1
  ext (i | k | m) (i' | k' | m') <;> simp [BoundedMatrix.stabilize, Matrix.one_apply]

/-- Over a locally finite family of points of a pseudometric space, the product of two stably
elementary matrices is stably elementary. -/
theorem bmul (hp : LocallyFiniteFamily p) {A B : Matrix ι ι R} (hA : IsStablyElementary p A)
    (hB : IsStablyElementary p B) : IsStablyElementary p (bmul A B) := by
  classical
  obtain ⟨κ, q, hq, h1⟩ := hA.exists_forall hp
  obtain ⟨μ, r, hr, h2⟩ := hB.exists_forall hp
  have h3 := h1 μ r
  have h4 := (h2 κ q).submatrix (q := Sum.elim p (Sum.elim q r))
    ((Equiv.refl ι).sumCongr (Equiv.sumComm κ μ)) (d := 0) (by rintro (i | k | m) <;> simp)
  refine ⟨κ ⊕ μ, Sum.elim q r, hq.sumElim hr, ?_⟩
  have h5 := h3.bmul (hp.sumElim (hq.sumElim hr)) h4
  convert h5 using 1
  have h6 : (BoundedMatrix.stabilize B (μ ⊕ κ)).submatrix
      ((Equiv.refl ι).sumCongr (Equiv.sumComm κ μ))
      ((Equiv.refl ι).sumCongr (Equiv.sumComm κ μ)) = BoundedMatrix.stabilize B (κ ⊕ μ) := by
    ext (i | k | m) (i' | k' | m') <;> simp [BoundedMatrix.stabilize, Matrix.one_apply]
  rw [h6]
  unfold BoundedMatrix.stabilize
  rw [bmul_fromBlocks (hA.isBoundedMatrix.finite_row hp) finite_row_zero finite_row_zero
    finite_row_one]
  simp only [bmul_zero, zero_bmul, bmul_one, add_zero, zero_add]
  congr!

/-- Let $A$ be a stably elementary matrix over the family $p$ of points of a pseudometric space. Let
$q$ be a second family and $e$ a bijection from its index set to that of $p$ such that the distance
of $p_{e(k)}$ and $q_k$ is at most $d$ for every $k$. Then the matrix with the entries
$A_{e(k)e(l)}$ is stably elementary over $q$. -/
theorem submatrix {A : Matrix ι ι R} (h : IsStablyElementary p A) (e : κ ≃ ι) {d : ℝ}
    (he : ∀ k, dist (p (e k)) (q k) ≤ d) : IsStablyElementary q (A.submatrix e e) := by
  classical
  obtain ⟨μ, r, hr, h1⟩ := h
  refine ⟨μ, r, hr, ?_⟩
  have h2 := h1.submatrix (q := Sum.elim q r) (e.sumCongr (Equiv.refl μ)) (d := max d 0) (by
    rintro (k | m)
    · exact (he k).trans (le_max_left _ _)
    · simp)
  convert h2 using 1
  ext (i | m) (i' | m') <;> simp [BoundedMatrix.stabilize, Matrix.one_apply]

-- A matrix is stably elementary if it is so after adding an identity block.
private theorem of_stabilize {A : Matrix ι ι R} {q : κ → X} (hq : LocallyFiniteFamily q)
    (h : IsStablyElementary (Sum.elim p q) (BoundedMatrix.stabilize A κ)) :
    IsStablyElementary p A := by
  classical
  obtain ⟨μ, r, hr, h1⟩ := h
  refine ⟨κ ⊕ μ, Sum.elim q r, hq.sumElim hr, ?_⟩
  have h2 := h1.submatrix (q := Sum.elim p (Sum.elim q r)) (Equiv.sumAssoc ι κ μ).symm (d := 0)
    (by rintro (i | k | m) <;> simp)
  convert h2 using 1
  ext (i | k | m) (i' | k' | m') <;> simp [BoundedMatrix.stabilize, Matrix.one_apply]

/-- Let $A$ be a stably elementary matrix over a locally finite family of points of a pseudometric
space, and let $q$ be any family of points. Then the block sum of $A$ and the identity matrix over
$q$ is stably elementary. -/
theorem stabilize {A : Matrix ι ι R} (hp : LocallyFiniteFamily p) (h : IsStablyElementary p A)
    (q : κ → X) : IsStablyElementary (Sum.elim p q) (BoundedMatrix.stabilize A κ) := by
  classical
  obtain ⟨μ, r, hr, h1⟩ := h.exists_forall hp
  refine ⟨μ, r, hr, ?_⟩
  have h1' : IsElementaryProduct (Sum.elim p (Sum.elim r q))
      (BoundedMatrix.stabilize A (μ ⊕ κ)) := by
    convert h1 κ q
  have h2 := h1'.submatrix (q := Sum.elim (Sum.elim p q) r)
    ((Equiv.sumAssoc ι κ μ).trans ((Equiv.refl ι).sumCongr (Equiv.sumComm κ μ))) (d := 0)
    (by rintro ((i | k) | m) <;> simp)
  convert h2 using 1
  ext ((i | k) | m) ((i' | k') | m') <;> simp [BoundedMatrix.stabilize, Matrix.one_apply]

-- Block sums with an identity block on the left.
private theorem fromBlocks_one_left (hp : LocallyFiniteFamily p) {A : Matrix ι ι R}
    (hA : IsStablyElementary p A) (q : κ → X) :
    IsStablyElementary (Sum.elim q p) (Matrix.fromBlocks (1 : Matrix κ κ R) 0 0 A) := by
  have h2 := (hA.stabilize hp q).submatrix (q := Sum.elim q p) (Equiv.sumComm κ ι) (d := 0)
    (by rintro (k | i) <;> simp)
  convert h2 using 1
  ext (k | i) (k' | i') <;> simp [BoundedMatrix.stabilize, Matrix.one_apply]

/-- The block sum of two stably elementary matrices over locally finite families of points of a
pseudometric space is stably elementary. -/
theorem fromBlocks (hp : LocallyFiniteFamily p) (hq : LocallyFiniteFamily q) {A : Matrix ι ι R}
    {B : Matrix κ κ R} (hA : IsStablyElementary p A) (hB : IsStablyElementary q B) :
    IsStablyElementary (Sum.elim p q) (Matrix.fromBlocks A 0 0 B) := by
  have h1 := (hA.stabilize hp q).bmul (hp.sumElim hq) (hB.fromBlocks_one_left hq p)
  convert h1 using 1
  unfold BoundedMatrix.stabilize
  rw [bmul_fromBlocks (hA.isBoundedMatrix.finite_row hp) finite_row_zero finite_row_zero
    finite_row_one]
  simp [bmul_zero, zero_bmul, bmul_one, one_bmul]

-- The block sum of a bounded matrix and its inverse is stably elementary.
private theorem fromBlocks_inverse (hp : LocallyFiniteFamily p) {A B : Matrix ι ι R}
    (hA : IsBoundedMatrix p p A) (hB : IsBoundedMatrix p p B) (hAB : BoundedMatrix.bmul A B = 1)
    (hBA : BoundedMatrix.bmul B A = 1) :
    IsElementaryProduct (Sum.elim p p) (Matrix.fromBlocks A 0 0 B) := by
  have h1 := isElementaryProduct_fromBlocks_inverse hp hp hA hB hAB hBA
  have h2 := isElementaryProduct_fromBlocks_inverse (R := R) hp hp (isBoundedMatrix_one p).neg
    (isBoundedMatrix_one p).neg
    (by rw [neg_bmul, bmul_neg, neg_neg, bmul_one]) (by rw [neg_bmul, bmul_neg, neg_neg, bmul_one])
  have h3 := h1.bmul (hp.sumElim hp) h2
  convert h3 using 1
  rw [bmul_fromBlocks finite_row_zero (hA.finite_row hp) (hB.neg.finite_row hp) finite_row_zero]
  simp [bmul_zero, bmul_one, bmul_neg]

end IsStablyElementary

section Swindle

open Matrix (blockDiagonal blockDiagonal_one blockDiagonal_apply)

variable {ι : Type} [DecidableEq ι]

-- An entry of a product can be summed along any injection whose range contains the support of the
-- corresponding row of the left factor.
theorem Internal.bmul_apply_of_injective {α ι κ μ : Type*} {A : Matrix ι κ R} {B : Matrix κ μ R}
    {g : α → κ} (hg : Injective g) {i : ι} (h : ∀ k, A i k ≠ 0 → k ∈ range g) (m : μ) :
    bmul A B i m = ∑ᶠ a, A i (g a) * B (g a) m := by
  rw [← finsum_mem_range (f := fun k => A i k * B k m) hg, finsum_mem_def,
    indicator_eq_self.2 fun k hk => h k (left_ne_zero_of_mul hk), bmul]

omit [DecidableEq ι] in
private theorem bmul_layers (F G : ℕ → Matrix ι ι R) :
    bmul (blockDiagonal F) (blockDiagonal G) = blockDiagonal fun j => bmul (F j) (G j) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [bmul_apply_of_injective (g := fun m : ι => (m, j)) fun m m' h => congrArg Prod.fst h]
  · by_cases hjl : j = l
    · subst hjl
      simp [blockDiagonal_apply, bmul]
    · simp [blockDiagonal_apply, hjl]
  · rintro ⟨m, j'⟩ h
    by_cases hj : j = j'
    · exact ⟨m, by rw [hj]⟩
    · exact absurd (by simp [blockDiagonal_apply, hj]) h

omit [DecidableEq ι] in
private theorem isBoundedMatrix_layers {P : ι × ℕ → X} {F : ℕ → Matrix ι ι R} {d : ℝ}
    (h : ∀ j, HasPropagation (fun i => P (i, j)) (fun i => P (i, j)) d (F j)) :
    IsBoundedMatrix P P (blockDiagonal F) := by
  refine ⟨d, ?_⟩
  rintro ⟨i, j⟩ ⟨k, l⟩ hik
  by_cases hj : j = l
  · subst hj
    refine h j i k ?_
    simpa [blockDiagonal_apply] using hik
  · exact absurd (by simp [blockDiagonal_apply, hj]) hik

-- The alternating sequence `A, B, A, B, …`.
private def alternate (A B : Matrix ι ι R) (j : ℕ) : Matrix ι ι R := if Even j then A else B

-- Pairs of layers.
private def pairLayers (ι : Type) : ι × ℕ ≃ (ι × ℕ) ⊕ (ι × ℕ) :=
  ((Equiv.refl ι).prodCongr Equiv.natSumNatEquivNat.symm).trans (Equiv.prodSumDistrib _ _ _)

omit [DecidableEq ι] in
private theorem pairLayers_even (i : ι) (j : ℕ) : pairLayers ι (i, 2 * j) = Sum.inl (i, j) := by
  apply (pairLayers ι).eq_symm_apply.mp
  rfl

omit [DecidableEq ι] in
private theorem pairLayers_odd (i : ι) (j : ℕ) : pairLayers ι (i, 2 * j + 1) = Sum.inr (i, j) := by
  apply (pairLayers ι).eq_symm_apply.mp
  rfl

-- The alternating sequence of a matrix and its inverse is a product of elementary matrices.
private theorem isElementaryProduct_alternate {P : ι × ℕ → X} (hP : LocallyFiniteFamily P)
    (hstep : ∀ i j, dist (P (i, j + 1)) (P (i, j)) ≤ 1) {A B : Matrix ι ι R} {d : ℝ}
    (hA : ∀ j, HasPropagation (fun i => P (i, j)) (fun i => P (i, j)) d A)
    (hB : ∀ j, HasPropagation (fun i => P (i, j)) (fun i => P (i, j)) d B) (hAB : bmul A B = 1)
    (hBA : bmul B A = 1) : IsElementaryProduct P (blockDiagonal (alternate A B)) := by
  let Q : ι × ℕ → X := fun x => P (x.1, 2 * x.2)
  have hQ : LocallyFiniteFamily Q := hP.comp_injective (e := fun x : ι × ℕ => (x.1, 2 * x.2)) (by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by simp only; omega))
  have h1 := IsStablyElementary.fromBlocks_inverse hQ
    (isBoundedMatrix_layers (F := fun _ => A) fun j => hA (2 * j))
    (isBoundedMatrix_layers (F := fun _ => B) fun j => hB (2 * j))
    (by rw [bmul_layers, hAB]; exact blockDiagonal_one)
    (by rw [bmul_layers, hBA]; exact blockDiagonal_one)
  have h2 := h1.submatrix (q := P) (pairLayers ι) (d := 1) (by
    rintro ⟨i, j⟩
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · rw [pairLayers_even]
      simp [Q]
    · rw [pairLayers_odd, dist_comm]
      exact hstep i (2 * m))
  convert h2 using 1
  ext ⟨i, j⟩ ⟨k, l⟩
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩ <;> rcases Nat.even_or_odd' l with ⟨m', rfl | rfl⟩
  · by_cases h : m = m' <;> simp [blockDiagonal_apply, alternate, pairLayers_even, h]
  · have h : 2 * m ≠ 2 * m' + 1 := by omega
    simp [blockDiagonal_apply, pairLayers_even, pairLayers_odd, h]
  · have h : 2 * m + 1 ≠ 2 * m' := by omega
    simp [blockDiagonal_apply, pairLayers_even, pairLayers_odd, h]
  · by_cases h : m = m' <;> simp [blockDiagonal_apply, alternate, pairLayers_odd, h]

-- Separating the first layer.
private def firstLayer (ι : Type) : ι × ℕ ≃ ι ⊕ (ι × ℕ) where
  toFun x := Nat.casesOn x.2 (Sum.inl x.1) fun j => Sum.inr (x.1, j)
  invFun := Sum.elim (fun i => (i, 0)) fun x => (x.1, x.2 + 1)
  left_inv := by rintro ⟨i, _ | j⟩ <;> rfl
  right_inv := by rintro (i | ⟨i, j⟩) <;> rfl

/-- **Eilenberg swindle.** Let $P(i,j)$, for $i$ in an index set and $j\ge0$ an integer, be a
locally finite family of points of a pseudometric space, such that $P(i,j+1)$ and $P(i,j)$ have
distance at most $1$ for all $i$ and $j$. Let $A$ and $B$ be square matrices over a ring with $AB=1$
and $BA=1$ which have, for every $j$, propagation at most $d$ over the family $P(\cdot,j)$. Then $A$
is stably elementary over the family $P(\cdot,0)$. -/
theorem isStablyElementary_of_push {P : ι × ℕ → X} (hP : LocallyFiniteFamily P)
    (hstep : ∀ i j, dist (P (i, j + 1)) (P (i, j)) ≤ 1) {A B : Matrix ι ι R} {d : ℝ}
    (hA : ∀ j, HasPropagation (fun i => P (i, j)) (fun i => P (i, j)) d A)
    (hB : ∀ j, HasPropagation (fun i => P (i, j)) (fun i => P (i, j)) d B) (hAB : bmul A B = 1)
    (hBA : bmul B A = 1) : IsStablyElementary (fun i => P (i, 0)) A := by
  classical
  let P' : ι × ℕ → X := fun x => P (x.1, x.2 + 1)
  have hP' : LocallyFiniteFamily P' := hP.comp_injective (e := fun x : ι × ℕ => (x.1, x.2 + 1)) (by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by simp only; omega))
  have hP0 : LocallyFiniteFamily fun i => P (i, 0) :=
    hP.comp_injective (e := fun i : ι => (i, 0)) fun i i' h => congrArg Prod.fst h
  have h1 := isElementaryProduct_alternate hP hstep hA hB hAB hBA
  have h2 := isElementaryProduct_alternate hP' (fun i j => hstep i (j + 1))
    (fun j => hA (j + 1)) (fun j => hB (j + 1)) hAB hBA
  -- both sequences on `ι ⊕ ι × ℕ`
  have h3 := h1.submatrix (q := Sum.elim (fun i => P (i, 0)) P') (firstLayer ι).symm (d := 0)
    (by rintro (i | ⟨i, j⟩) <;> simp [firstLayer, P'])
  have h4 := (IsStablyElementary.of_isElementaryProduct h2).fromBlocks_one_left hP'
    fun i => P (i, 0)
  have h5 := (IsStablyElementary.of_isElementaryProduct h3).bmul (hP0.sumElim hP') h4
  refine IsStablyElementary.of_stabilize hP' ?_
  convert h5 using 1
  have h6 : (blockDiagonal (alternate A B)).submatrix (firstLayer ι).symm (firstLayer ι).symm =
      Matrix.fromBlocks A 0 0 (blockDiagonal (alternate B A)) := by
    ext (i | ⟨i, j⟩) (k | ⟨k, l⟩)
    · simp [blockDiagonal_apply, alternate, firstLayer]
    · simp [blockDiagonal_apply, firstLayer]
    · simp [blockDiagonal_apply, firstLayer]
    · by_cases hj : j = l
      · subst hj
        by_cases he : Even j
        · have : ¬ Even (j + 1) := by rw [Nat.even_add_one]; exact not_not.2 he
          simp [blockDiagonal_apply, alternate, firstLayer, he, this]
        · have : Even (j + 1) := by rw [Nat.even_add_one]; exact he
          simp [blockDiagonal_apply, alternate, firstLayer, he, this]
      · simp [blockDiagonal_apply, firstLayer, hj]
  have h7 : bmul (blockDiagonal (alternate B A)) (blockDiagonal (alternate A B)) = 1 := by
    rw [bmul_layers, ← blockDiagonal_one]
    congr 1
    funext j
    by_cases he : Even j <;> simp [alternate, he, hAB, hBA]
  have hfin : ∀ x, {y | blockDiagonal (alternate B A) x y ≠ 0}.Finite :=
    (isBoundedMatrix_layers (P := P') (F := alternate B A) (d := d) fun j => by
      by_cases he : Even j
      · simpa [alternate, he] using hB (j + 1)
      · simpa [alternate, he] using hA (j + 1)).finite_row hP'
  have hfinA : ∀ i, {k | A i k ≠ 0}.Finite :=
    (show IsBoundedMatrix (fun i => P (i, 0)) (fun i => P (i, 0)) A from ⟨d, hA 0⟩).finite_row hP0
  rw [h6, bmul_fromBlocks hfinA finite_row_zero finite_row_zero hfin]
  simp only [bmul_zero, zero_bmul, bmul_one, add_zero, zero_add, h7]
  rfl

end Swindle

end MathlibExt.LinearAlgebra.BoundedMatrix
