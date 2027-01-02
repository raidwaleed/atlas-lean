/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Data.Fintype.Order
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Filtered sums of ideals in a tensor product

A finite descending chain of subspaces admits an adapted basis, even in infinite dimension.
For two filtered algebras over a field, products of extended ideals are coordinate subspaces
in an adapted tensor basis. This gives an intersection formula for their anti-diagonal sum.
-/

open Algebra.TensorProduct Module Set Submodule
open scoped Pointwise TensorProduct

namespace FilteredTensorSums

variable {s : ℕ}

/-- A basis set adapted to a family of submodules is an independent spanning set whose
intersection with each submodule spans that submodule. -/
@[expose] public def IsAdapted {k V ι : Type*} [Semiring k] [AddCommMonoid V] [Module k V]
    (U : ι → Submodule k V) (E : Set V) : Prop :=
  LinearIndepOn k id E ∧ span k E = ⊤ ∧ ∀ i, span k (E ∩ (U i : Set V)) = U i

-- Induct on a chain starting at an arbitrary subspace, so the tail is another such chain.
private theorem exists_adapted_subset {k V : Type*} [DivisionRing k] [AddCommGroup V] [Module k V]
    (U : Fin (s + 1) → Submodule k V) (hU : Antitone U) :
    ∃ E ⊆ (U 0 : Set V), LinearIndepOn k id E ∧ ∀ i, span k (E ∩ (U i : Set V)) = U i := by
  induction s with
  | zero =>
    obtain ⟨E, hE, hspan, hli⟩ := exists_linearIndependent k (U 0 : Set V)
    refine ⟨E, hE, hli, Fin.forall_fin_one.mpr ?_⟩
    rw [inter_eq_self_of_subset_left hE, hspan, span_eq]
  | succ s ih =>
    obtain ⟨D, hD, hli, hspan⟩ := ih (fun i => U i.succ)
      (fun _ _ h => hU (Fin.succ_le_succ_iff.mpr h))
    have hD0 : D ⊆ (U 0 : Set V) := fun _ hx => hU (Fin.zero_le _) (hD hx)
    obtain ⟨E, hE, hDE, htop, hEli⟩ := exists_linearIndepOn_id_extension hli hD0
    refine ⟨E, hE, hEli, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [inter_eq_self_of_subset_left hE]
      exact span_eq_of_le _ hE htop
    · exact span_eq_of_le _ inter_subset_right
        ((hspan j).ge.trans (span_mono (inter_subset_inter_left _ hDE)))

/-- A finite descending chain of subspaces starting at the whole vector space has an
adapted basis. The dimension may be infinite and consecutive subspaces may coincide.
When `s = 0`, every basis of the vector space is adapted. -/
public theorem exists_adapted_set {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (U : Fin (s + 1) → Submodule k V) (hU : Antitone U) (h₀ : U 0 = ⊤) :
    (∃ E : Set V, IsAdapted U E) ∧
      (s = 0 → ∀ E : Set V, LinearIndepOn k id E → span k E = ⊤ → IsAdapted U E) := by
  constructor
  · obtain ⟨E, hE, hli, hspan⟩ := exists_adapted_subset U hU
    refine ⟨E, hli, ?_, hspan⟩
    simpa only [inter_eq_self_of_subset_left hE] using (hspan 0).trans h₀
  · rintro rfl E hli hspan
    refine ⟨hli, hspan, Fin.forall_fin_one.mpr ?_⟩
    simp [h₀, hspan]

private theorem product_eq_map₂ (k : Type*) [CommSemiring k] {A B : Type*}
    [CommSemiring A] [CommSemiring B] [Algebra k A] [Algebra k B] (P : Ideal A) (Q : Ideal B) :
    (P.map (includeLeftRingHom : A →+* A ⊗[k] B) *
      Q.map (includeRightRingHom : B →+* A ⊗[k] B)).restrictScalars k =
      map₂ (TensorProduct.mk k A B) (P.restrictScalars k) (Q.restrictScalars k) := by
  simp only [Ideal.restrictScalars_mul, Ideal.map_includeLeft_eq, Ideal.map_includeRight_eq,
    LinearMap.rTensor_def, LinearMap.lTensor_def, TensorProduct.range_map, range_subtype,
    LinearMap.range_id, map₂_eq_span_image2, TensorProduct.mk_apply, span_mul_span]
  apply congrArg (span k)
  ext z
  rw [Set.mem_mul]
  constructor
  · rintro ⟨_, ⟨p, hp, b, -, rfl⟩, _, ⟨a, -, q, hq, rfl⟩, rfl⟩
    exact ⟨p * a, P.mul_mem_right a hp, b * q, Q.mul_mem_left b hq, (tmul_mul_tmul p a b q).symm⟩
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨_, ⟨p, hp, 1, mem_top, rfl⟩, _, ⟨1, mem_top, q, hq, rfl⟩,
      by rw [tmul_mul_tmul, mul_one, one_mul]⟩

variable (k : Type*) [Field k] {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- Two finite descending chains of ideals in commutative algebras over a field, each
starting at the whole algebra, admit adapted bases. For any such bases, give each vector
its greatest index of membership in the chain. The product of the extensions of `P i` and
`Q j` is spanned over the field by the tensor basis vectors whose two indices are at least
`i` and `j`, respectively. -/
public theorem extended_product_eq_span (P : Fin (s + 1) → Ideal A) (Q : Fin (s + 1) → Ideal B)
    (hP : Antitone P) (hP₀ : P 0 = ⊤) (hQ : Antitone Q) (hQ₀ : Q 0 = ⊤) :
    let L := (includeLeftRingHom : A →+* A ⊗[k] B)
    let R := (includeRightRingHom : B →+* A ⊗[k] B)
    let good := fun (E : Set A) (F : Set B) =>
      IsAdapted (fun i => (P i).restrictScalars k) E ∧
        IsAdapted (fun i => (Q i).restrictScalars k) F
    (∃ E F, good E F) ∧ ∀ E F, good E F →
      ∃ (a : E → Fin (s + 1)) (b : F → Fin (s + 1)) (d : Basis (E × F) k (A ⊗[k] B)),
        (∀ x : E, IsGreatest {i | (x : A) ∈ P i} (a x)) ∧
        (∀ y : F, IsGreatest {j | (y : B) ∈ Q j} (b y)) ∧
        (∀ (x : E) (y : F), d (x, y) = (x : A) ⊗ₜ[k] (y : B)) ∧
        ∀ i j, ((P i).map L * (Q j).map R).restrictScalars k =
          span k (d '' {w | i ≤ a w.1 ∧ j ≤ b w.2}) := by
  constructor
  · obtain ⟨⟨E, hE⟩, -⟩ := exists_adapted_set (fun i => (P i).restrictScalars k)
      (fun _ _ h => restrictScalars_mono k (hP h)) (by rw [hP₀, restrictScalars_top])
    obtain ⟨⟨F, hF⟩, -⟩ := exists_adapted_set (fun i => (Q i).restrictScalars k)
      (fun _ _ h => restrictScalars_mono k (hQ h)) (by rw [hQ₀, restrictScalars_top])
    exact ⟨E, F, hE, hF⟩
  rintro E F ⟨hE, hF⟩
  dsimp only [IsAdapted] at hE hF
  let a (x : E) := sSup {i | (x : A) ∈ P i}
  let b (y : F) := sSup {j | (y : B) ∈ Q j}
  have ha (x : E) : IsGreatest {i | (x : A) ∈ P i} (a x) :=
    Set.Nonempty.isGreatest_csSup ⟨0, by simp [hP₀]⟩ (Set.toFinite _)
  have hb (y : F) : IsGreatest {j | (y : B) ∈ Q j} (b y) :=
    Set.Nonempty.isGreatest_csSup ⟨0, by simp [hQ₀]⟩ (Set.toFinite _)
  let e : Basis E k A := Basis.mk (v := Subtype.val) hE.1.linearIndependent
    (by rw [Subtype.range_coe, hE.2.1])
  let f : Basis F k B := Basis.mk (v := Subtype.val) hF.1.linearIndependent
    (by rw [Subtype.range_coe, hF.2.1])
  have hd (x : E) (y : F) : e.tensorProduct f (x, y) = (x : A) ⊗ₜ[k] (y : B) := by
    simp only [Basis.tensorProduct_apply, e, f, Basis.coe_mk]
  refine ⟨a, b, e.tensorProduct f, ha, hb, hd, fun i j => ?_⟩
  rw [product_eq_map₂, ← hE.2.2 i, ← hF.2.2 j, map₂_span_span]
  apply congrArg (span k)
  ext z
  constructor
  · rintro ⟨x, ⟨hx, hxP⟩, y, ⟨hy, hyQ⟩, rfl⟩
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), ⟨(ha ⟨x, hx⟩).2 hxP, (hb ⟨y, hy⟩).2 hyQ⟩, hd _ _⟩
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨x, ⟨x.property, hP hx (ha x).1⟩, y, ⟨y.property, hQ hy (hb y).1⟩, (hd x y).symm⟩

/-- Let `P` and `Q` be finite descending chains of ideals in commutative algebras over a
field, each starting at the whole algebra. In the tensor product the sum of the products
of the extended ideals at indices adding to `s` equals the intersection of their sums at
positive indices adding to `s + 1`. For `s = 0` both sides are the unit ideal. -/
public theorem antidiagonal_eq_inter (P : Fin (s + 1) → Ideal A) (Q : Fin (s + 1) → Ideal B)
    (hP : Antitone P) (hP₀ : P 0 = ⊤) (hQ : Antitone Q) (hQ₀ : Q 0 = ⊤) :
    let L := (includeLeftRingHom : A →+* A ⊗[k] B)
    let R := (includeRightRingHom : B →+* A ⊗[k] B)
    (⨆ i, (P i).map L * (Q i.rev).map R) =
      ⨅ j : Fin s, (P j.succ).map L ⊔ (Q j.rev.succ).map R := by
  intro L R
  obtain ⟨⟨E, F, hEF⟩, h⟩ := extended_product_eq_span k P Q hP hP₀ hQ hQ₀
  obtain ⟨a, b, d, -, -, -, hd⟩ := h E F hEF
  let D (i j : Fin (s + 1)) := {w : E × F | i ≤ a w.1 ∧ j ≤ b w.2}
  have hprod (i j) : ((P i).map L * (Q j).map R).restrictScalars k = span k (d '' D i j) :=
    hd i j
  have hL (i) : ((P i).map L).restrictScalars k = span k (d '' D i 0) := by
    simpa only [hQ₀, Ideal.map_top, Ideal.mul_top] using hprod i 0
  have hR (j) : ((Q j).map R).restrictScalars k = span k (d '' D 0 j) := by
    simpa only [hP₀, Ideal.map_top, Ideal.top_mul] using hprod 0 j
  -- A basis vector lies on the left exactly when it lies in each union of two strips.
  have hsets : (⋃ i, D i i.rev) = ⋂ j : Fin s, D j.succ 0 ∪ D 0 j.rev.succ := by
    ext w
    simp only [mem_iUnion, mem_iInter, mem_union, D, mem_ofPred_eq, Fin.le_def, Fin.val_zero,
      Fin.val_rev, Fin.val_succ]
    constructor
    · rintro ⟨i, hi, hi'⟩ j
      omega
    · intro hj
      refine ⟨a w.1, le_rfl, ?_⟩
      by_cases ha : (a w.1).val < s
      · specialize hj ⟨(a w.1).val, ha⟩
        dsimp only at hj
        omega
      · omega
  apply (restrictScalars_injective k _ _)
  rw [restrictScalars_iSup, restrictScalars_iInf]
  simp_rw [hprod, restrictScalars_sup, hL, hR, ← span_union, ← image_union]
  rw [← span_iUnion, ← image_iUnion, hsets]
  ext x
  simp only [mem_iInf, Basis.mem_span_image, subset_iInter_iff]

end FilteredTensorSums
