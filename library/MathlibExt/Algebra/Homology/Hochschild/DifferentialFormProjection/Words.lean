/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.Hochschild.Basic
public import MathlibExt.LinearAlgebra.ExteriorPower.BaseChange
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# Differential forms of Hochschild words

For a commutative k-algebra A, the universal derivation sends an ordered tensor word
to the wedge of its differentials. With a compatible A-module M, these maps give a
surjective k-linear projection from M ⊗[k] A^{⊗n} to M ⊗[A] ∧[A]^n Ω_{A/k}.
The adjacent-product formula is the Leibniz rule at the merged slot. The projection
commutes with A-linear maps of coefficient modules in independent carrier universes.

Reference: J.-L. Loday, Cyclic Homology, Grundlehren der mathematischen
Wissenschaften 301, Springer, 1992 (2nd ed. 1998), §3.2.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe u v w w'

namespace ModuleCat.Algebra.Hochschild.Symmetric

section Projection

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]

local notation "Ω" => KaehlerDifferential k A

/-- Let k be a commutative ring and A a commutative unital k-algebra.
Write Ω = Ω_{A/k}, Ω^n = ∧_A^n Ω, and d : A → Ω for the
universal k-derivation.
The universal-differential word is the alternating k-multilinear map
A^n → Ω^n, (a_0,…,a_{n-1}) ↦ da_0 ∧ ⋯ ∧ da_{n-1}. -/
def differentialWord (n : ℕ) : A [⋀^Fin n]→ₗ[k] (⋀[A]^n Ω) :=
  ((exteriorPower.ιMulti A n).restrictScalars (R := k)).compLinearMap
    (KaehlerDifferential.D k A).toLinearMap

/-- Let k be a commutative ring and A a commutative unital k-algebra.
Write Ω = Ω_{A/k}, Ω^n = ∧_A^n Ω, and d : A → Ω for the
universal k-derivation.
For a : Fin n → A, the differential word evaluates to
D_n(a) = da_0 ∧ ⋯ ∧ da_{n-1} ∈ Ω^n. -/
theorem differentialWord_apply (n : ℕ) (a : Fin n → A) :
    differentialWord k A n a =
      exteriorPower.ιMulti A n (fun j => KaehlerDifferential.D k A (a j)) := rfl

/-- Let k be a commutative ring and A a commutative unital k-algebra.
Write Ω = Ω_{A/k}, Ω^n = ∧_A^n Ω, and d : A → Ω for the
universal k-derivation.
The alternating differential word induces a k-linear map
A^{⊗n} → Ω^n, sending a_0 ⊗ ⋯ ⊗ a_{n-1} to
da_0 ∧ ⋯ ∧ da_{n-1}. -/
def differentialTailProjection (n : ℕ) : TensorPower k n A →ₗ[k] (⋀[A]^n Ω) :=
  PiTensorProduct.lift (differentialWord k A n).toMultilinearMap

/-- Let k be a commutative ring and A a commutative unital k-algebra.
Write Ω = Ω_{A/k}, Ω^n = ∧_A^n Ω, and d : A → Ω for the
universal k-derivation.
The tensor projection evaluates on tprod(a) as
 da_0 ∧ ⋯ ∧ da_{n-1}, for a : Fin n → A. -/
theorem differentialTailProjection_tprod (n : ℕ) (a : Fin n → A) :
    differentialTailProjection k A n (PiTensorProduct.tprod k a) =
      exteriorPower.ιMulti A n (fun j => KaehlerDifferential.D k A (a j)) := by
  rw [differentialTailProjection, PiTensorProduct.lift.tprod]
  exact differentialWord_apply k A n a

variable (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

/-- Let k be a commutative ring and A a commutative unital k-algebra.
Write Ω = Ω_{A/k}, Ω^n = ∧_A^n Ω, and d : A → Ω for the
universal k-derivation.
Let M be an A-module with a compatible k-module action, viewed as
a symmetric bimodule, and set F_n = M ⊗_A Ω^n.
The coefficient/form pairing is k-bilinear in m ∈ M and
x ∈ A^{⊗n}, with value m ⊗_A D_n(x), where D_n is the
tensor projection to the wedge of universal differentials. -/
def coefficientFormPair (n : ℕ) :
    M →ₗ[k] TensorPower k n A →ₗ[k] M ⊗[A] (⋀[A]^n Ω) where
  toFun m := ((TensorProduct.mk A M (⋀[A]^n Ω) m).restrictScalars k).comp
    (differentialTailProjection k A n)
  map_add' m m' := by
    ext x
    exact TensorProduct.add_tmul _ _ _
  map_smul' c m := by
    ext x
    exact (TensorProduct.smul_tmul' c m _).symm

/-- Let k be a commutative ring and A a commutative unital k-algebra.
Write Ω = Ω_{A/k}, Ω^n = ∧_A^n Ω, and d : A → Ω for the
universal k-derivation.
Let M be an A-module with a compatible k-module action, viewed as
a symmetric bimodule, and set F_n = M ⊗_A Ω^n.
The coefficient-first tensor map φ_n : M ⊗[k] A^{⊗n} → F_n
sends m ⊗ a_0 ⊗ ⋯ ⊗ a_{n-1} to
m ⊗_A (da_0 ∧ ⋯ ∧ da_{n-1}). It is k-linear. -/
def coefficientFormProjection (n : ℕ) :
    M ⊗[k] TensorPower k n A →ₗ[k] M ⊗[A] (⋀[A]^n Ω) :=
  TensorProduct.lift (coefficientFormPair k A M n)

omit [SMulCommClass k A M] in
/-- Let k be a commutative ring and A a commutative unital k-algebra.
Write Ω = Ω_{A/k}, Ω^n = ∧_A^n Ω, and d : A → Ω for the
universal k-derivation.
Let M be an A-module with a compatible k-module action, viewed as
a symmetric bimodule, and set F_n = M ⊗_A Ω^n.
For m ∈ M and a : Fin n → A,
φ_n(m ⊗ tprod(a)) = m ⊗_A (da_0 ∧ ⋯ ∧ da_{n-1}). -/
theorem coefficientFormProjection_tprod (n : ℕ) (m : M) (a : Fin n → A) :
    coefficientFormProjection k A M n (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      m ⊗ₜ[A] exteriorPower.ιMulti A n (fun j => KaehlerDifferential.D k A (a j)) := by
  rw [coefficientFormProjection, TensorProduct.lift.tmul]
  change m ⊗ₜ[A] differentialTailProjection k A n (PiTensorProduct.tprod k a) = _
  rw [differentialTailProjection_tprod]

variable {A}

private theorem mulAdjacent_delete_of_ne {n : ℕ} (i j : Fin n)
    (a : Fin (n + 1) → A) (hj : j ≠ i) :
    hochschildMulAdjacent i a j = a (i.castSucc.succAbove j) := by
  rw [hochschildMulAdjacent, if_neg hj]
  rcases lt_or_gt_of_ne hj with h | h
  · rw [Fin.succAbove_succ_of_le i j (le_of_lt h),
      Fin.succAbove_of_castSucc_lt i.castSucc j
        (by simpa only [Fin.lt_def, Fin.val_castSucc] using h)]
  · rw [Fin.succAbove_succ_of_lt i j h,
      Fin.succAbove_of_le_castSucc i.castSucc j
        (by simpa only [Fin.le_def, Fin.val_castSucc] using le_of_lt h)]

omit [CommRing A] in
private theorem delete_succ_update {n : ℕ} (i : Fin n) (a : Fin (n + 1) → A) :
    a ∘ i.succ.succAbove =
      Function.update (a ∘ i.castSucc.succAbove) i (a i.castSucc) := by
  classical
  ext j
  by_cases hj : j = i
  · subst j
    simp only [Function.comp_apply, Function.update_self]
    have hi : i.castSucc < i.succ := Fin.castSucc_lt_succ
    rw [Fin.succAbove_of_castSucc_lt i.succ i hi]
  · simp only [Function.comp_apply, Function.update_of_ne hj]
    rcases lt_or_gt_of_ne hj with h | h
    · have hji : j.val < i.val := h
      have hjs : j.castSucc < i.succ := by change j.val < i.val + 1; omega
      rw [Fin.succAbove_of_castSucc_lt i.succ j hjs,
        Fin.succAbove_of_castSucc_lt i.castSucc j
          (by simpa only [Fin.lt_def, Fin.val_castSucc] using h)]
    · have hij : i.val < j.val := h
      have his : i.succ ≤ j.castSucc := by change i.val + 1 ≤ j.val; omega
      rw [Fin.succAbove_of_le_castSucc i.succ j his,
        Fin.succAbove_of_le_castSucc i.castSucc j
          (by simpa only [Fin.le_def, Fin.val_castSucc] using le_of_lt h)]

private theorem differential_mulAdjacent_update {n : ℕ}
    (i : Fin n) (a : Fin (n + 1) → A) :
    (fun j => KaehlerDifferential.D k A (hochschildMulAdjacent i a j)) =
      Function.update (fun j => KaehlerDifferential.D k A (a (i.castSucc.succAbove j))) i
        (a i.castSucc • KaehlerDifferential.D k A (a i.succ) +
          a i.succ • KaehlerDifferential.D k A (a i.castSucc)) := by
  classical
  ext j
  by_cases hj : j = i
  · subst j
    rw [hochschildMulAdjacent, if_pos rfl, Derivation.leibniz, Function.update_self]
  · rw [mulAdjacent_delete_of_ne i j a hj, Function.update_of_ne hj]

variable (A)

/-- Let k be a commutative ring and A a commutative unital k-algebra.
Write Ω = Ω_{A/k}, Ω^n = ∧_A^n Ω, and d : A → Ω for the
universal k-derivation.
For a : Fin(n+1) → A and 0 ≤ i < n, replace the adjacent
entries a_i,a_{i+1} by their product. The resulting differential word is
D_n(merge_i(a)) = a_i D_n(a with entry i deleted)
+ a_{i+1} D_n(a with entry i+1 deleted).
This is d(a_i a_{i+1}) = a_i da_{i+1} + a_{i+1} da_i
in the corresponding exterior position. -/
theorem differentialWord_mulAdjacent (n : ℕ) (i : Fin n) (a : Fin (n + 1) → A) :
    differentialWord k A n (hochschildMulAdjacent i a) =
      a i.castSucc • differentialWord k A n (a ∘ i.castSucc.succAbove) +
        a i.succ • differentialWord k A n (a ∘ i.succ.succAbove) := by
  classical
  rw [differentialWord_apply, differential_mulAdjacent_update]
  let e : MultilinearMap (RingHom.id A) (fun _ : Fin n => Ω) (⋀[A]^n Ω) :=
    (exteriorPower.ιMulti A n).toMultilinearMap
  let v : Fin n → KaehlerDifferential k A :=
    fun j => KaehlerDifferential.D k A (a (i.castSucc.succAbove j))
  let x := KaehlerDifferential.D k A (a i.succ)
  let y := KaehlerDifferential.D k A (a i.castSucc)
  have hExpand : e (Function.update v i (a i.castSucc • x + a i.succ • y)) =
      a i.castSucc • e (Function.update v i x) + a i.succ • e (Function.update v i y) :=
    (e.map_update_add v i (a i.castSucc • x) (a i.succ • y)).trans
      (congrArg₂ (fun x y : ⋀[A]^n Ω => x + y)
        (e.map_update_smul v i (a i.castSucc) x) (e.map_update_smul v i (a i.succ) y))
  have hfirst : Function.update
      (fun j => KaehlerDifferential.D k A (a (i.castSucc.succAbove j))) i
        (KaehlerDifferential.D k A (a i.succ)) =
      fun j => KaehlerDifferential.D k A (a (i.castSucc.succAbove j)) := by
    ext j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self, Fin.succAbove_of_le_castSucc i.castSucc i le_rfl]
    · rw [Function.update_of_ne hj]
  have hsecond : Function.update
      (fun j => KaehlerDifferential.D k A (a (i.castSucc.succAbove j))) i
        (KaehlerDifferential.D k A (a i.castSucc)) =
      fun j => KaehlerDifferential.D k A (a (i.succ.succAbove j)) := by
    change Function.update
      ((KaehlerDifferential.D k A) ∘ (a ∘ i.castSucc.succAbove)) i
        (KaehlerDifferential.D k A (a i.castSucc)) =
      (KaehlerDifferential.D k A) ∘ (a ∘ i.succ.succAbove)
    rw [delete_succ_update, Function.comp_update]
  have he₁ := congrArg e hfirst
  have he₂ := congrArg e hsecond
  have hd := hExpand.trans (congrArg₂ (fun x y : ⋀[A]^n Ω => x + y)
    (congrArg (fun x => a i.castSucc • x) he₁) (congrArg (fun y => a i.succ • y) he₂))
  simp only [differentialWord_apply] at ⊢
  exact hd

omit [SMulCommClass k A M] in
/-- Let k be a commutative ring and A a commutative unital k-algebra.
Write Ω = Ω_{A/k}, Ω^n = ∧_A^n Ω, and d : A → Ω for the
universal k-derivation.
Let M be an A-module with a compatible k-module action, viewed as
a symmetric bimodule, and set F_n = M ⊗_A Ω^n.
For a : Fin(n+1) → A and 0 ≤ i < n, the merged tensor has image
φ_n(m ⊗ tprod(merge_i(a))) =
(a_i m) ⊗_A D_n(a with entry i deleted)
+ (a_{i+1} m) ⊗_A D_n(a with entry i+1 deleted),
with the order of every remaining entry retained. -/
theorem coefficientFormProjection_mulAdjacent
    (n : ℕ) (i : Fin n) (m : M) (a : Fin (n + 1) → A) :
    coefficientFormProjection k A M n
      (m ⊗ₜ[k] PiTensorProduct.tprod k (hochschildMulAdjacent i a)) =
      (a i.castSucc • m) ⊗ₜ[A] differentialWord k A n (a ∘ i.castSucc.succAbove) +
        (a i.succ • m) ⊗ₜ[A] differentialWord k A n (a ∘ i.succ.succAbove) := by
  rw [coefficientFormProjection_tprod]
  change m ⊗ₜ[A] differentialWord k A n (hochschildMulAdjacent i a) = _
  rw [differentialWord_mulAdjacent, TensorProduct.tmul_add,
    TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  exact congrArg₂ (fun x y : M ⊗[A] (⋀[A]^n Ω) => x + y)
    (TensorProduct.smul_tmul' (a i.castSucc) m (differentialWord k A n (a ∘ i.castSucc.succAbove)))
    (TensorProduct.smul_tmul' (a i.succ) m (differentialWord k A n (a ∘ i.succ.succAbove)))

/-- Let k be a commutative ring and A a commutative unital k-algebra.
Write Ω = Ω_{A/k}, Ω^n = ∧_A^n Ω, and d : A → Ω for the
universal k-derivation.
Let M be an A-module with a compatible k-module action, viewed as
a symmetric bimodule, and set F_n = M ⊗_A Ω^n.
The projection φ_n : M ⊗[k] A^{⊗n} → F_n is surjective
for every n ≥ 0. Equivalently, every coefficient differential form
has a preimage under m ⊗ tprod(a) ↦ m ⊗_A D_n(a), extended
k-linearly to sums. -/
theorem coefficientFormProjection_surjective (n : ℕ) :
    Function.Surjective (coefficientFormProjection k A M n) := by
  classical
  let R := LinearMap.range (coefficientFormProjection k A M n)
  let S : Set (Fin n → Ω) := {a | Set.range a ⊆ Set.range (KaehlerDifferential.D k A)}
  have hspan : Submodule.span A (exteriorPower.ιMulti A n '' S) = ⊤ :=
    exteriorPower.ιMulti_span_of_span A n Ω
      (KaehlerDifferential.span_range_derivation k A)
  let W : Submodule A (⋀[A]^n Ω) :=
    { carrier := {ω | ∀ m : M, m ⊗ₜ[A] ω ∈ R}
      zero_mem' := by intro m; rw [TensorProduct.tmul_zero]; exact R.zero_mem
      add_mem' := by
        intro y z hy hz m
        rw [TensorProduct.tmul_add]
        exact R.add_mem (hy m) (hz m)
      smul_mem' := by
        intro a y hy m
        rw [TensorProduct.tmul_smul]
        exact hy (a • m) }
  have hW : exteriorPower.ιMulti A n '' S ⊆ W := by
    rintro _ ⟨a, ha, rfl⟩
    have hpre : ∀ j : Fin n, ∃ p : A, KaehlerDifferential.D k A p = a j :=
      fun j => ha ⟨j, rfl⟩
    choose p hp using hpre
    intro m
    refine ⟨m ⊗ₜ[k] PiTensorProduct.tprod k p, ?_⟩
    rw [coefficientFormProjection_tprod]
    apply congrArg (fun x => m ⊗ₜ[A] x)
    apply congrArg (exteriorPower.ιMulti A n)
    funext j
    exact hp j
  have htop : W = ⊤ := by
    apply top_unique
    rw [← hspan]
    exact Submodule.span_le.mpr hW
  have hword (ω : ⋀[A]^n Ω) : ∀ m : M, m ⊗ₜ[A] ω ∈ R := by
    have hω : ω ∈ W := by rw [htop]; trivial
    exact hω
  intro x
  change x ∈ R
  induction x using TensorProduct.inductionOn with
  | tmul m ω => exact hword ω m
  | add x y hx hy => exact R.add_mem hx hy

end Projection

section CoefficientNaturality

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} {N : Type w'} [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module A M] [Module A N]
  [SMulCommClass k A M] [SMulCommClass k A N]
  [IsScalarTower k A M] [IsScalarTower k A N]

local notation "Ω" => KaehlerDifferential k A

/-- Let k be commutative, A a commutative unital k-algebra, M,N
compatible A-modules in independent carrier universes, and f : M → N
A-linear. With Ω^n = ∧_A^n Ω_{A/k}, the form projections satisfy
(f ⊗_A id_Ω) φ_M = φ_N (f ⊗_k id_{A^{⊗n}})
as k-linear maps from M ⊗[k] A^{⊗n} to N ⊗_A Ω^n. -/
theorem coefficientFormProjection_coefficient (f : M →ₗ[A] N) (n : ℕ) :
    ((TensorProduct.map f (LinearMap.id : (⋀[A]^n Ω) →ₗ[A] (⋀[A]^n Ω))).restrictScalars k).comp
        (coefficientFormProjection k A M n) =
      (coefficientFormProjection k A N n).comp
        (TensorProduct.map (f.restrictScalars k)
          (LinearMap.id : TensorPower k n A →ₗ[k] TensorPower k n A)) := by
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, coefficientFormProjection_tprod]

end CoefficientNaturality

end ModuleCat.Algebra.Hochschild.Symmetric
