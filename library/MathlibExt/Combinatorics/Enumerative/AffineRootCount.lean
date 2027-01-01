/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Affine roots after a pure-power perturbation

For `n` polynomials over a field in `n` variables, let the natural numbers `d i` bound the
respective total degrees. After adding `t Xᵢ^(d i)` to each polynomial, the number of
distinct common roots over that field is at most `∏ i, d i` outside a finite set of parameters
`t`. The unperturbed common zero set need not be finite.
-/

namespace MathlibExt.Combinatorics.AffineRootCount

open MvPolynomial Finset Module

variable {K : Type*} [Field K] {n D : ℕ}

private abbrev Poly (K : Type*) [Field K] (n D : ℕ) := ↥(restrictTotalDegree (Fin n) K D)
private abbrev Index (n D : ℕ) := {a : Fin n →₀ ℕ | Finsupp.degree a ≤ D}

private theorem basis_val (s : Set (Fin n →₀ ℕ)) (a : s) :
    (basisRestrictSupport K s a).val = monomial a.val 1 := by
  classical
  have h := (basisRestrictSupport K s).repr_self a
  ext b
  by_cases hb : b ∈ s
  · have eq := DFunLike.congr_fun h ⟨b, hb⟩
    change (basisRestrictSupport K s a).val.coeff b = _ at eq
    rw [eq, coeff_monomial, Finsupp.single_apply]
    simp [Subtype.ext_iff]
  · have e := (mem_restrictSupport_iff K).mp (basisRestrictSupport K s a).property
    calc
      _ = 0 := notMem_support_iff.mp fun hm => hb (e hm)
      _ = _ := by
        symm
        apply notMem_support_iff.mp
        intro hm
        have hba : b = a.val := Finset.mem_singleton.mp (support_monomial_subset hm)
        exact hb (hba.symm ▸ a.property)

private theorem separate (x : Fin (D + 1) → Fin n → K) (hx : Function.Injective x)
    (j : Fin (D + 1)) : ∃ p : Poly K n D, eval (x j) p.val ≠ 0 ∧
      ∀ i, i ≠ j → eval (x i) p.val = 0 := by
  classical
  have coord (i) (h : i ≠ j) : ∃ a, x j a ≠ x i a := Function.ne_iff.mp (hx.ne h.symm)
  let b := fun i (h : i ≠ j) => (coord i h).choose
  let L := fun i => if h : i ≠ j then X (b i h) - C (x i (b i h)) else (1 : MvPolynomial (Fin n) K)
  let U := univ.erase j
  have deg : (∏ i ∈ U, L i).totalDegree ≤ D := by
    apply (totalDegree_finsetProd U L).trans
    calc
      _ ≤ ∑ _i ∈ U, 1 := by
        apply sum_le_sum
        intro i hi
        rw [show L i = _ from dite_eq_left (mem_erase.mp hi).1]
        exact (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le
      _ = D := by simp [U]
  refine ⟨⟨_, (mem_restrictTotalDegree _ _ _).mpr deg⟩, ?_, ?_⟩
  · change eval (x j) (∏ i ∈ U, L i) ≠ 0
    rw [map_prod, prod_ne_zero_iff]
    intro i hi
    have h := (mem_erase.mp hi).1
    simpa [L, h, b] using sub_ne_zero.mpr (coord i h).choose_spec
  · intro i hi
    change eval (x i) (∏ i ∈ U, L i) = 0
    rw [map_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨hi, mem_univ i⟩) (by simp [L, hi])

private theorem weights {B : Type*} [Fintype B] (hc : Fintype.card B = D)
    (v : B → Fin (D + 1) → K) :
    ∃ w : Fin (D + 1) → K, w ≠ 0 ∧ ∀ b, ∑ i, w i * v b i = 0 := by
  let M : (Fin (D + 1) → K) →ₗ[K] (B → K) :=
    { toFun := fun w b => ∑ i, w i * v b i
      map_add' := by intro a b; ext; simp [add_mul, sum_add_distrib]
      map_smul' := by intro c a; ext; simp [mul_sum, mul_assoc] }
  have h : LinearMap.ker M ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [hc])
  obtain ⟨w, hw, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨w, hn, fun b => congrFun (LinearMap.mem_ker.mp hw) b⟩

private noncomputable def moment (x : Fin (D + 1) → Fin n → K) (w : Fin (D + 1) → K) :
    Dual K (Poly K n D) where
  toFun p := ∑ i, w i * eval (x i) p.val
  map_add' := by intro a b; simp [mul_add, sum_add_distrib]
  map_smul' := by
    intro c p
    simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [MvPolynomial.smul_eq_C_mul, map_mul, eval_C]
    ring

private theorem moment_ne (x : Fin (D + 1) → Fin n → K) (hx : Function.Injective x)
    (w : Fin (D + 1) → K) (hw : w ≠ 0) : moment x w ≠ 0 := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  obtain ⟨p, hp, hzero⟩ := separate x hx j
  intro he
  have h := DFunLike.congr_fun he p
  change ∑ i, w i * eval (x i) p.val = 0 at h
  rw [sum_eq_single_of_mem j (mem_univ _) (fun i _ hi => by rw [hzero i hi, mul_zero])] at h
  exact mul_ne_zero hj hp h

private theorem reduce (d : Fin n → ℕ) (f : Fin n → MvPolynomial (Fin n) K)
    (hf : ∀ i, (f i).totalDegree ≤ d i) (a : Index n D) :
    ∃ p : Poly K n D, ((∀ i, a.val i < d i) ∧ p.val = 0) ∨
      ∀ t : K, ∀ x : Fin n → K, (∀ i, eval x (f i) + t * x i ^ d i = 0) →
      eval x p.val = t * eval x (monomial a.val 1) := by
  classical
  by_cases h : ∀ i, a.val i < d i
  · exact ⟨0, .inl ⟨h, rfl⟩⟩
  push Not at h
  obtain ⟨i, hi⟩ := h
  let b := a.val - Finsupp.single i (d i)
  have eq : b + Finsupp.single i (d i) = a.val :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
  have hdeg : Finsupp.degree b + d i ≤ D := by
    have h := a.property
    change Finsupp.degree a.val ≤ D at h
    rwa [← eq, map_add, Finsupp.degree_single] at h
  let p : MvPolynomial (Fin n) K := monomial b (-1) * f i
  have hp : p.totalDegree ≤ D :=
    (totalDegree_mul _ _).trans ((Nat.add_le_add (totalDegree_monomial_le b _) (hf i)).trans hdeg)
  refine ⟨⟨p, (mem_restrictTotalDegree _ _ _).mpr hp⟩, .inr ?_⟩
  intro t x hx
  change eval x p = _
  unfold p
  rw [← eq, monomial_add_single, map_mul, map_mul, map_pow, eval_X, eval_monomial,
    eval_monomial, eq_neg_of_add_eq_zero_left (hx i)]
  ring

private theorem exceptional (d : Fin n → ℕ) (f : Fin n → MvPolynomial (Fin n) K)
    (hf : ∀ i, (f i).totalDegree ≤ d i) (hD : D = ∏ i, d i) :
    ∃ E : Set K, E.Finite ∧ ∀ t ∉ E,
      {x : Fin n → K | ∀ i, eval x (f i) + t * x i ^ d i = 0}.encard ≤ D := by
  classical
  choose p hp using (reduce (D := D) d f hf)
  let B : Basis (Index n D) K (Poly K n D) := basisRestrictSupport K (Index n D)
  let L : Module.End K (Poly K n D) := B.constr K p
  refine ⟨{t | Module.End.HasEigenvalue L.dualMap t},
    Module.End.finite_hasEigenvalue L.dualMap, ?_⟩
  intro t ht
  by_contra! many
  have hcard := (ENat.add_one_le_iff (ENat.natCast_ne_top D)).mpr many
  rw [← Nat.cast_add_one] at hcard
  obtain ⟨x, hx, inj⟩ := (Set.le_encard_iff_exists_fin_injective _ _).mp hcard
  let box := (i : Fin n) → Fin (d i)
  have hbox : Fintype.card box = D := by simp [box, Fintype.card_pi, hD]
  let exp := fun b : box => Finsupp.equivFunOnFinite.symm (fun i => (b i).val)
  obtain ⟨w, hw, kill⟩ := weights hbox (fun b j => eval (x j) (monomial (exp b) (1 : K)))
  apply ht
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := moment x w)
  refine Module.End.hasEigenvector_iff.mpr
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, moment_ne x inj w hw⟩
  apply B.ext
  intro a
  rw [LinearMap.dualMap_apply, show L (B a) = p a from B.constr_basis K p a,
    LinearMap.smul_apply]
  change (∑ j, w j * eval (x j) (p a).val) = t * ∑ j, w j * eval (x j) (B a).val
  have hB : (B a).val = monomial a.val 1 := basis_val _ _
  rw [hB]
  rcases hp a with ⟨ha,hp⟩ | he
  · let b : box := fun i => ⟨a.val i, ha i⟩
    have eq : exp b = a.val := by ext i; simp [exp, b]
    have zero := kill b
    rw [eq] at zero
    rw [hp, zero, mul_zero]
    simp
  · rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [he t (x j) (hx j)]
    ring

/-- **Affine root count after a pure-power perturbation.** Over a field `K`, suppose that
each of the `n` polynomials `f i` in `n` variables has total degree at most the natural number
`d i`. Outside a finite set `E` of scalars `t`, the equations
`f i (x) + t * x i ^ d i = 0` have at most `∏ i, d i` distinct solutions in `Kⁿ`. If `K` is
infinite then some parameter lies outside `E`. No assumption is made on the roots for `t = 0`.
The page is the case `n ≥ 1` and all `d i > 0`. The bound is derived here by interpolation and
a finite-dimensional eigenvalue argument. -/
public theorem affine_root_count_after_perturbation (n : ℕ) (d : Fin n → ℕ)
    (f : Fin n → MvPolynomial (Fin n) K)
    (hf : ∀ i, (f i).totalDegree ≤ d i) :
    ∃ E : Set K, E.Finite ∧ (Infinite K → ∃ t, t ∉ E) ∧ ∀ t ∉ E,
      {x : Fin n → K | ∀ i, eval x (f i) + t * x i ^ d i = 0}.encard ≤ ↑(∏ i, d i) := by
  obtain ⟨E, hE, h⟩ := exceptional d f hf rfl
  exact ⟨E, hE, fun _ => hE.exists_notMem, h⟩

end MathlibExt.Combinatorics.AffineRootCount
