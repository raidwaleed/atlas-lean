/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_MvPolynomial_finrank_piece_succ_le_macaulayPow.lean`
and
`P2M/Sol/S_MvPolynomial_finrank_piece_succ_le_macaulayPow.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import MathlibExt.AlgebraicGeometry.HilbertFunctorPoint
public import MathlibExt.Combinatorics.Enumerative.MacaulayPow
public import MathlibExt.RingTheory.ProjectiveHilbertGrowth
public import Mathlib.LinearAlgebra.Dimension.Finrank
import MathlibExt.Algebra.RowInitial.Degree
import MathlibExt.Combinatorics.Enumerative.MacaulayBound
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Tactic.ByContra

/-!
# Macaulay's bound on the growth of Hilbert functions

For an ideal `J` of the polynomial ring `K[X₀, …, Xₙ]` over a field, closed under homogeneous
components, let `h(d)` be the dimension of `AlgebraicGeometry.HilbertFunctor.piece J d`, the
degree-`d` homogeneous polynomials modulo those lying in `J`. Macaulay's theorem bounds the next
value: `h(d + 1) ≤ h(d)^⟨d⟩` for `d ≥ 1`, where `·^⟨d⟩` is `Nat.macaulayPow d`.

The proof passes to lexicographic leading monomials: the standard monomials of degree `d + 1`
have all their degree-`d` divisors standard, so the bound follows from
`Finsupp.card_le_macaulayPow_card_of_forall_sub_single_mem`.

The same bound is also stated through the projective Hilbert-growth API
`MathlibExt.RingTheory.ProjectiveHilbertGrowth`: for a homogeneous ideal `I` of
`k[x₀, …, xₙ₋₁]`, in any number `n ≥ 0` of variables, `hilbertFunction I (d + 1)` is at most the
Macaulay transform `E.successor` read from any `d`-th Macaulay expansion `E` of
`hilbertFunction I d`. Two bridges connect the formulations: `E.successor = Nat.macaulayPow d h`
for every expansion `E` of `h`, and `hilbertFunction I d` is the dimension of `piece I d`.

## Main declarations

* `MvPolynomial.finrank_piece_succ_le_macaulayPow`: Macaulay's bound for the graded pieces
  `AlgebraicGeometry.HilbertFunctor.piece`.
* `MathlibExt.RingTheory.ProjectiveHilbertGrowth.macaulay_growth`: Macaulay's bound for
  `MathlibExt.RingTheory.ProjectiveHilbertGrowth.hilbertFunction`, with the transform
  `MathlibExt.RingTheory.ProjectiveHilbertGrowth.MacaulayExpansion.successor`.
* `MathlibExt.RingTheory.ProjectiveHilbertGrowth.MacaulayExpansion.successor_eq_macaulayPow`
  and `MathlibExt.RingTheory.ProjectiveHilbertGrowth.hilbertFunction_eq_finrank_piece`: the
  bridges between the two formulations.

## References

* F. S. Macaulay, *Some properties of enumeration in the theory of modular systems*,
  Proc. London Math. Soc. 26 (1927), 531–555.
-/

namespace MvPolynomial

namespace MacaulayGrowthAux

open AlgebraicGeometry.HilbertFunctor

variable (n : ℕ)

/-- The monomials of degree `e` in `n + 1` variables. -/
private noncomputable def Mon (e : ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  ((Finsupp.finite_of_degree_le (σ := Fin (n + 1)) e).subset
    (fun m (hm : m ∈ {m : Fin (n + 1) →₀ ℕ | m.degree = e}) => le_of_eq hm)).toFinset

private theorem mem_Mon (e : ℕ) (m : Fin (n + 1) →₀ ℕ) : m ∈ Mon n e ↔ m.degree = e := by
  simp [Mon]

/-- The lexicographic monomial order on `n + 1` variables. -/
private noncomputable def lex : MonomialOrder (Fin (n + 1)) := MonomialOrder.lex

variable (K : Type*) [Field K]

/-- The lexicographic leading monomials of the nonzero degree-`e` homogeneous elements of `J`. -/
private noncomputable def LM (J : Ideal (MvPolynomial (Fin (n + 1)) K)) (e : ℕ) :
    Finset (Fin (n + 1) →₀ ℕ) := by
  classical
  exact (Mon n e).filter fun a => ∃ f : MvPolynomial (Fin (n + 1)) K,
    f ∈ J ∧ f.IsHomogeneous e ∧ f ≠ 0 ∧ (lex n).degree f = a

private theorem mem_LM (J : Ideal (MvPolynomial (Fin (n + 1)) K)) (e : ℕ)
    (a : Fin (n + 1) →₀ ℕ) :
    a ∈ LM n K J e ↔ a.degree = e ∧ ∃ f : MvPolynomial (Fin (n + 1)) K,
      f ∈ J ∧ f.IsHomogeneous e ∧ f ≠ 0 ∧ (lex n).degree f = a := by
  classical
  simp [LM, mem_Mon]

private theorem degree_mem_LM (J : Ideal (MvPolynomial (Fin (n + 1)) K)) (e : ℕ)
    {f : MvPolynomial (Fin (n + 1)) K} (hfJ : f ∈ J) (hf : f.IsHomogeneous e) (hf0 : f ≠ 0) :
    (lex n).degree f ∈ LM n K J e := by
  rw [mem_LM]
  exact ⟨not_imp_comm.1 hf.coeff_eq_zero ((lex n).coeff_degree_ne_zero_iff.2 hf0),
    f, hfJ, hf, hf0, rfl⟩

private theorem add_single_mem_LM (J : Ideal (MvPolynomial (Fin (n + 1)) K)) (d : ℕ)
    {a : Fin (n + 1) →₀ ℕ} (ha : a ∈ LM n K J d) (i : Fin (n + 1)) :
    a + Finsupp.single i 1 ∈ LM n K J (d + 1) := by
  rw [mem_LM] at ha
  obtain ⟨-, f, hfJ, hf, hf0, hfa⟩ := ha
  rw [← hfa, ← MonomialOrder.degree_X (R := K) (m := lex n), ← MonomialOrder.degree_mul hf0
    (X_ne_zero i)]
  exact degree_mem_LM n K J (d + 1) (Ideal.mul_mem_right _ _ hfJ) (hf.mul (isHomogeneous_X K i))
    (mul_ne_zero hf0 (X_ne_zero i))

/-- The degree-`e` homogeneous elements of `J`, as a subspace of the degree-`e` piece. -/
private noncomputable def W (J : Ideal (MvPolynomial (Fin (n + 1)) K)) (e : ℕ) :
    Submodule K ↥(homogeneousSubmodule (Fin (n + 1)) K e) :=
  Submodule.comap (homogeneousSubmodule (Fin (n + 1)) K e).subtype (J.restrictScalars K)

private theorem finite_homogeneousSubmodule (e : ℕ) :
    Module.Finite K ↥(homogeneousSubmodule (Fin (n + 1)) K e) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin (n + 1)) K e)

attribute [local instance] finite_homogeneousSubmodule

private theorem finrank_homogeneousSubmodule (e : ℕ) :
    Module.finrank K ↥(homogeneousSubmodule (Fin (n + 1)) K e) = (Mon n e).card := by
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  exact (Module.finrank_eq_nat_card_basis
    (MvPolynomial.basisRestrictSupport K {x : Fin (n + 1) →₀ ℕ | x.degree = e})).trans
      (Nat.subtype_card _ (mem_Mon n e))

private theorem finrank_W_le (J : Ideal (MvPolynomial (Fin (n + 1)) K)) (e : ℕ) :
    Module.finrank K ↥(W n K J e) ≤ (LM n K J e).card := by
  classical
  let ψ : ↥(W n K J e) →ₗ[K] (↥(LM n K J e) → K) :=
    { toFun := fun p a => (p.1 : MvPolynomial (Fin (n + 1)) K).coeff a.1
      map_add' := fun p q => by ext a; simp
      map_smul' := fun c p => by ext a; simp }
  have hψ : Function.Injective ψ := by
    refine (LinearMap.ker_eq_bot (M := ↥(W n K J e)) (M₂ := (↥(LM n K J e) → K))).1
      ((Submodule.eq_bot_iff _).2 fun p hp => ?_)
    by_contra hp0
    have hf0 : (p.1 : MvPolynomial (Fin (n + 1)) K) ≠ 0 := fun h =>
      hp0 (Subtype.ext (Subtype.ext h))
    exact (lex n).coeff_degree_ne_zero_iff.2 hf0
      (congrFun hp ⟨_, degree_mem_LM n K J e p.2 p.1.2 hf0⟩)
  have := LinearMap.finrank_le_finrank_of_injective hψ
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this

private theorem linearIndependent_of_degree_eq (s : Finset (Fin (n + 1) →₀ ℕ))
    (g : ↥s → MvPolynomial (Fin (n + 1)) K) (hg0 : ∀ a, g a ≠ 0)
    (hg : ∀ a, (lex n).degree (g a) = a.1) : LinearIndependent K g := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra! hne
  obtain ⟨a₀, ha₀, hmax⟩ := (Finset.univ.filter fun a => c a ≠ 0).exists_max_image
    (fun a => (lex n).toSyn a.1) (by simpa [Finset.Nonempty] using hne)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₀ hmax
  have hdeg {a} (ha : c a ≠ 0) : (lex n).degree (c a • g a) = a.1 := by
    rw [MonomialOrder.degree_smul_of_isRegular (.of_ne_zero ha), hg]
  refine (RowInitial.degree_sum_of_unique (lex n) (Finset.mem_univ a₀) (fun a => c a • g a)
    (smul_ne_zero ha₀ (hg0 a₀)) fun a _ haa hca => ?_).1 hc
  have hca := left_ne_zero_of_smul hca
  rw [hdeg hca, hdeg ha₀]
  exact (hmax a hca).lt_of_ne fun h => haa (Subtype.ext ((lex n).toSyn.injective h))

private theorem card_LM_le (J : Ideal (MvPolynomial (Fin (n + 1)) K)) (e : ℕ) :
    (LM n K J e).card ≤ Module.finrank K ↥(W n K J e) := by
  classical
  have hex : ∀ a : ↥(LM n K J e), ∃ f : MvPolynomial (Fin (n + 1)) K,
      f ∈ J ∧ f.IsHomogeneous e ∧ f ≠ 0 ∧ (lex n).degree f = a.1 := fun a =>
    ((mem_LM n K J e a.1).1 a.2).2
  choose f hfJ hfh hf0 hfd using hex
  let g : ↥(LM n K J e) → ↥(W n K J e) := fun a => ⟨⟨f a, hfh a⟩, hfJ a⟩
  have hli : LinearIndependent K g := by
    apply LinearIndependent.of_comp
      ((homogeneousSubmodule (Fin (n + 1)) K e).subtype.comp (W n K J e).subtype)
    exact linearIndependent_of_degree_eq n K _ (fun a => f a) hf0 hfd
  have := hli.fintype_card_le_finrank
  rwa [Fintype.card_coe] at this

/-- For an ideal `J` of `K[X₀, …, Xₙ]` over a field `K` (no homogeneity hypothesis on `J`), the
dimension of the degree-`e` piece of `K[X₀, …, Xₙ] ⧸ J` is the number of degree-`e` monomials that
are not the lexicographic leading monomial of a nonzero degree-`e` homogeneous element of `J`. -/
private theorem finrank_piece (J : Ideal (MvPolynomial (Fin (n + 1)) K)) (e : ℕ) :
    Module.finrank K (piece J e) = (Mon n e \ LM n K J e).card := by
  have hsub : LM n K J e ⊆ Mon n e := fun a ha => (mem_Mon n e a).2 ((mem_LM n K J e a).1 ha).1
  rw [Finset.card_sdiff_of_subset hsub, ← finrank_homogeneousSubmodule n K e,
    ← (finrank_W_le n K J e).antisymm (card_LM_le n K J e)]
  exact Submodule.finrank_quotient (W n K J e)

end MacaulayGrowthAux

end MvPolynomial

@[expose] public section

namespace MvPolynomial

open AlgebraicGeometry.HilbertFunctor MacaulayGrowthAux in
/-- **Macaulay's bound for graded pieces.** For any ideal `J` of `K[X₀, …, Xₙ]` over a field `K`
(no homogeneity hypothesis on `J` is needed) and `d ≥ 1`, the dimension of the degree-`(d + 1)`
piece of `K[X₀, …, Xₙ] ⧸ J` is at most `h^⟨d⟩`, where `h` is the dimension of the degree-`d`
piece. -/
public theorem finrank_piece_succ_le_macaulayPow
    (n d : ℕ) (hd : 1 ≤ d) (K : Type*) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K)) :
    Module.finrank K (piece J (d + 1)) ≤ Nat.macaulayPow d (Module.finrank K (piece J d)) := by
  classical
  rw [finrank_piece, finrank_piece]
  refine Finsupp.card_le_macaulayPow_card_of_forall_sub_single_mem n d hd _
    (fun m hm => (mem_Mon n d m).1 (Finset.mem_sdiff.1 hm).1) _
    (fun u hu => (mem_Mon n (d + 1) u).1 (Finset.mem_sdiff.1 hu).1) fun u hu i hi => ?_
  obtain ⟨hu, huA⟩ := Finset.mem_sdiff.1 hu
  rw [mem_Mon] at hu
  refine Finset.mem_sdiff.2 ⟨(mem_Mon n d _).2 ?_, fun hA => huA ?_⟩
  · have h := Finsupp.sub_add_single_one_cancel (u := u) (i := i) (by omega)
    have := congrArg Finsupp.degree h
    rw [map_add, Finsupp.degree_single, hu] at this
    omega
  · have := add_single_mem_LM n K J d hA i
    rwa [Finsupp.sub_add_single_one_cancel (by omega)] at this

end MvPolynomial

namespace MathlibExt.RingTheory.ProjectiveHilbertGrowth

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type*} [Field k] {n : ℕ}

/-- **Macaulay's transform does not depend on the expansion.** For every `d`-th Macaulay
expansion `E` of `h`, `E.successor = Nat.macaulayPow d h`. -/
theorem MacaulayExpansion.successor_eq_macaulayPow {d h : ℕ} (E : MacaulayExpansion d h) :
    E.successor = Nat.macaulayPow d h := by
  have := Nat.macaulayPow_sum_choose d E.upper E.strictMono
  rw [E.value_eq] at this
  exact this.symm

/-- **Hilbert function as the dimension of a graded piece.** For a homogeneous ideal `I` of
`k[x₀, …, xₙ]` over a field `k`, `hilbertFunction I d` is the dimension of
`AlgebraicGeometry.HilbertFunctor.piece I.toIdeal d`: both are the degree-`d` homogeneous
polynomials modulo those in `I`. -/
theorem hilbertFunction_eq_finrank_piece
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) k)) (d : ℕ) :
    hilbertFunction I d =
      Module.finrank k (AlgebraicGeometry.HilbertFunctor.piece I.toIdeal d) := by
  let f := (Ideal.Quotient.mkₐ k I.toIdeal).toLinearMap.domRestrict
    (homogeneousSubmodule (Fin (n + 1)) k d)
  have hker : LinearMap.ker f = Submodule.comap
      (homogeneousSubmodule (Fin (n + 1)) k d).subtype (I.toIdeal.restrictScalars k) := by
    ext x
    simp [f, Ideal.Quotient.eq_zero_iff_mem]
  rw [hilbertFunction, quotientPiece, ← LinearMap.range_domRestrict]
  exact ((Submodule.quotEquivOfEq _ _ hker).symm.trans f.quotKerEquivRange).finrank_eq.symm

/-- In zero variables every graded piece of positive degree is zero. -/
private theorem hilbertFunction_fin_zero_succ
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin 0) k)) (d : ℕ) :
    hilbertFunction I (d + 1) = 0 := by
  have hbot : homogeneousSubmodule (Fin 0) k (d + 1) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun p hp => ?_
    ext m
    rw [Subsingleton.elim m 0]
    simpa using ((mem_homogeneousSubmodule _ _).1 hp).coeff_eq_zero (d := 0) (by simp)
  change Module.finrank k ((homogeneousSubmodule (Fin 0) k (d + 1)).map
    (Ideal.Quotient.mkₐ k I.toIdeal).toLinearMap) = 0
  rw [hbot, Submodule.map_bot, finrank_bot]

/-- **Macaulay growth.** For a homogeneous ideal `I` of `k[x₀, …, xₙ₋₁]` over a field `k` (any
`n`, including `n = 0`), `d > 0` and a `d`-th Macaulay expansion `E` of `hilbertFunction I d`, the
next value `hilbertFunction I (d + 1)` is at most Macaulay's transform `E.successor`, that is
`h^⟨d⟩` for `h = hilbertFunction I d`. -/
theorem macaulay_growth (I : HomogeneousIdeal (homogeneousSubmodule (Fin n) k))
    (d : ℕ) (hd : 0 < d) (E : MacaulayExpansion d (hilbertFunction I d)) :
    hilbertFunction I (d + 1) ≤ E.successor := by
  rw [E.successor_eq_macaulayPow]
  clear E
  cases n with
  | zero => simp [hilbertFunction_fin_zero_succ]
  | succ n =>
    rw [hilbertFunction_eq_finrank_piece, hilbertFunction_eq_finrank_piece]
    exact MvPolynomial.finrank_piece_succ_le_macaulayPow n d hd k I.toIdeal

end MathlibExt.RingTheory.ProjectiveHilbertGrowth
