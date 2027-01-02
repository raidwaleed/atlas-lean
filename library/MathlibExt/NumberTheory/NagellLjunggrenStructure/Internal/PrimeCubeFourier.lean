/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeCubeBreaks
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FieldSimp

noncomputable section
open Finset Module

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

variable {p l : ℕ} [Fact p.Prime] [Fact l.Prime] {k : Type*} [Field k] [Algebra (ZMod l) k]

@[expose] public def fourierMap (p l : ℕ) [NeZero p] {k : Type*} [Field k] [Algebra (ZMod l) k]
    (ξ : k) : code p l →ₗ[ZMod l] k where
  toFun := fourier ξ
  map_add' := by
    intro e f
    simp [fourier, add_mul, sum_add_distrib]
  map_smul' := by
    intro c e
    simp [fourier, Algebra.smul_def, mul_assoc, mul_sum]

-- Dilation of the exponents preserves the code, since it acts simultaneously
-- on the two parameters of each generating sign word.
private theorem dilate_mem (g : Idx p) (e : code p l) :
    (fun i => e.val (i / g)) ∈ code p l := by
  obtain ⟨e, he⟩ := e
  change (fun i => e (i / g)) ∈ code p l
  unfold code at he ⊢
  induction he using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, b, hab, rfl⟩ := hw
    refine Submodule.subset_span ⟨a * g, b * g, ?_, ?_⟩
    · rw [Units.val_mul, Units.val_mul, ← add_mul]
      exact mul_ne_zero hab (Units.ne_zero _)
    · funext i
      simp only [signWord, div_div_eq_mul_div]
  | zero => exact Submodule.zero_mem _
  | add x y _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul c x _ h => exact Submodule.smul_mem _ c h

private def dilate (p l : ℕ) (g : Idx p) [Fact p.Prime] [Fact l.Prime] :
    Module.End (ZMod l) (code p l) where
  toFun e := ⟨_, dilate_mem g e⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private theorem eval_dilate {ξ : k} (hξ : IsPrimitiveRoot ξ p) (g : Idx p) (e : code p l) :
    fourier ξ (dilate p l g e) = fourier (ξ ^ (g : ZMod p).val) e := by
  unfold fourier
  rw [← Equiv.sum_comp (Equiv.mulRight g)]
  apply sum_congr rfl
  intro i _
  change algebraMap (ZMod l) k (e.val (i * g / g)) * ξ ^ ((↑(i * g) : ZMod p).val) = _
  rw [mul_div_cancel_right, Units.val_mul, ZMod.val_mul, ← pow_mul, mul_comm (g : ZMod p).val]
  exact congrArg (_ * ·) (pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hξ.pow_eq_one)

-- The nontrivial Fourier evaluations are jointly injective: use powers one
-- through p-1 in the transposed Vandermonde system.
public theorem fourier_separates {ξ : k} (hξ : IsPrimitiveRoot ξ p) {e : code p l}
    (h : ∀ g : Idx p, fourier (ξ ^ (g : ZMod p).val) e = 0) : e = 0 := by
  let b : Fin (p - 1) ≃ Idx p := (Fintype.equivFinOfCardEq (ZMod.card_units p)).symm
  let f (i : Fin (p - 1)) := ξ ^ (b i : ZMod p).val
  let v (i : Fin (p - 1)) := algebraMap (ZMod l) k (e.val (b i)) * f i
  have hf : Function.Injective f := by
    intro i j he
    exact b.injective (Units.ext (ZMod.val_injective _
      (hξ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) he)))
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro i
    have hi : i.val + 1 < p := by omega
    let u := ZMod.unitOfCoprime (i.val + 1) (Nat.coprime_of_lt_prime (by omega) hi Fact.out).symm
    specialize h u
    unfold fourier at h
    rw [← b.sum_comp] at h
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro j _
    have hu : (u : ZMod p).val = i.val + 1 := by
      rw [show (u : ZMod p) = (↑(i.val + 1) : ZMod p) from ZMod.coe_unitOfCoprime _ _,
        ZMod.val_natCast_of_lt hi]
    rw [hu, pow_right_comm ξ (i.val + 1), pow_succ' (ξ ^ (b j : ZMod p).val), ← mul_assoc]
  apply Subtype.ext
  funext a
  obtain ⟨i, rfl⟩ := b.surjective a
  have hzero : algebraMap (ZMod l) k (e.val (b i)) * f i = 0 := congrFun hv i
  exact (map_eq_zero_iff _ (algebraMap (ZMod l) k).injective).mp
    ((mul_eq_zero.mp hzero).resolve_right (pow_ne_zero _ (hξ.ne_zero (Fact.out : p.Prime).ne_zero)))

-- Pull the characteristic polynomial back through jointly separating maps.
private theorem orbit_bound {R M N ι : Type*} [Field R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (T : Module.End R M) (F : Module.End R N) (E : ι → M →ₗ[R] N)
    (hsep : ∀ e, (∀ i, E i e = 0) → e = 0)
    (hcomm : ∀ i e, E i (T e) = F (E i e)) (e : M) :
    ¬LinearIndependent R (fun j : Fin (finrank R N + 1) => (T ^ j.val) e) := by
  intro hlin
  have hpow (i : ι) (j : ℕ) : E i ((T ^ j) e) = (F ^ j) (E i e) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hcomm, ih]
  have hz : ∑ j : Fin (finrank R N + 1), F.charpoly.coeff j.val • (T ^ j.val) e = 0 := by
    apply hsep
    intro i
    simp only [map_sum, map_smul, hpow]
    have h := F.aeval_self_charpoly
    rw [Polynomial.aeval_eq_sum_range, F.charpoly_natDegree,
      ← Fin.sum_univ_eq_sum_range] at h
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] using
      congrArg (fun A : Module.End R N => A (E i e)) h
  have h := Fintype.linearIndependent_iff.mp hlin (fun j => F.charpoly.coeff j.val) hz
    (Fin.last (finrank R N))
  rw [Fin.val_last, ← F.charpoly_natDegree, F.charpoly_monic.coeff_natDegree] at h
  exact one_ne_zero h

private theorem frobenius_dilate {ξ : k} (g : Idx p) (hg : (g : ZMod p) = l) (e : code p l)
    (hξ : IsPrimitiveRoot ξ p) :
    fourier ξ (dilate p l g e) = FiniteField.frobeniusAlgHom (ZMod l) k (fourier ξ e) := by
  rw [eval_dilate hξ, hg, ZMod.val_natCast, pow_eq_pow_of_modEq (Nat.mod_modEq l p) hξ.pow_eq_one]
  unfold fourier
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul, AlgHom.commutes, map_pow, FiniteField.frobeniusAlgHom_apply, ZMod.card]

-- A small evaluation image would give a low-degree annihilator of dilation
-- by l, contrary to the triangular minor on its orbit.
public theorem fourier_large {ξ : k} (hξ : IsPrimitiveRoot ξ p) (hp : 29 ≤ p)
    (hl : 3 ≤ l) (hlp : l < p) :
    p < 2 * l ^ finrank (ZMod l) (LinearMap.range (fourierMap p l ξ)) := by
  let y := fourierMap p l ξ
  let V := LinearMap.range y
  let g := ZMod.unitOfCoprime l (Nat.coprime_of_lt_prime (by omega) hlp Fact.out).symm
  have hg : (g : ZMod p) = l := ZMod.coe_unitOfCoprime ..
  let T := dilate p l g
  let Φ := (FiniteField.frobeniusAlgHom (ZMod l) k).toLinearMap
  have hΦ : ∀ x ∈ V, Φ x ∈ V := by
    rintro _ ⟨e, rfl⟩
    exact ⟨T e, frobenius_dilate g hg e hξ⟩
  let F : Module.End (ZMod l) V := Φ.restrict hΦ
  let E (i : Idx p) : code p l →ₗ[ZMod l] V := y.rangeRestrict.comp (dilate p l i)
  have hsep (e) (h : ∀ i, E i e = 0) : e = 0 := by
    apply fourier_separates hξ
    intro i
    rw [← eval_dilate hξ]
    exact congrArg Subtype.val (h i)
  have hcomm (i e) : E i (T e) = F (E i e) := by
    apply Subtype.ext
    change fourier ξ (dilate p l i (T e)) = Φ (fourier ξ (dilate p l i e))
    rw [← show fourier ξ (T (dilate p l i e)) = Φ (fourier ξ (dilate p l i e)) from
      frobenius_dilate g hg _ hξ]
    congr 1
    apply Subtype.ext
    funext j
    change e.val (j / i / g) = e.val (j / g / i)
    rw [div_right_comm]
  let w : code p l := ⟨fun j => (signWord 1 1 j : ZMod l), by
    refine Submodule.subset_span ⟨1, 1, ?_, rfl⟩
    rw [Units.val_one, one_add_one_eq_two]
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))
    omega⟩
  have hw (i : ℕ) : ((T ^ i) w).val = fun j => (signWord (g ^ i) (g ^ i) j : ZMod l) := by
    induction i with
    | zero => simp [w]
    | succ i ih =>
      rw [pow_succ' T, mul_apply_eq_comp]
      funext j
      change ((T ^ i) w).val (j / g) = _
      rw [ih, pow_succ g]
      simp only [signWord, div_div_eq_mul_div]
  by_contra! hbad
  have hp' := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hn (i : Fin (finrank (ZMod l) V + 1)) : 2 * l ^ i.val < p := by
    have hle := Nat.pow_le_pow_right (by omega : 0 < l) (Nat.le_of_lt_succ i.isLt)
    have := Nat.odd_iff.mp hp'
    change 2 * l ^ finrank (ZMod l) V ≤ p at hbad
    omega
  apply orbit_bound T F E hsep hcomm w
  apply LinearIndependent.of_comp (code p l).subtype
  simpa only [Function.comp_def, Submodule.subtype_apply, hw] using orbit_independent hl hn g hg

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
