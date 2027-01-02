/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Lagrange

/-!
# Spanning a Lie algebra with nondegenerate Killing form by brackets in two elements

Let `L` be a finite-dimensional Lie algebra with nondegenerate Killing form over an
algebraically closed field of characteristic zero. There exist `x y : L` such that the
positive iterates of `ad x` applied to `y` and their pairwise brackets span `L`.

Choose a Cartan element `x` on which the nonzero roots take distinct nonzero values.
For each such root choose a nonzero root vector, and let `y` be their sum. The span of the
iterates contains the corresponding root spaces. Brackets of opposite root spaces recover
the Cartan subalgebra.
-/

open LieAlgebra LieModule LieAlgebra.IsKilling Set

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Successive brackets with `x`, starting with `⁅x, y⁆`. -/
@[expose] public def adBrackets (x y : L) : ℕ → L
  | 0 => ⁅x, y⁆
  | n + 1 => ⁅x, adBrackets x y n⁆

/-- The positive adjoint iterates of `y` by `x` and their pairwise brackets. -/
@[expose] public def adBracketFamily (x y : L) : ℕ ⊕ ℕ × ℕ → L
  | .inl n => adBrackets x y n
  | .inr (i, j) => ⁅adBrackets x y i, adBrackets x y j⁆

private lemma separate_forms {V ι : Type*} [AddCommGroup V] [Module K V]
    [Infinite K] [Finite ι] (f : ι → V →ₗ[K] K) (hf : Function.Injective f)
    (hne : ∀ i, f i ≠ 0) :
    ∃ x, Function.Injective (fun i => f i x) ∧ ∀ i, f i x ≠ 0 := by
  have hg : ∀ i, Sum.elim f (fun p : {p : ι × ι // p.1 ≠ p.2} => f p.1.1 - f p.1.2) i ≠ 0 := by
    rintro (i | ⟨p, hp⟩)
    exacts [hne i, sub_ne_zero.mpr (hf.ne hp)]
  obtain ⟨x, hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists _ fun i =>
    DFunLike.ne_iff.mp (hg i)
  exact ⟨x, fun i j hij => by_contra fun h => hx (.inr ⟨(i, j), h⟩) (sub_eq_zero.mpr hij),
    fun i => hx (.inl i)⟩

private lemma eigenvector_mem_span {ι : Type*} [Fintype ι] (x : L) (e : ι → L) (a : ι → K)
    (he : ∀ i, ⁅x, e i⁆ = a i • e i) (ha : Function.Injective a) (ha₀ : ∀ i, a i ≠ 0)
    (i : ι) : e i ∈ Submodule.span K (range (adBrackets x (∑ j, e j))) := by
  classical
  obtain ⟨p, hp⟩ := (Polynomial.exists_eval_eq_iff a (Pi.single i (a i)⁻¹)).mpr
    fun _ _ h => congrArg _ (ha h)
  have hp' (j : ι) : Polynomial.aeval (ad K L x) p (e j) = p.eval (a j) • e j :=
    Module.End.aeval_apply_of_mem_apply_eq_smul (he j)
  have h : Polynomial.aeval (ad K L x) p ⁅x, ∑ j, e j⁆ ∈
      Submodule.span K (range (adBrackets x (∑ j, e j))) := by
    refine p.aeval_apply_smul_mem_of_le_comap (Submodule.subset_span (mem_range_self 0)) _
      (Submodule.span_le.mpr ?_)
    rintro _ ⟨n, rfl⟩
    exact Submodule.subset_span (mem_range_self (n + 1))
  simpa [lie_sum, he, hp', hp, Pi.single_apply, ha₀] using h

private lemma bracket_mem_family (x y : L) {u v : L}
    (hu : u ∈ Submodule.span K (range (adBrackets x y)))
    (hv : v ∈ Submodule.span K (range (adBrackets x y))) :
    ⁅u, v⁆ ∈ Submodule.span K (range (adBracketFamily x y)) := by
  have h := Submodule.apply_mem_map₂ (toEnd K L L : L →ₗ[K] L →ₗ[K] L) hu hv
  rw [Submodule.map₂_span_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  exact ⟨.inr (i, j), rfl⟩

variable [CharZero K] [FiniteDimensional K L] [IsKilling K L]

private lemma span_family_of_roots (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    [IsTriangularizable K H L] (x y : L)
    (h : ∀ α : Weight K H L, α.IsNonZero →
      (rootSpace H α).toSubmodule ≤ Submodule.span K (range (adBrackets x y))) :
    Submodule.span K (range (adBracketFamily x y)) = ⊤ := by
  have hle : Submodule.span K (range (adBrackets x y)) ≤
      Submodule.span K (range (adBracketFamily x y)) := by
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨.inl i, rfl⟩
  rw [eq_top_iff, ← LieSubmodule.top_toSubmodule (L := H),
    ← cartan_sup_iSup_rootSpace_eq_top H, LieSubmodule.sup_toSubmodule,
    ← biSup_corootSubmodule_eq_cartan H]
  simp only [LieSubmodule.iSup_toSubmodule, sup_le_iff, iSup_le_iff]
  refine ⟨fun α hα z hz => ?_, fun α hα => (h α hα).trans hle⟩
  obtain ⟨w, hw, rfl⟩ := (LieSubmodule.mem_map _).mp hz
  have hs := (mem_corootSpace (α : H → K)).mp hw
  refine Submodule.span_le.mpr ?_ hs
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact bracket_mem_family x y (h α hα hu) (h (-α) (Weight.isNonZero_neg.mpr hα) hv)

/-- In a finite-dimensional Lie algebra with nondegenerate Killing form over an algebraically
closed field of characteristic zero, two elements suffice even when only the positive adjoint
iterates and their pairwise brackets are used to span the space. -/
public theorem exists_span_adBracketFamily (K L : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L] :
    ∃ x y : L, Submodule.span K (range (adBracketFamily x y)) = ⊤ := by
  classical
  obtain ⟨z, hz⟩ := exists_isCartanSubalgebra_engel K L
  let H := LieSubalgebra.engel K z
  let : H.IsCartanSubalgebra := hz
  let ι := {α : Weight K H L // α.IsNonZero}
  let f : ι → H →ₗ[K] K := fun α => α.val
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (Weight.ext fun x =>
    LinearMap.congr_fun h x)
  obtain ⟨x, hx, hx₀⟩ := separate_forms f hf fun i => Weight.coe_toLinear_ne_zero_iff.mpr i.2
  choose e he he₀ using fun i : ι => i.val.exists_ne_zero
  refine ⟨x, ∑ i, e i, span_family_of_roots H x _ fun α hα => ?_⟩
  let i : ι := ⟨α, hα⟩
  rw [toSubmodule_rootSpace_eq_span α hα (e i) (he₀ i) (he i),
    Submodule.span_singleton_le_iff_mem]
  exact eigenvector_mem_span x.val e (fun j => f j x)
    (fun j => lie_eq_smul_of_mem_rootSpace (he j) x) hx hx₀ i

end LieAlgebra
