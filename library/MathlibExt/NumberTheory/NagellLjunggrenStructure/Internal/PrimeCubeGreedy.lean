/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

noncomputable section
open Finset Module

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

variable {R D E ι : Type*} [Field R] [AddCommGroup D] [Module R D] [Module.Finite R D]
  [AddCommGroup E] [Module R E] [Neg ι]

-- If a nonzero vector in the kernel is detected by a phase form, imposing
-- that form costs no part of the evaluation image.
omit [Module.Finite R D] in
private theorem preserve_range (Y : D →ₗ[R] E) (U : Submodule R D) (f : D →ₗ[R] R)
    {v : D} (hv : v ∈ U) (hY : Y v = 0) (hf : f v ≠ 0) :
    (Y.domRestrict U).range ≤ (Y.domRestrict (U ⊓ f.ker)).range := by
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨x.val - (f x.val / f v) • v, U.sub_mem x.prop (U.smul_mem _ hv), ?_⟩, ?_⟩
  · apply LinearMap.mem_ker.mpr
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hf, sub_self]
  · change Y (x.val - (f x.val / f v) • v) = Y x.val
    rw [map_sub, map_smul, hY, smul_zero, sub_zero]

private theorem greedy_aux (Y : D →ₗ[R] E) (L : ι → D →ₗ[R] R)
    (hneg : ∀ i v, L (-i) v = -L i v) (hne : ∀ i : ι, i ≠ -i)
    (hsep : ∀ v, v ≠ 0 → ∃ i, L i v ≠ 0) {s : ℕ} (hs : 2 * s ≤ finrank R D) :
    ∃ (S : Finset ι) (U : Submodule R D), 2 * s ≤ S.card ∧
      (∀ i ∈ S, ∀ e ∈ U, L i e = 0) ∧ finrank R D ≤ finrank R U + s ∧
      (Y.range ≤ (Y.domRestrict U).range ∨ Function.Injective (Y.domRestrict U)) := by
  classical
  induction s with
  | zero =>
    refine ⟨∅, ⊤, by simp, by simp, by simp, Or.inl ?_⟩
    rw [LinearMap.range_domRestrict, Submodule.map_top]
  | succ s ih =>
    obtain ⟨S, U, hS, hL, hdim, hgood⟩ := ih (by omega)
    have hex : ∃ v ∈ U, v ≠ 0 ∧ (Y v = 0 ∨ Function.Injective (Y.domRestrict U)) := by
      by_cases hi : Function.Injective (Y.domRestrict U)
      · have : Nontrivial U := nontrivial_of_finrank_pos (by omega : 0 < finrank R U)
        obtain ⟨v, hv⟩ := exists_ne (0 : U)
        exact ⟨v, v.prop, fun h => hv (Subtype.ext h), Or.inr hi⟩
      · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at hi
        push Not at hi
        obtain ⟨v, hy, hv⟩ := hi
        exact ⟨v, v.prop, fun h => hv (Subtype.ext h), Or.inl hy⟩
    obtain ⟨v, hvU, hv, hvY⟩ := hex
    obtain ⟨i, hi⟩ := hsep v hv
    have hiS : i ∉ S := fun h => hi (hL i h v hvU)
    have hnegS : -i ∉ S := by
      intro h
      exact hi (by simpa [hneg] using hL (-i) h v hvU)
    refine ⟨insert i (insert (-i) S), U ⊓ (L i).ker, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem (by simp [hne i, hiS]), card_insert_of_notMem hnegS]
      omega
    · intro j hj e he
      rcases mem_insert.mp hj with rfl | hj
      · exact he.2
      rcases mem_insert.mp hj with rfl | hj
      · rw [hneg, show L i e = 0 from he.2, neg_zero]
      exact hL j hj e he.1
    · have hr := (L i).range.finrank_le
      rw [finrank_self] at hr
      have hk := (L i).finrank_range_add_finrank_ker
      have hsu := U.finrank_sup_add_finrank_inf_eq (L i).ker
      have hsup := (U ⊔ (L i).ker).finrank_le
      omega
    · by_cases hin : Function.Injective (Y.domRestrict U)
      · right
        intro a b h
        have he : (⟨a.val, a.prop.1⟩ : U) = ⟨b.val, b.prop.1⟩ := hin h
        exact Subtype.ext (congrArg (fun x : U => x.val) he)
      · exact Or.inl ((hgood.resolve_right hin).trans
          (preserve_range Y U (L i) hvU (hvY.resolve_right hin) hi))

public theorem greedy_selection (Y : D →ₗ[R] E) (L : ι → D →ₗ[R] R)
    (hneg : ∀ i v, L (-i) v = -L i v) (hne : ∀ i : ι, i ≠ -i)
    (hsep : ∀ v, v ≠ 0 → ∃ i, L i v ≠ 0) {s : ℕ} (hs : 2 * s ≤ finrank R D) :
    ∃ (S : Finset ι) (U : Submodule R D), 2 * s ≤ S.card ∧
      (∀ i ∈ S, ∀ e ∈ U, L i e = 0) ∧
      min (finrank R Y.range) s ≤ finrank R (Y.domRestrict U).range := by
  obtain ⟨S, U, hS, hU, hdim, hr | hi⟩ := greedy_aux Y L hneg hne hsep hs
  · exact ⟨S, U, hS, hU, (min_le_left _ _).trans (Submodule.finrank_mono hr)⟩
  · refine ⟨S, U, hS, hU, ?_⟩
    rw [LinearMap.finrank_range_of_inj hi]
    omega

public theorem select_preimages [Fintype R] (Y : D →ₗ[R] E) (U : Submodule R D) :
    ∃ V : Finset D, (∀ e ∈ V, e ∈ U) ∧ Set.InjOn Y (V : Set D) ∧
      V.card = Fintype.card R ^ finrank R (Y.domRestrict U).range := by
  classical
  let T := Y.domRestrict U
  let V := T.range
  let e : V ≃ (Fin (finrank R V) → R) := (finBasis R V).equivFun.toEquiv
  let : Fintype V := Fintype.ofEquiv _ e.symm
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice (fun y : V => LinearMap.mem_range.mp y.prop)
  let g (y : V) := (f y).val
  have hg (y : V) : Y (g y) = y.val := hf y
  have hi : Function.Injective g := by
    intro u v he
    apply Subtype.ext
    rw [← hg, ← hg, he]
  refine ⟨univ.image g, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨y, -, rfl⟩ := mem_image.mp he
    exact (f y).prop
  · intro u hu v hv he
    obtain ⟨a, -, rfl⟩ := mem_image.mp hu
    obtain ⟨b, -, rfl⟩ := mem_image.mp hv
    rw [hg, hg] at he
    exact congrArg g (Subtype.ext he)
  · rw [card_image_of_injective _ hi, card_univ, Fintype.card_congr e,
      Fintype.card_fun, Fintype.card_fin]

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
