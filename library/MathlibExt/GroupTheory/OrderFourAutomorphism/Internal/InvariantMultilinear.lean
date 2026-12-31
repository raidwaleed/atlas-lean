/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.GroupWithZero.Subgroup
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Nat.Log

/-!
# Invariant subgroups on which an equivariant multilinear map is small

Let a group `B` act on a finite abelian group `V` and an abelian group `F`, and let
`f : V × ⋯ × V → F` be `B`-equivariant and multilinear. If `f` takes values in a `B`-invariant
subgroup `F₁` on a subgroup of `V` of index `n`, it does so on a `B`-invariant subgroup of index
bounded in terms of `n` and the number of arguments (`exists_invariant`). The sum of the translates
of a subgroup of index `n` is a sum of at most `log₂ n + 1` translates, and the arguments are made
invariant one at a time.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.InvariantMultilinear

open scoped Pointwise

variable {B V F : Type*} [Group B] [AddCommGroup V] [DistribMulAction B V] [AddCommGroup F]
  [DistribMulAction B F]

private theorem index_iInf_smul_le (s : Finset B) (S : AddSubgroup V) :
    (⨅ b ∈ s, b • S).index ≤ S.index ^ s.card := by
  rw [iInf_subtype']
  exact (AddSubgroup.index_iInf_le _).trans_eq (by simp [AddSubgroup.index_smul])

/-- **Few translates suffice.** Let `V` be finite. For a subgroup `S` of `V`, some finite set of at
most `log₂ |V : S| + 1` elements of `B`, one of them `1`, is such that the sum of the translates of
`S` by its elements contains every translate of `S`. -/
private theorem exists_finset [Finite V] (S : AddSubgroup V) :
    ∃ s : Finset B, s.card ≤ Nat.log 2 S.index + 1 ∧ 1 ∈ s ∧ ∀ b : B, b • S ≤ ⨆ c ∈ s, c • S := by
  classical
  have key (T : AddSubgroup V) : ∃ s : Finset B, 2 ^ s.card ≤ T.index ∧
      ∀ b : B, b • S ≤ T ⊔ ⨆ c ∈ s, c • S := by
    induction hn : T.index using Nat.strong_induction_on generalizing T with
    | _ n ih =>
      subst hn
      have hT : T.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
      by_cases h : ∀ b : B, b • S ≤ T
      · exact ⟨∅, Nat.one_le_iff_ne_zero.mpr hT, fun b => le_sup_of_le_left (h b)⟩
      push Not at h
      obtain ⟨b, hb⟩ := h
      have hm := AddSubgroup.relIndex_mul_index (le_sup_left : T ≤ T ⊔ b • S)
      have hr : 2 ≤ T.relIndex (T ⊔ b • S) := (Nat.two_le_iff _).mpr ⟨left_ne_zero_of_mul (hm ▸ hT),
        fun he => hb (le_sup_right.trans (AddSubgroup.relIndex_eq_one.mp he))⟩
      have hi := Nat.mul_le_mul_right (T ⊔ b • S).index hr
      obtain ⟨s, hs, hs'⟩ := ih (T ⊔ b • S).index (by omega) _ rfl
      refine ⟨insert b s, ?_, fun c => (hs' c).trans_eq (by rw [Finset.iSup_insert, sup_assoc])⟩
      have := Nat.pow_le_pow_right two_pos (Finset.card_insert_le b s)
      rw [pow_succ] at this
      omega
  obtain ⟨s, hs, hs'⟩ := key S
  refine ⟨insert 1 s, (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ (Nat.le_log_of_pow_le one_lt_two hs)), Finset.mem_insert_self _ _,
    fun b => (hs' b).trans_eq (by rw [Finset.iSup_insert, one_smul])⟩

private theorem smul_mem_iSup_smul {S : AddSubgroup V} {s : Finset B}
    (hs : ∀ b : B, b • S ≤ ⨆ c ∈ s, c • S) (b : B) :
    ∀ x ∈ ⨆ c ∈ s, c • S, b • x ∈ ⨆ c ∈ s, c • S := by
  change ⨆ c ∈ s, c • S ≤ (⨆ c ∈ s, c • S).comap (DistribSMul.toAddMonoidHom V b)
  refine iSup₂_le fun c _ y hy => hs (b * c) ?_
  rw [mul_smul]
  exact AddSubgroup.smul_mem_pointwise_smul y b _ hy

/-- The index bound in `exists_invariant`, for a subgroup of index `n` and `j` arguments. -/
def bound (n : ℕ) : ℕ → ℕ
  | 0 => n
  | j + 1 => bound n j ^ (Nat.log 2 (bound n j) + 1)

private theorem bound_pos {n : ℕ} (hn : 0 < n) : ∀ j, 0 < bound n j
  | 0 => hn
  | j + 1 => Nat.pow_pos (bound_pos hn j)

/-- **Invariant subgroups.** Let `V` be finite, and let `f` be a `B`-equivariant multilinear map of
`k` arguments from `V` to `F`. If `f` takes values in a `B`-invariant subgroup `F₁` on a subgroup
`S`, it does so on a `B`-invariant subgroup of index at most `bound S.index k`. -/
theorem exists_invariant [Finite V] {k : ℕ}
    (f : MultilinearMap (RingHom.id ℤ) (fun _ : Fin k => V) F)
    (hf : ∀ (b : B) (v : Fin k → V), f (fun i => b • v i) = b • f v) (F₁ : AddSubgroup F)
    (hF₁ : ∀ b : B, ∀ x ∈ F₁, b • x ∈ F₁) (S : AddSubgroup V)
    (hS : ∀ v : Fin k → V, (∀ i, v i ∈ S) → f v ∈ F₁) :
    ∃ M : AddSubgroup V, (∀ b : B, ∀ x ∈ M, b • x ∈ M) ∧ M.index ≤ bound S.index k ∧
      ∀ v : Fin k → V, (∀ i, v i ∈ M) → f v ∈ F₁ := by
  classical
  have hS0 : 0 < S.index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have claim : ∀ j ≤ k, ∃ M S' : AddSubgroup V, (∀ b : B, ∀ x ∈ M, b • x ∈ M) ∧ S' ≤ M ∧
      S'.index ≤ bound S.index j ∧ ∀ v : Fin k → V,
        (∀ i : Fin k, ((i : ℕ) < j → v i ∈ M) ∧ (j ≤ (i : ℕ) → v i ∈ S')) → f v ∈ F₁ := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨⊤, S, fun _ _ _ => AddSubgroup.mem_top _, le_top, le_rfl,
        fun v hv => hS v fun i => (hv i).2 (Nat.zero_le _)⟩
    | succ j ih =>
      intro hj
      obtain ⟨M, S', hM, hSM, hSi, hP⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨s, hs, h1s, hsS⟩ := exists_finset (B := B) S'
      refine ⟨⨆ b ∈ s, b • S', ⨅ b ∈ s, b • S', smul_mem_iSup_smul hsS,
        (iInf₂_le 1 h1s).trans (hsS 1), ?_, fun v hv => ?_⟩
      · exact (index_iInf_smul_le s S').trans ((Nat.pow_le_pow_left hSi _).trans
          (Nat.pow_le_pow_right (bound_pos hS0 j)
            (hs.trans (Nat.succ_le_succ (Nat.log_mono_right hSi)))))
      · let j' : Fin k := ⟨j, hj⟩
        have hMle : ⨆ b ∈ s, b • S' ≤ M := iSup₂_le fun b _ => by
          rintro _ ⟨y, hy, rfl⟩
          exact hM b y (hSM hy)
        have htr : ⨆ b ∈ s, b • S' ≤ F₁.comap (f.toLinearMap v j').toAddMonoidHom := by
          refine iSup₂_le fun b hb x hx => ?_
          change f (Function.update v j' x) ∈ F₁
          have h1 : f (Function.update v j' x) = b • f fun i => b⁻¹ • Function.update v j' x i := by
            simp only [← hf, smul_inv_smul]
          rw [h1]
          refine hF₁ b _ (hP _ fun i => ⟨fun hi => ?_, fun hi => ?_⟩)
          · rw [Function.update_of_ne (fun he => hi.ne (congrArg Fin.val he))]
            exact hM _ _ (hMle ((hv i).1 (Nat.lt_succ_of_lt hi)))
          · by_cases he : i = j'
            · rw [he, Function.update_self]
              exact AddSubgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx
            · rw [Function.update_of_ne he]
              exact AddSubgroup.mem_pointwise_smul_iff_inv_smul_mem.mp
                ((iInf₂_le b hb : _ ≤ b • S') ((hv i).2 (hi.lt_of_ne fun h => he (Fin.ext h.symm))))
        have h2 : f (Function.update v j' (v j')) ∈ F₁ := htr ((hv j').1 (Nat.lt_succ_self j))
        rwa [Function.update_eq_self] at h2
  obtain ⟨M, S', hM, hSM, hSi, hP⟩ := claim k le_rfl
  refine ⟨M, hM, ?_, fun v hv => hP v fun i => ⟨fun _ => hv i, fun hi => absurd i.2 (by omega)⟩⟩
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite)
    (AddSubgroup.index_dvd_of_le hSM)).trans hSi

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.InvariantMultilinear
