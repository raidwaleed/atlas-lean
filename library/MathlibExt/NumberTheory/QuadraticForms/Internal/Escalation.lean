/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.IntegralGram
public import MathlibExt.NumberTheory.QuadraticForms.Internal.InitialTriple
public import MathlibExt.NumberTheory.QuadraticForms.Internal.DependentExtension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Escalation to an extension with positive determinant

The escalation is due to M. Bhargava and J. Hanke, *Universal quadratic forms and the
290-Theorem*, preprint (2011).
-/

open Matrix

namespace NumberTheory.QuadraticForms.Internal

variable {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}

private theorem gram_three (hm : M.PosDef) (x y z : Fin n → ℤ)
    (a b c u v w : ℤ) (ha : pairing M x x = a) (hb : pairing M y y = b)
    (hc : pairing M z z = c) (hu : pairing M x y = u) (hv : pairing M x z = v)
    (hw : pairing M y z = w) :
    HasGram M ![x, y, z] !![a,u,v; u,b,w; v,w,c] := by
  have hyx := (pairing_symm hm y x).trans hu
  have hzx := (pairing_symm hm z x).trans hv
  have hzy := (pairing_symm hm z y).trans hw
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hu, hv, hw, hyx, hzx, hzy]

private theorem self_nonneg (hm : M.PosDef) (v : Fin n → ℤ) : 0 ≤ pairing M v v := by
  have h := hm.posSemidef.dotProduct_mulVec_nonneg (v · : _ → ℝ)
  rw [star_trivial] at h
  exact mul_nonneg (by norm_num) h

private theorem first_stage (hm : M.PosDef)
    (hi : ∀ v : Fin n → ℤ, ∃ z : ℤ, pairing M v v = 2 * (z : ℝ))
    (hsmall : ∀ t ∈ ([1, 2, 3, 5] : List ℕ), ∃ v, pairing M v v = 2 * (t : ℝ)) :
    ∃ S ∈ stages, ∃ F, HasGram M F S.T := by
  obtain ⟨x, hx⟩ := hsmall 1 (by simp)
  obtain ⟨y, hy⟩ := hsmall 2 (by simp)
  obtain ⟨p, hp⟩ := exists_pairing_int hm hi x y
  have h3 : thirdNorm p ∈ ([1, 2, 3, 5] : List ℕ) := by unfold thirdNorm; split <;> simp
  obtain ⟨z, hz⟩ := hsmall _ h3
  obtain ⟨u, hu⟩ := exists_pairing_int hm hi x z
  obtain ⟨v, hv⟩ := exists_pairing_int hm hi y z
  have hx' : pairing M x x = ((2 : ℤ) : ℝ) := by simpa using hx
  have hy' : pairing M y y = ((4 : ℤ) : ℝ) := by norm_num at hy ⊢; linarith
  have hz' : pairing M z z = ((2 * (thirdNorm p : ℤ) : ℤ) : ℝ) := by simpa using hz
  have hG : HasGram M ![x, y, z] (initialMatrix p u v) :=
    gram_three hm x y z _ _ _ _ _ _ hx' hy' hz' hp hu hv
  have hn : ∀ a, 0 ≤ a ⬝ᵥ initialMatrix p u v *ᵥ a := by
    intro a
    have h := self_nonneg hm (mix ![x,y,z] a)
    rw [hG.pairing_mix hm] at h
    exact_mod_cast h
  have h5 : (thirdNorm p : ℤ) ≤ 5 := by unfold thirdNorm; split <;> norm_num
  obtain ⟨S, hS, U, hU⟩ := initial_change p u v (by simpa using pairing_bound hm hx' hy' hp)
    (by linarith [pairing_bound hm hx' hz' hu]) (by linarith [pairing_bound hm hy' hz' hv]) hn
  exact ⟨S, hS, _, hG.change hm U _ hU⟩

private theorem switch_stage (hm : M.PosDef) (x y z : Fin n → ℤ)
    (hxx : pairing M x x = 2) (hxy : pairing M x y = 0) (hyy : pairing M y y = 4)
    (hzz : pairing M z z = 14) (hxz : pairing M x z = 0)
    (hyz : pairing M y z = 7 ∨ pairing M y z = -7) : ∃ F, HasGram M F stage4.T := by
  obtain ⟨u, huu, hxu, hyu⟩ : ∃ u, pairing M u u = 14 ∧ pairing M x u = 0 ∧
      pairing M y u = 7 := by
    rcases hyz with he | he
    · exact ⟨z, hzz, hxz, he⟩
    refine ⟨(-1 : ℤ) • z, ?_, ?_, ?_⟩
    · rw [pairing_smul, pairing_symm hm z, pairing_smul, hzz]; norm_num
    · rw [pairing_symm hm, pairing_smul, pairing_symm hm z, hxz]; norm_num
    · rw [pairing_symm hm, pairing_smul, pairing_symm hm z, he]; norm_num
  let r := u + (-2 : ℤ) • y
  have hrx : pairing M r x = 0 := by
    dsimp [r]
    rw [pairing_add, pairing_smul, pairing_symm hm u,
      pairing_symm hm y, hxu, hxy]; norm_num
  have hry : pairing M r y = -1 := by
    dsimp [r]; rw [pairing_add, pairing_smul, pairing_symm hm u, hyu, hyy]; norm_num
  have hru : pairing M r u = 0 := by
    dsimp [r]; rw [pairing_add, pairing_smul, huu, hyu]; norm_num
  have hrr : pairing M r r = 2 := by
    change pairing M (u + (-2 : ℤ) • y) r = 2
    rw [pairing_add, pairing_smul, pairing_symm hm u, pairing_symm hm y, hry, hru]; norm_num
  refine ⟨![x,r,y], gram_three hm x r y 2 2 4 0 0 (-1) ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals simp [hxx, hrr, hyy, hxy, hry, (pairing_symm hm x r).trans hrx]

private def HasExtension (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ S ∈ stages, ∃ A : Extension, S.admits A ∧ A.T.PosDef ∧ (∀ i, 2 ∣ A.T i i) ∧
    ∀ x w, ∃ v, pairing M v v = (A.value x w : ℝ)

private theorem fourth (hm : M.PosDef)
    (hi : ∀ v : Fin n → ℤ, ∃ z : ℤ, pairing M v v = 2 * (z : ℝ))
    (hs : ∀ S ∈ stages, ∃ v, pairing M v v = 2 * (S.test : ℝ))
    (S : Stage) (hS : S ∈ stages) (F : Fin 3 → Fin n → ℤ) (hF : HasGram M F S.T) :
    HasExtension M ∨ (S.T 1 1 = 4 ∧ ∃ G, HasGram M G stage4.T) := by
  obtain ⟨z, hz⟩ := hs S hS
  choose b hb using fun i => exists_pairing_int hm hi (F i) z
  let A := Extension.mk S.T b S.test
  obtain ⟨hd, he⟩ := Stage.det_even hS
  have ht := hF.posDef hm hd.ne'
  have hz' : pairing M z z = 2 * ((S.test : ℤ) : ℝ) := by simpa using hz
  have embed : ∀ x w, ∃ v, pairing M v v = (A.value x w : ℝ) :=
    fun x w => ⟨_, hF.extend hm z b _ hz' hb x w⟩
  have hn : 0 ≤ A.discriminant := by
    apply A.discriminant_nonneg hd
    intro x w
    obtain ⟨v, hv⟩ := embed x w
    have hv' := self_nonneg hm v
    rw [hv] at hv'
    exact_mod_cast hv'
  rcases hn.eq_or_lt with h | h
  · have hbnd : ∀ i, b i ^ 2 ≤ 2 * (S.test : ℤ) * S.T i i := by
      intro i
      have hz'' : pairing M z z = ((2 * (S.test : ℤ) : ℤ) : ℝ) := by simpa using hz
      rw [mul_comm]
      exact pairing_bound hm (hF i i) hz'' (hb i)
    obtain ⟨a, c, d, t, w, v⟩ := Stage.singular hS b ht.isHermitian.isSymm h.symm
      (hbnd 0) (hbnd 1)
    right
    refine ⟨d, switch_stage hm (F 0) (F 1) z ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp [hF 0 0, a]
    · simp [hF 0 1, c]
    · simp [hF 1 1, d]
    · rw [hz, t]; norm_num
    · simp [hb 0, w]
    · rcases v with v | v <;> simp [hb 1, v]
  · exact Or.inl ⟨S, hS, A, ⟨rfl, rfl, h⟩, ht, he, embed⟩

/- Suppose `M` is positive definite and its self-pairings on integral vectors are even
integers. If these include twice each of 1, 2, 3, 5 and the test norms, a listed stage admits
an extension with positive definite even-diagonal ternary part whose values occur among those
self-pairings. -/
public theorem findExtension (hm : M.PosDef)
    (hi : ∀ v : Fin n → ℤ, ∃ z : ℤ, pairing M v v = 2 * (z : ℝ))
    (hsmall : ∀ t ∈ ([1, 2, 3, 5] : List ℕ), ∃ v, pairing M v v = 2 * (t : ℝ))
    (hs : ∀ S ∈ stages, ∃ v, pairing M v v = 2 * (S.test : ℝ)) :
    ∃ S ∈ stages, ∃ A : Extension, S.admits A ∧ A.T.PosDef ∧ (∀ i, 2 ∣ A.T i i) ∧
      ∀ x w, ∃ v, pairing M v v = (A.value x w : ℝ) := by
  obtain ⟨S, hS, F, hF⟩ := first_stage hm hi hsmall
  rcases fourth hm hi hs S hS F hF with h | ⟨_, G, hG⟩
  · exact h
  have h4 : stage4 ∈ stages := by
    unfold stages
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  rcases fourth hm hi hs stage4 h4 G hG with h | ⟨bad, _⟩
  · exact h
  · exact absurd bad (by decide +kernel : stage4.T 1 1 ≠ 4)

end NumberTheory.QuadraticForms.Internal
