/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.SystemsBiology
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace WantedExt.Biology.PerturbedLaplacianInverseWanted

open Matrix ProbabilityTheory MathlibExt.Biology.Dynamics.SystemsBiology
open scoped BigOperators

/-- A strongly connected column-convention Laplacian agreeing with `P` outside row `j`
and column `i`. -/
def IsCofactorCompletion {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (i j : ι)
    (H : Matrix ι ι ℝ) : Prop :=
  IsRateMatrix Hᵀ ∧ IsIrreducible Hᵀ ∧
    ∀ a b, a ≠ j → b ≠ i → H a b = P a b

/-- A strongly connected column-convention Laplacian on the original vertices and one
additional vertex `none`, with original block `P`. Outgoing edges from `none` are
permitted, subject to strong connectivity. -/
def IsPerturbationExtension {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ)
    (K : Matrix (Option ι) (Option ι) ℝ) : Prop :=
  IsRateMatrix Kᵀ ∧ IsIrreducible Kᵀ ∧
    ∀ a b, K (some a) (some b) = P a b

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- General M-matrix nonpositivity: for any nonsingular `P = L - diagonal δ` with `IsRateMatrix Lᵀ`
and `δ ≥ 0`, every entry of `P⁻¹` is nonpositive. -/
private lemma inverse_entry_nonpos
    (L P : Matrix ι ι ℝ) (δ : ι → ℝ) (hL : IsRateMatrix Lᵀ)
    (hδ : ∀ i, 0 ≤ δ i) (hP : P = L - diagonal δ) (hnonsingular : IsUnit P)
    (i j : ι) : (P⁻¹) i j ≤ 0 := by
  by_contra hlt
  push Not at hlt
  have : Nonempty ι := ⟨i⟩
  let y : ι → ℝ := fun b => -(P⁻¹) i b
  have hyP : Pᵀ *ᵥ y = -Pi.single i (1 : ℝ) := by
    have hPinv : P⁻¹ * P = 1 :=
      Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hnonsingular)
    ext b
    simp only [y, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib, Pi.single_apply]
    have hmul := congrFun (congrFun hPinv i) b
    simp only [Matrix.mul_apply, Matrix.one_apply, eq_comm (a := i)] at hmul
    congr 1
    rw [← hmul]
    refine Finset.sum_congr rfl fun a _ => mul_comm _ _
  obtain ⟨a₀, -, hmin⟩ := Finset.exists_min_image Finset.univ y Finset.univ_nonempty
  set m := y a₀
  have hm : m < 0 := lt_of_le_of_lt (hmin j (Finset.mem_univ j)) (by simp [y, hlt])
  let S : Finset ι := Finset.univ.filter (fun a => y a = m)
  have hS_ne : S.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, rfl⟩⟩
  have hS_props : ∀ a ∈ S, δ a = 0 ∧ ∀ b, b ≠ a → Lᵀ a b ≠ 0 → b ∈ S := by
    intro a ha
    have hya : y a = m := (Finset.mem_filter.mp ha).2
    have hrow := congrFun hyP a
    have hle0 : (Pᵀ *ᵥ y) a ≤ 0 := by
      rw [hrow, Pi.neg_apply, Pi.single_apply]
      split_ifs <;> linarith
    have hdiag : Lᵀ a a = -∑ b ∈ Finset.univ.erase a, Lᵀ a b := by
      have hs := hL.sum_row a
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hs
      linarith
    have hexpand : (Pᵀ *ᵥ y) a =
        (∑ b ∈ Finset.univ.erase a, Lᵀ a b * (y b - y a)) + (-δ a * y a) := by
      rw [hP, Matrix.transpose_sub, Matrix.diagonal_transpose, Matrix.sub_mulVec, Pi.sub_apply,
        Matrix.mulVec_diagonal]
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hdiag]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    have hterm_nn : ∀ b ∈ Finset.univ.erase a, 0 ≤ Lᵀ a b * (y b - y a) := by
      intro b hb
      have hba : a ≠ b := (Finset.ne_of_mem_erase hb).symm
      exact mul_nonneg (hL.nonneg_of_ne hba)
        (sub_nonneg.mpr (hya ▸ hmin b (Finset.mem_univ b)))
    have hsum_nn : 0 ≤ ∑ b ∈ Finset.univ.erase a, Lᵀ a b * (y b - y a) :=
      Finset.sum_nonneg hterm_nn
    have hδ_nn : 0 ≤ -δ a * y a := by
      have : 0 ≤ -y a := by linarith
      nlinarith [hδ a]
    have hsum_zero : ∑ b ∈ Finset.univ.erase a, Lᵀ a b * (y b - y a) = 0 := by linarith
    have hδ_zero : -δ a * y a = 0 := by linarith
    have hδa : δ a = 0 := by
      rcases mul_eq_zero.mp hδ_zero with h | h <;> linarith
    refine ⟨hδa, fun b hba hLab => ?_⟩
    have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero b hb_mem
    rcases mul_eq_zero.mp hterm0 with h0 | h0
    · exact absurd h0 hLab
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, by linarith⟩
  have hP_zero_out : ∀ a ∈ S, ∀ b, b ∉ S → Pᵀ a b = 0 := by
    intro a ha b hb
    have hba : b ≠ a := fun h => hb (h ▸ ha)
    have hPab : Pᵀ a b = Lᵀ a b := by
      simp [hP, Matrix.diagonal_apply_ne δ hba]
    rw [hPab]
    by_contra hne0
    exact hb ((hS_props a ha).2 b hba hne0)
  let A : Matrix ↥S ↥S ℝ := fun a b => Pᵀ a.1 b.1
  have hA1 : A *ᵥ (fun _ : ↥S => (1 : ℝ)) = 0 := by
    ext ⟨a, ha⟩
    simp only [A, Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
    have hsum_eq : ∑ b : ↥S, Pᵀ a b.1 = ∑ b : ι, Pᵀ a b := by
      rw [Finset.univ_eq_attach, Finset.sum_attach S (fun b => Pᵀ a b)]
      refine Finset.sum_subset (Finset.subset_univ S) fun b _ hb => hP_zero_out a ha b hb
    rw [hsum_eq]
    have hδa := (hS_props a ha).1
    have hs := hL.sum_row a
    simp only [hP, Matrix.transpose_sub, Matrix.diagonal_transpose, Matrix.sub_apply,
      Finset.sum_sub_distrib, Matrix.diagonal_apply, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, hs, hδa, sub_self]
  have hdetA : A.det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun _ => 1, ?_, hA1⟩
    obtain ⟨s₀, hs₀⟩ := hS_ne
    intro h0
    have := congrFun h0 ⟨s₀, hs₀⟩
    norm_num at this
  have hdetAT : Aᵀ.det = 0 := by rwa [Matrix.det_transpose]
  obtain ⟨w, hw_ne, hwA⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetAT
  let W : ι → ℝ := fun a => if ha : a ∈ S then w ⟨a, ha⟩ else 0
  have hW_ne : W ≠ 0 := by
    intro h0
    apply hw_ne
    ext ⟨a, ha⟩
    have := congrFun h0 a
    simpa [W, ha] using this
  have hPW : P *ᵥ W = 0 := by
    ext b
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsplit : ∑ a : ι, P b a * W a = ∑ a : ↥S, Pᵀ a.1 b * w a := by
      have hfilt : ∑ a : ι, P b a * W a = ∑ a ∈ S, P b a * W a := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun a _ ha => ?_
        simp [W, ha]
      rw [hfilt, ← Finset.sum_attach S (fun a => P b a * W a), ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun ⟨a, ha⟩ _ => by simp [W, ha, Matrix.transpose_apply]
    rw [hsplit]
    by_cases hb : b ∈ S
    · have hwb := congrFun hwA ⟨b, hb⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Pi.zero_apply] at hwb
      exact hwb
    · refine Finset.sum_eq_zero fun ⟨a, ha⟩ _ => ?_
      rw [hP_zero_out a ha b hb, zero_mul]
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hnonsingular
  have hW0 : W = 0 := by
    have := congrArg (P⁻¹ *ᵥ ·) hPW
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hPdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact this
  exact hW_ne hW0

/-- Canonical perturbation extension `K_j` whose `none` row (in transpose) has a single unit edge
`none → some j`. -/
private def canonicalExtension (P : Matrix ι ι ℝ) (δ : ι → ℝ) (j : ι) :
    Matrix (Option ι) (Option ι) ℝ :=
  fun y x =>
    match x, y with
    | some a, some b => P b a
    | some a, none => δ a
    | none, some b => if b = j then 1 else 0
    | none, none => -1

/-- Canonical cofactor completion `H` agreeing with `P` outside row `j` and column `i`. -/
private def canonicalCompletion (L P : Matrix ι ι ℝ) (δ : ι → ℝ) (i j : ι) :
    Matrix ι ι ℝ :=
  fun a b =>
    if b = i then L a i
    else P a b + if a = j then δ b else 0

private lemma exists_delta_pos [Nonempty ι]
    (L P : Matrix ι ι ℝ) (δ : ι → ℝ) (hL : IsRateMatrix Lᵀ)
    (hδ : ∀ i, 0 ≤ δ i) (hP : P = L - diagonal δ) (hnonsingular : IsUnit P) :
    ∃ k₀ : ι, 0 < δ k₀ := by
  by_contra h
  push Not at h
  have hδ0 : δ = 0 := funext fun k => le_antisymm (h k) (hδ k)
  have hPL : P = L := by simp [hP, hδ0]
  have hP1 : Pᵀ *ᵥ (fun _ : ι => (1 : ℝ)) = 0 := by
    ext a
    simp only [hPL, Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
    exact hL.sum_row a
  have hPTdet : IsUnit Pᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det P).mp hnonsingular
  have h10 : (fun _ : ι => (1 : ℝ)) = 0 := by
    have := congrArg (Pᵀ⁻¹ *ᵥ ·) hP1
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Pᵀ hPTdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact this
  obtain ⟨k⟩ := ‹Nonempty ι›
  have := congrFun h10 k
  norm_num at this

private lemma isPerturbationExtension_canonical [Nonempty ι]
    (L P : Matrix ι ι ℝ) (δ : ι → ℝ) (hL : IsRateMatrix Lᵀ) (hirr : IsIrreducible Lᵀ)
    (hδ : ∀ i, 0 ≤ δ i) (hP : P = L - diagonal δ) (hnonsingular : IsUnit P) (j : ι) :
    IsPerturbationExtension P (canonicalExtension P δ j) := by
  obtain ⟨k₀, hk₀⟩ := exists_delta_pos L P δ hL hδ hP hnonsingular
  have hrate : IsRateMatrix (canonicalExtension P δ j)ᵀ := by
    refine ⟨fun x y hxy => ?_, fun x => ?_⟩
    · cases x with
      | none =>
        cases y with
        | none => exact absurd rfl hxy
        | some b =>
          simp only [Matrix.transpose_apply, canonicalExtension]
          split_ifs <;> norm_num
      | some a =>
        cases y with
        | none =>
          exact hδ a
        | some b =>
          have hab : a ≠ b := fun h => hxy (congrArg some h)
          simp only [Matrix.transpose_apply, canonicalExtension, hP, Matrix.sub_apply,
            Matrix.diagonal_apply_ne δ hab.symm, sub_zero]
          exact hL.nonneg_of_ne hab
    · cases x with
      | none =>
        simp only [Matrix.transpose_apply, canonicalExtension, Fintype.sum_option,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      | some a =>
        simp only [Matrix.transpose_apply, canonicalExtension, Fintype.sum_option, hP,
          Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.diagonal_apply, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        have hs : ∑ b : ι, L b a = 0 := hL.sum_row a
        linarith
  have hreach_some : ∀ a b : ι,
      Relation.ReflTransGen
        (fun x y => x ≠ y ∧ 0 < (canonicalExtension P δ j)ᵀ x y) (some a) (some b) := by
    intro a b
    induction hirr a b using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hstep _ ih =>
      refine Relation.ReflTransGen.head ?_ ih
      refine ⟨fun h => hstep.1 (Option.some.inj h), ?_⟩
      simp only [Matrix.transpose_apply, canonicalExtension, hP, Matrix.sub_apply,
        Matrix.diagonal_apply_ne δ hstep.1.symm, sub_zero]
      exact hstep.2
  have hstep_none_j :
      Relation.ReflTransGen
        (fun x y => x ≠ y ∧ 0 < (canonicalExtension P δ j)ᵀ x y) none (some j) := by
    refine Relation.ReflTransGen.single ⟨by simp, ?_⟩
    simp [canonicalExtension]
  have hstep_k0_none :
      Relation.ReflTransGen
        (fun x y => x ≠ y ∧ 0 < (canonicalExtension P δ j)ᵀ x y) (some k₀) none := by
    refine Relation.ReflTransGen.single ⟨by simp, ?_⟩
    simpa [canonicalExtension] using hk₀
  have hKirr : IsIrreducible (canonicalExtension P δ j)ᵀ := by
    intro x y
    cases x with
    | none =>
      cases y with
      | none => exact Relation.ReflTransGen.refl
      | some b => exact hstep_none_j.trans (hreach_some j b)
    | some a =>
      cases y with
      | none => exact (hreach_some a k₀).trans hstep_k0_none
      | some b => exact hreach_some a b
  exact ⟨hrate, hKirr, fun _ _ => rfl⟩

private lemma isCofactorCompletion_canonical
    (L P : Matrix ι ι ℝ) (δ : ι → ℝ) (hL : IsRateMatrix Lᵀ) (hirr : IsIrreducible Lᵀ)
    (hδ : ∀ i, 0 ≤ δ i) (hP : P = L - diagonal δ) (i j : ι) :
    IsCofactorCompletion P i j (canonicalCompletion L P δ i j) := by
  have hrate : IsRateMatrix (canonicalCompletion L P δ i j)ᵀ := by
    refine ⟨fun b a hba => ?_, fun b => ?_⟩
    · simp only [Matrix.transpose_apply, canonicalCompletion]
      split_ifs with hbi haj
      · subst hbi
        exact hL.nonneg_of_ne hba
      · simp only [hP, Matrix.sub_apply, Matrix.diagonal_apply_ne δ hba.symm, sub_zero]
        have hLab : 0 ≤ L a b := hL.nonneg_of_ne hba
        linarith [hLab, hδ b]
      · simp only [hP, Matrix.sub_apply, Matrix.diagonal_apply_ne δ hba.symm, sub_zero, add_zero]
        exact hL.nonneg_of_ne hba
    · simp only [Matrix.transpose_apply, canonicalCompletion]
      by_cases hbi : b = i
      · subst hbi
        simp only [↓reduceIte]
        exact hL.sum_row b
      · simp only [hbi, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          hP, Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.diagonal_apply]
        have hs : ∑ a : ι, L a b = 0 := hL.sum_row b
        linarith
  have hHirr : IsIrreducible (canonicalCompletion L P δ i j)ᵀ := by
    intro a b
    induction hirr a b using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head x y hstep _ ih =>
      refine Relation.ReflTransGen.head ⟨hstep.1, ?_⟩ ih
      simp only [Matrix.transpose_apply, canonicalCompletion]
      split_ifs with h1 h2
      · subst h1
        exact hstep.2
      · simp only [hP, Matrix.sub_apply, Matrix.diagonal_apply_ne δ hstep.1.symm, sub_zero]
        exact add_pos_of_pos_of_nonneg hstep.2 (hδ x)
      · simp only [hP, Matrix.sub_apply, Matrix.diagonal_apply_ne δ hstep.1.symm, sub_zero,
          add_zero]
        exact hstep.2
  refine ⟨hrate, hHirr, fun a b haj hbi => ?_⟩
  simp [canonicalCompletion, hbi, haj]

/-- `treeWeight Kᵀ none` is independent of the choice of `IsPerturbationExtension P K`. -/
private lemma treeWeight_extension_eq
    (L P : Matrix ι ι ℝ) (δ : ι → ℝ) (hL : IsRateMatrix Lᵀ) (hP : P = L - diagonal δ)
    (j : ι) (K : Matrix (Option ι) (Option ι) ℝ) (hK : IsPerturbationExtension P K) :
    treeWeight Kᵀ none = treeWeight (canonicalExtension P δ j)ᵀ none := by
  classical
  simp only [treeWeight]
  refine Finset.sum_congr rfl fun T _ => Finset.prod_congr rfl fun x hx => ?_
  have hxne : x ≠ none := Finset.ne_of_mem_erase hx
  obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hxne
  cases hTx : T (some a) with
  | some b =>
    simp only [Matrix.transpose_apply, canonicalExtension]
    exact hK.2.2 b a
  | none =>
    simp only [Matrix.transpose_apply, canonicalExtension]
    have hsumK := hK.1.sum_row (some a)
    rw [Fintype.sum_option] at hsumK
    have hsub : ∑ b : ι, Kᵀ (some a) (some b) = -δ a := by
      have : ∀ b : ι, Kᵀ (some a) (some b) = P b a := fun b => hK.2.2 b a
      simp only [this, hP, Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.diagonal_apply,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hs : ∑ b : ι, L b a = 0 := hL.sum_row a
      linarith
    have hKa : K none (some a) = Kᵀ (some a) none := rfl
    linarith

/-- For any `IsCofactorCompletion P i j H` and `b ≠ i`, row `b` of `Hᵀ` is uniquely determined. -/
private lemma cofactorCompletion_row_eq
    (L P : Matrix ι ι ℝ) (δ : ι → ℝ) (hL : IsRateMatrix Lᵀ) (hP : P = L - diagonal δ)
    (i j : ι) (H : Matrix ι ι ℝ) (hH : IsCofactorCompletion P i j H)
    {b : ι} (hbi : b ≠ i) (a : ι) :
    Hᵀ b a = Pᵀ b a + if a = j then δ b else 0 := by
  by_cases haj : a = j
  · subst haj
    simp only [↓reduceIte]
    have hsumH := hH.1.sum_row b
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hsumH
    have hoff : ∑ c ∈ Finset.univ.erase a, Hᵀ b c = ∑ c ∈ Finset.univ.erase a, Pᵀ b c :=
      Finset.sum_congr rfl fun c hc => hH.2.2 c b (Finset.ne_of_mem_erase hc) hbi
    have hsumP : ∑ c : ι, Pᵀ b c = -δ b := by
      simp only [hP, Matrix.transpose_sub, Matrix.diagonal_transpose, Matrix.sub_apply,
        Finset.sum_sub_distrib, Matrix.diagonal_apply, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, hL.sum_row b, zero_sub]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hsumP
    linarith
  · simp only [haj, ↓reduceIte, add_zero]
    exact hH.2.2 a b haj hbi

/-- Lifting an in-tree `t` rooted at `i` and a subset `S ⊆ {b ≠ i | t b = j}` to an in-tree on
`Option ι` rooted at `some i` with `T none = some j`. -/
private def liftTree (j : ι) (t : ι → ι) (S : Finset ι) : Option ι → Option ι
  | none => some j
  | some b => if b ∈ S then none else some (t b)

/-- Contracting an in-tree `T` on `Option ι` with `T none = some j` to a map `ι → ι`. -/
private def contractTree (j : ι) (T : Option ι → Option ι) (b : ι) : ι :=
  match T (some b) with
  | none => j
  | some a => a

private lemma isInTree_liftTree {i j : ι} {t : ι → ι} (ht : IsInTree i t)
    {S : Finset ι} (hS : S ⊆ (Finset.univ.erase i).filter (fun b => t b = j)) :
    IsInTree (some i) (liftTree j t S) := by
  have hiS : i ∉ S := fun hi => (Finset.mem_erase.mp (Finset.mem_filter.mp (hS hi)).1).1 rfl
  have hroot : liftTree j t S (some i) = some i := by
    simp [liftTree, hiS, ht.1]
  have hreach_some : ∀ b : ι, ∃ k, (liftTree j t S)^[k] (some b) = some i := by
    intro b
    obtain ⟨m, hm⟩ := ht.2 b
    induction m generalizing b with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hm
      exact ⟨0, by simp [hm]⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply] at hm
      obtain ⟨k, hk⟩ := ih (t b) hm
      by_cases hb : b ∈ S
      · have htb : t b = j := (Finset.mem_filter.mp (hS hb)).2
        refine ⟨k + 2, ?_⟩
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        simp only [liftTree, hb, ↓reduceIte]
        rw [htb] at hk
        exact hk
      · refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        simp [liftTree, hb, hk]
  refine ⟨hroot, fun x => ?_⟩
  cases x with
  | some b => exact hreach_some b
  | none =>
    obtain ⟨k, hk⟩ := hreach_some j
    exact ⟨k + 1, by rw [Function.iterate_succ_apply]; simp [liftTree, hk]⟩

omit [Fintype ι] [DecidableEq ι] in
private lemma isInTree_contractTree {i j : ι} {T : Option ι → Option ι}
    (hT : IsInTree (some i) T) (hTnone : T none = some j) :
    IsInTree i (contractTree j T) := by
  refine ⟨by simp [contractTree, hT.1], fun b => ?_⟩
  obtain ⟨k, hk⟩ := hT.2 (some b)
  induction k using Nat.strong_induction_on generalizing b with
  | _ k ih =>
    cases k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hk
      exact ⟨0, by simp [hk]⟩
    | succ k =>
      rw [Function.iterate_succ_apply] at hk
      cases hTb : T (some b) with
      | some a =>
        rw [hTb] at hk
        obtain ⟨m, hm⟩ := ih k (Nat.lt_succ_self k) a hk
        exact ⟨m + 1, by rw [Function.iterate_succ_apply]; simp [contractTree, hTb, hm]⟩
      | none =>
        rw [hTb] at hk
        cases k with
        | zero => simp at hk
        | succ k' =>
          rw [Function.iterate_succ_apply, hTnone] at hk
          obtain ⟨m, hm⟩ := ih k' (by omega) j hk
          exact ⟨m + 1, by rw [Function.iterate_succ_apply]; simp [contractTree, hTb, hm]⟩

/-- The spanning in-tree weight at `i` in any cofactor completion `H` equals the spanning in-tree
weight at `some i` in the canonical extension `K_j`. -/
private lemma treeWeight_completion_eq_canonical
    (L P : Matrix ι ι ℝ) (δ : ι → ℝ) (hL : IsRateMatrix Lᵀ) (hP : P = L - diagonal δ)
    (i j : ι) (H : Matrix ι ι ℝ) (hH : IsCofactorCompletion P i j H) :
    treeWeight Hᵀ i = treeWeight (canonicalExtension P δ j)ᵀ (some i) := by
  classical
  let Q := (canonicalExtension P δ j)ᵀ
  let E : (ι → ι) → Finset ι := fun t => (Finset.univ.erase i).filter (fun b => t b = j)
  have htree_expand : ∀ t ∈ Finset.univ.filter (IsInTree i),
      ∏ b ∈ Finset.univ.erase i, Hᵀ b (t b) =
        ∑ S ∈ (E t).powerset,
          ∏ x ∈ Finset.univ.erase (some i), Q x (liftTree j t S x) := by
    intro t _
    have hsub : E t ⊆ Finset.univ.erase i := Finset.filter_subset _ _
    rw [← Finset.prod_sdiff hsub]
    have hrest : ∏ b ∈ Finset.univ.erase i \ E t, Hᵀ b (t b) =
        ∏ b ∈ Finset.univ.erase i \ E t, Pᵀ b (t b) := by
      refine Finset.prod_congr rfl fun b hb => ?_
      have hbi : b ≠ i := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hb).1
      have htb : t b ≠ j := fun h =>
        (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1, h⟩)
      rw [cofactorCompletion_row_eq L P δ hL hP i j H hH hbi, ite_eq_right (fun h => htb h),
        add_zero]
    have hEt : ∏ b ∈ E t, Hᵀ b (t b) =
        ∑ S ∈ (E t).powerset, (∏ b ∈ S, δ b) * (∏ b ∈ E t \ S, Pᵀ b j) := by
      have hH_eq : ∏ b ∈ E t, Hᵀ b (t b) = ∏ b ∈ E t, (δ b + Pᵀ b j) := by
        refine Finset.prod_congr rfl fun b hb => ?_
        have hmem := Finset.mem_filter.mp hb
        have hbi : b ≠ i := Finset.ne_of_mem_erase hmem.1
        rw [hmem.2, cofactorCompletion_row_eq L P δ hL hP i j H hH hbi]
        simp only [↓reduceIte, add_comm]
      rw [hH_eq, Finset.prod_add]
    rw [hrest, hEt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSsub : S ⊆ E t := Finset.mem_powerset.mp hS
    have hSsub_erase : S ⊆ Finset.univ.erase i := hSsub.trans hsub
    have hopt : ∏ x ∈ Finset.univ.erase (some i), Q x (liftTree j t S x) =
        ∏ b ∈ Finset.univ.erase i, Q (some b) (liftTree j t S (some b)) := by
      have hnone_mem : (none : Option ι) ∈ Finset.univ.erase (some i) :=
        Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ none⟩
      rw [← Finset.mul_prod_erase _ _ hnone_mem]
      have hQnone : Q none (liftTree j t S none) = 1 := by
        simp [Q, canonicalExtension, liftTree]
      rw [hQnone, one_mul]
      refine Finset.prod_nbij' (fun x => match x with | some b => b | none => i)
        (fun b => some b) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        have hx1 := Finset.mem_erase.mp hx
        have hx2 := Finset.mem_erase.mp hx1.2
        cases x with
        | none => exact absurd rfl hx1.1
        | some b => exact Finset.mem_erase.mpr ⟨fun h => hx2.1 (congrArg some h), Finset.mem_univ b⟩
      · intro b hb
        refine Finset.mem_erase.mpr ⟨by simp, Finset.mem_erase.mpr ?_⟩
        exact ⟨fun h => Finset.ne_of_mem_erase hb (Option.some.inj h), Finset.mem_univ _⟩
      · intro x hx
        cases x with
        | none => exact absurd rfl (Finset.mem_erase.mp hx).1
        | some b => rfl
      · intro b _
        rfl
      · intro x hx
        cases x with
        | none => exact absurd rfl (Finset.mem_erase.mp hx).1
        | some b => rfl
    rw [hopt, ← Finset.prod_sdiff hSsub_erase]
    have hSprod : ∏ b ∈ S, Q (some b) (liftTree j t S (some b)) = ∏ b ∈ S, δ b := by
      refine Finset.prod_congr rfl fun b hb => ?_
      simp [Q, canonicalExtension, liftTree, hb]
    have hcomp_prod : ∏ b ∈ Finset.univ.erase i \ S, Q (some b) (liftTree j t S (some b)) =
        (∏ b ∈ Finset.univ.erase i \ E t, Pᵀ b (t b)) * (∏ b ∈ E t \ S, Pᵀ b j) := by
      have hunion : Finset.univ.erase i \ S = (Finset.univ.erase i \ E t) ∪ (E t \ S) := by
        ext b
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · intro ⟨hb1, hb2⟩
          by_cases hE : b ∈ E t
          · exact Or.inr ⟨hE, hb2⟩
          · exact Or.inl ⟨hb1, hE⟩
        · rintro (⟨hb1, hb2⟩ | ⟨hb1, hb2⟩)
          · exact ⟨hb1, fun h => hb2 (hSsub h)⟩
          · exact ⟨hsub hb1, hb2⟩
      have hdisj : Disjoint (Finset.univ.erase i \ E t) (E t \ S) :=
        Finset.disjoint_left.mpr fun b hb1 hb2 =>
          (Finset.mem_sdiff.mp hb1).2 (Finset.mem_sdiff.mp hb2).1
      rw [hunion, Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_congr rfl fun b hb => ?_
        have hbS : b ∉ S := fun h => (Finset.mem_sdiff.mp hb).2 (hSsub h)
        simp [Q, canonicalExtension, liftTree, hbS]
      · refine Finset.prod_congr rfl fun b hb => ?_
        have hbS : b ∉ S := (Finset.mem_sdiff.mp hb).2
        have htb : t b = j := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2
        simp [Q, canonicalExtension, liftTree, hbS, htb]
    rw [hSprod, hcomp_prod]
    ring
  have hLHS : treeWeight Hᵀ i =
      ∑ p ∈ (Finset.univ.filter (IsInTree i)).sigma (fun t => (E t).powerset),
        ∏ x ∈ Finset.univ.erase (some i), Q x (liftTree j p.1 p.2 x) := by
    simp only [treeWeight]
    rw [Finset.sum_congr rfl htree_expand, Finset.sum_sigma']
  have hRHS : treeWeight Q (some i) =
      ∑ T ∈ Finset.univ.filter (fun T => IsInTree (some i) T ∧ T none = some j),
        ∏ x ∈ Finset.univ.erase (some i), Q x (T x) := by
    simp only [treeWeight]
    symm
    refine Finset.sum_subset ?_ fun T hT hnot => ?_
    · intro T hT
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ T, (Finset.mem_filter.mp hT).2.1⟩
    · have hTtree : IsInTree (some i) T := (Finset.mem_filter.mp hT).2
      have hne : T none ≠ some j := fun h =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hTtree, h⟩)
      have hnone_mem : (none : Option ι) ∈ Finset.univ.erase (some i) :=
        Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ none⟩
      have hQ0 : Q none (T none) = 0 := by
        cases hTn : T none with
        | none =>
          exfalso
          obtain ⟨k, hk⟩ := hTtree.2 none
          rw [Function.iterate_fixed hTn] at hk
          simp at hk
        | some b =>
          have hbj : b ≠ j := fun h => hne (hTn.trans (congrArg some h))
          simp [Q, canonicalExtension, hbj]
      exact Finset.prod_eq_zero hnone_mem hQ0
  rw [hLHS, hRHS]
  refine Finset.sum_nbij'
    (fun p => liftTree j p.1 p.2)
    (fun T => ⟨contractTree j T, (Finset.univ.erase i).filter (fun b => T (some b) = none)⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨t, S⟩ hp
    have hp' := Finset.mem_sigma.mp hp
    have ht := (Finset.mem_filter.mp hp'.1).2
    have hS := Finset.mem_powerset.mp hp'.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isInTree_liftTree ht hS, rfl⟩
  · intro T hT
    have hT' := (Finset.mem_filter.mp hT).2
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, isInTree_contractTree hT'.1 hT'.2⟩, Finset.mem_powerset.mpr ?_⟩
    intro b hb
    have hb' := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨hb'.1, by simp [contractTree, hb'.2]⟩
  · rintro ⟨t, S⟩ hp
    have hp' := Finset.mem_sigma.mp hp
    have hS := Finset.mem_powerset.mp hp'.2
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · funext b
      by_cases hb : b ∈ S
      · simp only [contractTree, liftTree, hb, ↓reduceIte]
        exact (Finset.mem_filter.mp (hS hb)).2.symm
      · simp [contractTree, liftTree, hb]
    · ext b
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, liftTree]
      constructor
      · rintro ⟨_, h⟩
        by_contra hb
        simp [hb] at h
      · intro hb
        exact ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp (hS hb)).1).1, by simp [hb]⟩
  · intro T hT
    have hT' := (Finset.mem_filter.mp hT).2
    funext x
    cases x with
    | none => exact hT'.2.symm
    | some b =>
      by_cases hb : T (some b) = none
      · have hbi : b ≠ i := by
          intro h
          subst h
          rw [hT'.1.1] at hb
          simp at hb
        simp [liftTree, hbi, hb]
      · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hb
        simp [liftTree, contractTree, ha]

end Helpers

/-- Every nonsingular perturbed directed Laplacian `P = L - diagonal δ`, with nonnegative
perturbations, has an entrywise nonpositive inverse. Here `IsRateMatrix Lᵀ` expresses
nonnegative off-diagonal entries and zero column sums; strong connectivity is not required
for this conclusion.

If the positive-weight digraph of `L` is strongly connected, the inverse is strictly negative.
Strongly connected auxiliary Laplacians exist, and for every admissible choice the entry
`(P⁻¹) i j` is minus the spanning in-tree weight at `i` in a completion outside row `j` and
column `i`, divided by the spanning in-tree weight at the added vertex in an extension of `P`.
The transposes in `treeWeight` convert the column convention to its row convention.

Source: I. Mirzaev and D. M. Bortz, *Laplacian Dynamics with Synthesis and Degradation*,
Bull. Math. Biol. 77(6) (2015) 1013–1045, https://doi.org/10.1007/s11538-015-0075-7, §4.1,
Eqs. (32)–(34) and the display after (34) (strongly connected case), and §4.2, Eq. (35)
(general case); preprint arXiv:1404.6477, https://doi.org/10.48550/arXiv.1404.6477. The
numerator rebuilds row `j`, the row that the minor of `(P⁻¹) i j` deletes, where the display
after (34) rebuilds row `i`.
-/
public theorem inverse_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L P : Matrix ι ι ℝ) (δ : ι → ℝ) (hL : IsRateMatrix Lᵀ)
    (hδ : ∀ i, 0 ≤ δ i) (hP : P = L - diagonal δ) (hnonsingular : IsUnit P) :
    (∀ i j, (P⁻¹) i j ≤ 0) ∧
      (IsIrreducible Lᵀ →
        (∃ K : Matrix (Option ι) (Option ι) ℝ, IsPerturbationExtension P K) ∧
        ∀ i j,
          (∃ H : Matrix ι ι ℝ, IsCofactorCompletion P i j H) ∧
          (P⁻¹) i j < 0 ∧
          ∀ (H : Matrix ι ι ℝ) (K : Matrix (Option ι) (Option ι) ℝ),
            IsCofactorCompletion P i j H → IsPerturbationExtension P K →
              (P⁻¹) i j = -(treeWeight Hᵀ i) / treeWeight Kᵀ none) := by
  refine ⟨fun i j => inverse_entry_nonpos L P δ hL hδ hP hnonsingular i j, fun hirr => ?_⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨⟨0, ⟨fun x y hxy => ?_, fun x => ?_⟩, fun x y => ?_, fun a => (IsEmpty.false a).elim⟩,
      fun i => (IsEmpty.false i).elim⟩
    · cases x with
      | none =>
        cases y with
        | none => exact absurd rfl hxy
        | some b => exact (IsEmpty.false b).elim
      | some a => exact (IsEmpty.false a).elim
    · simp
    · cases x with
      | none =>
        cases y with
        | none => exact Relation.ReflTransGen.refl
        | some b => exact (IsEmpty.false b).elim
      | some a => exact (IsEmpty.false a).elim
  · have : Nonempty ι := hι
    obtain ⟨j₀⟩ := hι
    refine ⟨⟨canonicalExtension P δ j₀,
      isPerturbationExtension_canonical L P δ hL hirr hδ hP hnonsingular j₀⟩, fun i j => ?_⟩
    have hH0 := isCofactorCompletion_canonical L P δ hL hirr hδ hP i j
    have hKj := isPerturbationExtension_canonical L P δ hL hirr hδ hP hnonsingular j
    have hformula : ∀ (H : Matrix ι ι ℝ) (K : Matrix (Option ι) (Option ι) ℝ),
        IsCofactorCompletion P i j H → IsPerturbationExtension P K →
          (P⁻¹) i j = -(treeWeight Hᵀ i) / treeWeight Kᵀ none := by
      intro H K hH hK
      have hK_eq := treeWeight_extension_eq L P δ hL hP j K hK
      have hH_eq := treeWeight_completion_eq_canonical L P δ hL hP i j H hH
      rw [hK_eq, hH_eq]
      set Kj := canonicalExtension P δ j
      have hinv := treeWeight_vecMul_eq_zero hKj.1.sum_row
      have hPvec : P *ᵥ (fun b => treeWeight Kjᵀ (some b)) =
          -(treeWeight Kjᵀ none) • Pi.single (M := fun _ => ℝ) j (1 : ℝ) := by
        ext a
        have ha := congrFun hinv (some a)
        simp only [Matrix.vecMul, dotProduct, Fintype.sum_option, Pi.zero_apply] at ha
        have hnone : treeWeight Kjᵀ none * Kjᵀ none (some a) =
            treeWeight Kjᵀ none * Pi.single (M := fun _ => ℝ) j (1 : ℝ) a := by
          simp [Kj, canonicalExtension, Pi.single_apply]
        have hsome : ∑ b : ι, treeWeight Kjᵀ (some b) * Kjᵀ (some b) (some a) =
            (P *ᵥ (fun b => treeWeight Kjᵀ (some b))) a := by
          simp only [Matrix.mulVec, dotProduct, Kj, canonicalExtension, Matrix.transpose_apply]
          refine Finset.sum_congr rfl fun b _ => mul_comm _ _
        simp only [Pi.smul_apply, smul_eq_mul]
        linarith
      have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hnonsingular
      have hsol := congrArg (P⁻¹ *ᵥ ·) hPvec
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hPdet, Matrix.one_mulVec,
        Matrix.mulVec_smul] at hsol
      have hi_eq := congrFun hsol i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
        Matrix.col_apply] at hi_eq
      have hden_pos : 0 < treeWeight Kjᵀ none := treeWeight_pos hKj.1 hKj.2.1 none
      rw [eq_div_iff hden_pos.ne']
      linarith
    have hneg : (P⁻¹) i j < 0 := by
      rw [hformula _ _ hH0 hKj]
      have hnum : 0 < treeWeight (canonicalCompletion L P δ i j)ᵀ i :=
        treeWeight_pos hH0.1 hH0.2.1 i
      have hden : 0 < treeWeight (canonicalExtension P δ j)ᵀ none :=
        treeWeight_pos hKj.1 hKj.2.1 none
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden
    exact ⟨⟨canonicalCompletion L P δ i j, hH0⟩, hneg, hformula⟩

end WantedExt.Biology.PerturbedLaplacianInverseWanted
