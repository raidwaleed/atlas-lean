/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.MetricWuPlanes
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Theorems on metric Wu planes and ordered origami planes

This module proves the four wanted theorems from `MetricWuPlanesWanted`:
- `WuStructure.IsMetricWuPlane.isSymmetricPoint_unique`
- `WuStructure.IsMetricWuPlane.isMidpoint_unique`
- `WuStructure.IsMetricWuPlane.exists_isSymmetricLine`
- `realPlane_isOrderedOrigamiPlane`
-/

@[expose] public section

namespace WuPlane

section Synthetic

private lemma parallel_refl {Pt Ln : Type*} (S : WuStructure Pt Ln) (ℓ : Ln) :
    S.Parallel ℓ ℓ :=
  Or.inl rfl

private lemma parallel_symm {Pt Ln : Type*} {S : WuStructure Pt Ln} {ℓ m : Ln}
    (h : S.Parallel ℓ m) : S.Parallel m ℓ := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr fun ⟨P, hPm, hPℓ⟩ ↦ h ⟨P, hPℓ, hPm⟩

private lemma eq_of_parallel_of_mem {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (_ : S.IsMetricWuPlane) {ℓ m : Ln} {P : Pt} (hPℓ : S.Inc P ℓ) (hPm : S.Inc P m)
    (hpar : S.Parallel ℓ m) : ℓ = m := by
  rcases hpar with rfl | h
  · rfl
  · exact absurd ⟨P, hPℓ, hPm⟩ h

private lemma parallel_trans {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {ℓ₁ ℓ₂ ℓ₃ : Ln} (h₁₂ : S.Parallel ℓ₁ ℓ₂)
    (h₂₃ : S.Parallel ℓ₂ ℓ₃) : S.Parallel ℓ₁ ℓ₃ := by
  rcases h₁₂ with rfl | h₁₂
  · exact h₂₃
  · rcases h₂₃ with rfl | h₂₃
    · exact Or.inr h₁₂
    · by_cases h13 : ℓ₁ = ℓ₃
      · exact Or.inl h13
      · refine Or.inr fun ⟨P, hP1, hP3⟩ ↦ ?_
        have hP2 : ¬ S.Inc P ℓ₂ := fun hP2 ↦ h₁₂ ⟨P, hP1, hP2⟩
        obtain ⟨m, ⟨_, _⟩, hm_uniq⟩ := hS.exists_unique_parallel ℓ₂ P hP2
        have h1m : ℓ₁ = m := hm_uniq ℓ₁ ⟨hP1, fun ⟨Q, hQ1, hQ2⟩ ↦ h₁₂ ⟨Q, hQ1, hQ2⟩⟩
        have h3m : ℓ₃ = m := hm_uniq ℓ₃ ⟨hP3, fun ⟨Q, hQ3, hQ2⟩ ↦ h₂₃ ⟨Q, hQ2, hQ3⟩⟩
        exact h13 (h1m.trans h3m.symm)

private lemma eq_line_of_mem_of_mem {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {A B : Pt} {ℓ₁ ℓ₂ : Ln} (hAB : A ≠ B)
    (hA1 : S.Inc A ℓ₁) (hB1 : S.Inc B ℓ₁) (hA2 : S.Inc A ℓ₂) (hB2 : S.Inc B ℓ₂) :
    ℓ₁ = ℓ₂ := by
  obtain ⟨ℓ, _, huniq⟩ := hS.exists_unique_line A B hAB
  exact (huniq ℓ₁ ⟨hA1, hB1⟩).trans (huniq ℓ₂ ⟨hA2, hB2⟩).symm

private lemma inter_unique {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {ℓ₁ ℓ₂ : Ln} {P Q : Pt} (hnot : ¬ S.Parallel ℓ₁ ℓ₂)
    (hP1 : S.Inc P ℓ₁) (hP2 : S.Inc P ℓ₂) (hQ1 : S.Inc Q ℓ₁) (hQ2 : S.Inc Q ℓ₂) :
    P = Q := by
  by_contra hPQ
  exact hnot (Or.inl (eq_line_of_mem_of_mem hS hPQ hP1 hQ1 hP2 hQ2))

private lemma exists_inter_of_not_parallel {Pt Ln : Type*} {S : WuStructure Pt Ln}
    {ℓ₁ ℓ₂ : Ln} (hnot : ¬ S.Parallel ℓ₁ ℓ₂) : ∃ P : Pt, S.Inc P ℓ₁ ∧ S.Inc P ℓ₂ := by
  by_contra h
  exact hnot (Or.inr h)

private lemma line_through {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) (A B : Pt) (hAB : A ≠ B) :
    ∃ ℓ : Ln, S.Inc A ℓ ∧ S.Inc B ℓ := by
  obtain ⟨ℓ, h, _⟩ := hS.exists_unique_line A B hAB
  exact ⟨ℓ, h⟩

private lemma exists_point_off_line {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) (ℓ : Ln) : ∃ P : Pt, ¬ S.Inc P ℓ := by
  obtain ⟨A, B, C, _, _, _, hABC⟩ := hS.exists_noncollinear
  by_contra h
  push Not at h
  exact hABC ⟨ℓ, h A, h B, h C⟩

private lemma not_collinear_of_not_mem {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {A B C : Pt} {ℓ : Ln} (hAB : A ≠ B)
    (hA : S.Inc A ℓ) (hB : S.Inc B ℓ) (hC : ¬ S.Inc C ℓ) : ¬ S.Collinear A B C := by
  rintro ⟨m, hAm, hBm, hCm⟩
  rw [eq_line_of_mem_of_mem hS hAB hAm hBm hA hB] at hCm
  exact hC hCm

private lemma not_parallel_of_inter_of_parallel {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {ℓ₁ ℓ₂ k : Ln} {P : Pt} (hP1 : S.Inc P ℓ₁)
    (hP2 : S.Inc P ℓ₂) (hne : ℓ₁ ≠ ℓ₂) (hpar : S.Parallel k ℓ₁) :
    ¬ S.Parallel k ℓ₂ := by
  intro hk2
  have h12 := parallel_trans hS (parallel_symm hpar) hk2
  exact hne (eq_of_parallel_of_mem hS hP1 hP2 h12)

private lemma exists_inf_points_on_line {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) (ℓ : Ln) :
    ∃ a : ℕ → Pt, (∀ n, 1 ≤ n → S.Inc (a n) ℓ) ∧
      ∀ i j, 1 ≤ i → i < j → a i ≠ a j := by
  classical
  obtain ⟨A, _, _, hAℓ, _⟩ := hS.exists_two_points ℓ
  obtain ⟨B, hBℓ⟩ := exists_point_off_line hS ℓ
  obtain ⟨m, ⟨hBm, hm_disj⟩, _⟩ := hS.exists_unique_parallel ℓ B hBℓ
  have hmℓ : S.Parallel m ℓ := Or.inr hm_disj
  obtain ⟨C₁, C₂, hC12, hC1m, hC2m⟩ := hS.exists_two_points m
  have ⟨C, hCm, hCB⟩ : ∃ C : Pt, S.Inc C m ∧ C ≠ B := by
    by_cases h1 : C₁ = B
    · exact ⟨C₂, hC2m, fun h ↦ hC12 (h1.trans h.symm)⟩
    · exact ⟨C₁, hC1m, h1⟩
  have hCℓ : ¬ S.Inc C ℓ := fun hCℓ ↦ hm_disj ⟨C, hCm, hCℓ⟩
  have hBC_step : ∀ P : Pt, S.Inc P ℓ →
      ∃ Q : Pt, S.InfLinesStep ℓ B C P Q := by
    intro P hPℓ
    have hPB : P ≠ B := fun h ↦ hBℓ (h ▸ hPℓ)
    obtain ⟨mP, hPmP, hBmP⟩ := line_through hS P B hPB
    have hmP_ne : mP ≠ ℓ := fun h ↦ hBℓ (h ▸ hBmP)
    have hC_not_mP : ¬ S.Inc C mP := by
      intro hCmP
      have hm_eq : m = mP := eq_line_of_mem_of_mem hS hCB.symm hBm hCm hBmP hCmP
      have hℓm : ℓ = m := eq_of_parallel_of_mem hS hPℓ (hm_eq ▸ hPmP) (parallel_symm hmℓ)
      exact hCℓ (hℓm ▸ hCm)
    obtain ⟨k, ⟨hCk, hk_disj⟩, _⟩ := hS.exists_unique_parallel mP C hC_not_mP
    have hkmP : S.Parallel k mP := Or.inr hk_disj
    have hkℓ : ¬ S.Parallel k ℓ := by
      intro hkℓ
      have hmPℓ := parallel_trans hS (parallel_symm hkmP) hkℓ
      exact hmP_ne (eq_of_parallel_of_mem hS hPmP hPℓ hmPℓ)
    obtain ⟨Q, hQk, hQℓ⟩ := exists_inter_of_not_parallel hkℓ
    exact ⟨Q, hQℓ, k, mP, hCk, hQk, hPmP, hBmP, hkmP⟩
  choose f hf using hBC_step
  let a : ℕ → Pt := fun n ↦ Nat.rec A (fun _ prev ↦
    if h : S.Inc prev ℓ then f prev h else A) n
  have ha_mem : ∀ n, S.Inc (a n) ℓ := by
    intro n
    induction n with
    | zero => exact hAℓ
    | succ n ih =>
      change S.Inc (if h : S.Inc (a n) ℓ then f (a n) h else A) ℓ
      simp only [ih, ↓reduceDIte]
      exact (hf (a n) ih).1
  have ha_step : ∀ n, S.InfLinesStep ℓ B C (a n) (a (n + 1)) := by
    intro n
    change S.InfLinesStep ℓ B C (a n) (if h : S.Inc (a n) ℓ then f (a n) h else A)
    simp only [ha_mem n, ↓reduceDIte]
    exact hf (a n) (ha_mem n)
  refine ⟨a, fun n _ ↦ ha_mem n, fun i j hi hij ↦ ?_⟩
  have hABC : ¬ S.Collinear A B C := by
    rintro ⟨L, hAL, hBL, hCL⟩
    have hLm : L = m := eq_line_of_mem_of_mem hS hCB.symm hBL hCL hBm hCm
    have hℓm : ℓ = m := eq_of_parallel_of_mem hS hAℓ (hLm ▸ hAL) (parallel_symm hmℓ)
    exact hCℓ (hℓm ▸ hCm)
  exact hS.infLines i j hi hij A B C ℓ m hABC hAℓ hBℓ hCℓ hBm hCm hmℓ a
    (ha_step 0) (fun n hn _ ↦ ha_step n)

private lemma exists_point_not_mem_finset {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) (L : Finset Ln) : ∃ P : Pt, ∀ ℓ ∈ L, ¬ S.Inc P ℓ := by
  classical
  -- Take a base line `ℓ₀` and a point `X ∉ ℓ₀`, then infinitely many lines through `X`
  obtain ⟨A, B, _, hAB, _, _, _⟩ := hS.exists_noncollinear
  obtain ⟨ℓ₀, hAℓ0, _⟩ := line_through hS A B hAB
  obtain ⟨X, hXℓ0⟩ := exists_point_off_line hS ℓ₀
  obtain ⟨a, ha_mem, ha_inj⟩ := exists_inf_points_on_line hS ℓ₀
  have hlines : ∀ n : ℕ, 1 ≤ n → ∃ m : Ln, S.Inc X m ∧ S.Inc (a n) m := by
    intro n hn
    have hne : X ≠ a n := fun h ↦ hXℓ0 (h ▸ ha_mem n hn)
    exact line_through hS X (a n) hne
  let g : ℕ → Ln := fun n ↦ if h : 1 ≤ n then Classical.choose (hlines n h) else ℓ₀
  have hgX : ∀ n, 1 ≤ n → S.Inc X (g n) := fun n hn ↦ by
    simp only [g, hn, ↓reduceDIte]; exact (Classical.choose_spec (hlines n hn)).1
  have hga : ∀ n, 1 ≤ n → S.Inc (a n) (g n) := fun n hn ↦ by
    simp only [g, hn, ↓reduceDIte]; exact (Classical.choose_spec (hlines n hn)).2
  have hg_inj : ∀ i j, 1 ≤ i → i < j → g i ≠ g j := by
    intro i j hi hij heq
    have hj : 1 ≤ j := by omega
    have h_a_mem : S.Inc (a i) (g j) := heq ▸ hga i hi
    have hgj_ne : g j ≠ ℓ₀ := fun h ↦ hXℓ0 (h ▸ hgX j hj)
    have hnot : ¬ S.Parallel (g j) ℓ₀ := fun h ↦
      hgj_ne (eq_of_parallel_of_mem hS (hga j hj) (ha_mem j hj) h)
    exact (ha_inj i j hi hij)
      (inter_unique hS hnot h_a_mem (ha_mem i hi) (hga j hj) (ha_mem j hj))
  -- By pigeonhole, some `g n` (1 ≤ n ≤ L.card + 1) is not in `L`.
  let N := L.card + 1
  have h_ex : ∃ n ∈ Finset.Icc 1 N, g n ∉ L := by
    by_contra hall
    push Not at hall
    have hle := Finset.card_le_card_of_injOn g (fun x hx ↦ hall x hx)
      (fun i hi j hj heq ↦ by
        rcases lt_trichotomy i j with hij | rfl | hij
        · exact absurd heq (hg_inj i j (Finset.mem_Icc.mp hi).1 hij)
        · rfl
        · exact absurd heq.symm (hg_inj j i (Finset.mem_Icc.mp hj).1 hij))
    simp only [Nat.card_Icc, N] at hle
    omega
  obtain ⟨n, _, hm₀_not_L⟩ := h_ex
  let m₀ := g n
  -- On `m₀`, infinitely many points exist; each `ℓ ∈ L` meets `m₀` in at most 1 point.
  obtain ⟨b, hb_mem, hb_inj⟩ := exists_inf_points_on_line hS m₀
  let bad : Finset Pt := L.biUnion (fun ℓ ↦
    if h : ∃ P : Pt, S.Inc P ℓ ∧ S.Inc P m₀ then {Classical.choose h} else ∅)
  let M := bad.card + 1
  have h_ex_pt : ∃ j ∈ Finset.Icc 1 M, b j ∉ bad := by
    by_contra hall
    push Not at hall
    have hle := Finset.card_le_card_of_injOn (fun j : ℕ ↦ b j)
      (fun j hj ↦ hall j hj)
      (fun i hi j hj heq ↦ by
        rcases lt_trichotomy i j with hij | rfl | hij
        · exact absurd heq (hb_inj i j (Finset.mem_Icc.mp hi).1 hij)
        · rfl
        · exact absurd heq.symm (hb_inj j i (Finset.mem_Icc.mp hj).1 hij))
    simp only [Nat.card_Icc, M] at hle
    omega
  obtain ⟨j, hj_mem, hj_not⟩ := h_ex_pt
  refine ⟨b j, fun ℓ hℓ hinc ↦ ?_⟩
  have hm₀_not_par : ¬ S.Parallel ℓ m₀ := by
    intro hpar
    have hne : ℓ ≠ m₀ := fun h ↦ by rw [h] at hℓ; exact hm₀_not_L hℓ
    exact hne (eq_of_parallel_of_mem hS hinc (hb_mem j (Finset.mem_Icc.mp hj_mem).1) hpar)
  have hex : ∃ P : Pt, S.Inc P ℓ ∧ S.Inc P m₀ := ⟨b j, hinc, hb_mem j (Finset.mem_Icc.mp hj_mem).1⟩
  have huniq_pt : b j = Classical.choose hex :=
    inter_unique hS hm₀_not_par hinc (hb_mem j (Finset.mem_Icc.mp hj_mem).1)
      (Classical.choose_spec hex).1 (Classical.choose_spec hex).2
  apply hj_not
  rw [Finset.mem_biUnion]
  refine ⟨ℓ, hℓ, ?_⟩
  simp only [hex, ↓reduceDIte, Finset.mem_singleton]
  exact huniq_pt

private lemma isSymmetricPoint_unique_off {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {A B C C' : Pt} (hAB : A ≠ B)
    {ℓ k m k' n k'' : Ln} {E D : Pt}
    (hAℓ : S.Inc A ℓ) (hBℓ : S.Inc B ℓ) (hEℓ : ¬ S.Inc E ℓ)
    (hEk : S.Inc E k) (hkℓ : S.Parallel k ℓ)
    (hAm : S.Inc A m) (hEm : S.Inc E m) (hBk' : S.Inc B k') (hk'm : S.Parallel k' m)
    (hDk : S.Inc D k) (hDk' : S.Inc D k') (hEn : S.Inc E n) (hBn : S.Inc B n)
    (hDk'' : S.Inc D k'') (hk''n : S.Parallel k'' n) (hCℓ : S.Inc C ℓ) (hCk'' : S.Inc C k'')
    {k₁ m₁ k'₁ n₁ k''₁ : Ln} {E₁ D₁ : Pt}
    (hE1ℓ : ¬ S.Inc E₁ ℓ)
    (hE1k1 : S.Inc E₁ k₁) (hk1ℓ : S.Parallel k₁ ℓ)
    (hAm1 : S.Inc A m₁) (hE1m1 : S.Inc E₁ m₁) (hBk'1 : S.Inc B k'₁) (hk'1m1 : S.Parallel k'₁ m₁)
    (hD1k1 : S.Inc D₁ k₁) (hD1k'1 : S.Inc D₁ k'₁) (hE1n1 : S.Inc E₁ n₁) (hBn1 : S.Inc B n₁)
    (hD1k''1 : S.Inc D₁ k''₁) (hk''1n1 : S.Parallel k''₁ n₁)
    (hC'ℓ : S.Inc C' ℓ) (hC'k''1 : S.Inc C' k''₁)
    (hE1k : ¬ S.Inc E₁ k) (hE1m : ¬ S.Inc E₁ m) (hE1n : ¬ S.Inc E₁ n) : C = C' := by
  have hED : E ≠ D := by
    intro h
    rw [h] at hEm
    have hk'm_eq : k' = m := eq_of_parallel_of_mem hS hDk' hEm hk'm
    have hBm : S.Inc B m := hk'm_eq ▸ hBk'
    have hmℓ : m = ℓ := eq_line_of_mem_of_mem hS hAB hAm hBm hAℓ hBℓ
    rw [hmℓ, ← h] at hEm
    exact hEℓ hEm
  have hE1D1 : E₁ ≠ D₁ := by
    intro h
    rw [h] at hE1m1
    have hk'1m1_eq : k'₁ = m₁ := eq_of_parallel_of_mem hS hD1k'1 hE1m1 hk'1m1
    have hBm1 : S.Inc B m₁ := hk'1m1_eq ▸ hBk'1
    have hm1ℓ : m₁ = ℓ := eq_line_of_mem_of_mem hS hAB hAm1 hBm1 hAℓ hBℓ
    rw [hm1ℓ, ← h] at hE1m1
    exact hE1ℓ hE1m1
  have hEE1 : E ≠ E₁ := fun h ↦ hE1k (h ▸ hEk)
  have hDD1 : D ≠ D₁ := by
    intro h
    have hk1_eq : k₁ = k := eq_of_parallel_of_mem hS (h ▸ hD1k1) hDk
      (parallel_trans hS hk1ℓ (parallel_symm hkℓ))
    rw [hk1_eq] at hE1k1
    exact hE1k hE1k1
  have hDℓ : ¬ S.Inc D ℓ := fun hDℓ ↦ by
    have hk_eq_ℓ : k = ℓ := eq_of_parallel_of_mem hS hDk hDℓ hkℓ
    rw [hk_eq_ℓ] at hEk
    exact hEℓ hEk
  have hD1ℓ : ¬ S.Inc D₁ ℓ := fun hD1ℓ ↦
    hE1ℓ (eq_of_parallel_of_mem hS hD1ℓ hD1k1 (parallel_symm hk1ℓ) ▸ hE1k1)
  have hD1k' : ¬ S.Inc D₁ k' := by
    intro hD1k'
    have hBD1 : B ≠ D₁ := fun h ↦ hD1ℓ (h ▸ hBℓ)
    have hk'1_eq : k'₁ = k' := eq_line_of_mem_of_mem hS hBD1 hBk'1 hD1k'1 hBk' hD1k'
    have hm1_eq : m₁ = m := eq_of_parallel_of_mem hS hAm1 hAm
      (parallel_trans hS (parallel_symm hk'1m1) (hk'1_eq ▸ hk'm))
    rw [hm1_eq] at hE1m1
    exact hE1m hE1m1
  -- Step 1: Apply `desargues_two` to `△ A E E₁` and `△ B D D₁` to get `E E₁ ∥ D D₁`.
  obtain ⟨rEE1, hEr, hE1r⟩ := line_through hS E E₁ hEE1
  obtain ⟨rDD1, hDr', hD1r'⟩ := line_through hS D D₁ hDD1
  have hAE : A ≠ E := fun h ↦ hEℓ (h ▸ hAℓ)
  have hBD : B ≠ D := fun h ↦ hDℓ (h ▸ hBℓ)
  have hAEE1 : ¬ S.Collinear A E E₁ := not_collinear_of_not_mem hS hAE hAm hEm hE1m
  have hBDD1 : ¬ S.Collinear B D D₁ := not_collinear_of_not_mem hS hBD hBk' hDk' hD1k'
  have hℓ_ne_k : ℓ ≠ k := fun h ↦ hEℓ (h ▸ hEk)
  have hk_ne_k1 : k ≠ k₁ := fun h ↦ hE1k (h ▸ hE1k1)
  have hℓ_ne_k1 : ℓ ≠ k₁ := fun h ↦ hE1ℓ (h ▸ hE1k1)
  have hpar_EE1_DD1 : S.Parallel rEE1 rDD1 :=
    hS.desargues_two A E E₁ B D D₁ rEE1 m₁ m rDD1 k'₁ k' ℓ k k₁
      hAEE1 hBDD1 hAB hED hE1D1 hEr hE1r hAm1 hE1m1 hAm hEm
      hDr' hD1r' hBk'1 hD1k'1 hBk' hDk'
      hAℓ hBℓ hEk hDk hE1k1 hD1k1
      (parallel_symm hk'm) (parallel_symm hk'1m1) hℓ_ne_k hk_ne_k1 hℓ_ne_k1
      (Or.inr ⟨parallel_symm hkℓ, parallel_trans hS hkℓ (parallel_symm hk1ℓ),
        parallel_symm hk1ℓ⟩)
  -- Step 2: Apply `desargues_two` to `△ E E₁ B` and `△ D D₁ C` to get `E₁ B ∥ D₁ C`.
  have hC_ne_B : B ≠ C := by
    intro h
    rw [← h] at hCk''
    have hkn : k'' = n := eq_of_parallel_of_mem hS hCk'' hBn hk''n
    have hDn : S.Inc D n := hkn ▸ hDk''
    have hn_eq_k : n = k := eq_line_of_mem_of_mem hS hED hEn hDn hEk hDk
    have hk_eq_ℓ : k = ℓ := eq_of_parallel_of_mem hS (hn_eq_k ▸ hBn) hBℓ hkℓ
    rw [hk_eq_ℓ] at hEk
    exact hEℓ hEk
  have hD1C : D₁ ≠ C := fun h ↦ hD1ℓ (h ▸ hCℓ)
  obtain ⟨rD1C, hD1rC, hCrC⟩ := line_through hS D₁ C hD1C
  have hEB : E ≠ B := fun h ↦ hEℓ (h ▸ hBℓ)
  have hEE1B : ¬ S.Collinear E E₁ B := fun ⟨L, hEL, hE1L, hBL⟩ ↦
    not_collinear_of_not_mem hS hEB hEn hBn hE1n ⟨L, hEL, hBL, hE1L⟩
  have hD1k'' : ¬ S.Inc D₁ k'' := by
    intro hD1k''
    have hk''_eq : k'' = rDD1 := eq_line_of_mem_of_mem hS hDD1 hDk'' hD1k'' hDr' hD1r'
    have hrEE1_eq : rEE1 = n := eq_of_parallel_of_mem hS hEr hEn
      (parallel_trans hS hpar_EE1_DD1 (hk''_eq ▸ hk''n))
    rw [hrEE1_eq] at hE1r
    exact hE1n hE1r
  have hDC : D ≠ C := fun h ↦ hDℓ (h ▸ hCℓ)
  have hDD1C : ¬ S.Collinear D D₁ C := fun ⟨L, hDL, hD1L, hCL⟩ ↦
    not_collinear_of_not_mem hS hDC hDk'' hCk'' hD1k'' ⟨L, hDL, hCL, hD1L⟩
  have hpar_E1B_D1C : S.Parallel n₁ rD1C :=
    hS.desargues_two E E₁ B D D₁ C n₁ n rEE1 rD1C k'' rDD1 k k₁ ℓ
      hEE1B hDD1C hED hE1D1 hC_ne_B
      hE1n1 hBn1 hEn hBn hEr hE1r
      hD1rC hCrC hDk'' hCk'' hDr' hD1r'
      hEk hDk hE1k1 hD1k1 hBℓ hCℓ
      hpar_EE1_DD1 (parallel_symm hk''n)
      hk_ne_k1 hℓ_ne_k1.symm hℓ_ne_k.symm
      (Or.inr ⟨parallel_trans hS hkℓ (parallel_symm hk1ℓ), hk1ℓ, hkℓ⟩)
  have hrD1C_eq : rD1C = k''₁ := eq_of_parallel_of_mem hS hD1rC hD1k''1
    (parallel_trans hS (parallel_symm hpar_E1B_D1C) (parallel_symm hk''1n1))
  have hCk''1 : S.Inc C k''₁ := hrD1C_eq ▸ hCrC
  have hk''1_not_par_ℓ : ¬ S.Parallel k''₁ ℓ := by
    refine not_parallel_of_inter_of_parallel hS hBn1 hBℓ ?_ hk''1n1
    intro h
    exact hE1ℓ (h ▸ hE1n1)
  exact inter_unique hS hk''1_not_par_ℓ hCk''1 hCℓ hC'k''1 hC'ℓ

private lemma construct_isSymmetricPoint {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {A B E : Pt} {ℓ : Ln} (hAB : A ≠ B)
    (hAℓ : S.Inc A ℓ) (hBℓ : S.Inc B ℓ) (hEℓ : ¬ S.Inc E ℓ) :
    ∃ (C : Pt) (k m k' n k'' : Ln) (D : Pt),
      S.Inc E k ∧ S.Parallel k ℓ ∧ S.Inc A m ∧ S.Inc E m ∧ S.Inc B k' ∧ S.Parallel k' m ∧
      S.Inc D k ∧ S.Inc D k' ∧ S.Inc E n ∧ S.Inc B n ∧ S.Inc D k'' ∧ S.Parallel k'' n ∧
      S.Inc C ℓ ∧ S.Inc C k'' := by
  obtain ⟨k, ⟨hEk, hk_disj⟩, _⟩ := hS.exists_unique_parallel ℓ E hEℓ
  have hkℓ : S.Parallel k ℓ := Or.inr hk_disj
  have hEA : E ≠ A := fun h ↦ hEℓ (h ▸ hAℓ)
  have hEB : E ≠ B := fun h ↦ hEℓ (h ▸ hBℓ)
  obtain ⟨m, hAm, hEm⟩ := line_through hS A E hEA.symm
  have hmℓ_ne : m ≠ ℓ := fun h ↦ hEℓ (h ▸ hEm)
  have hBm : ¬ S.Inc B m := fun hBm ↦ hmℓ_ne (eq_line_of_mem_of_mem hS hAB hAm hBm hAℓ hBℓ)
  obtain ⟨k', ⟨hBk', hk'_disj⟩, _⟩ := hS.exists_unique_parallel m B hBm
  have hk'm : S.Parallel k' m := Or.inr hk'_disj
  have hkk'_not : ¬ S.Parallel k k' := by
    intro hpar
    have hmℓ := parallel_trans hS (parallel_symm hk'm) (parallel_trans hS (parallel_symm hpar) hkℓ)
    exact hmℓ_ne (eq_of_parallel_of_mem hS hAm hAℓ hmℓ)
  obtain ⟨D, hDk, hDk'⟩ := exists_inter_of_not_parallel hkk'_not
  obtain ⟨n, hEn, hBn⟩ := line_through hS E B hEB
  have hnℓ_ne : n ≠ ℓ := fun h ↦ hEℓ (h ▸ hEn)
  have hDn : ¬ S.Inc D n := by
    intro hDn
    have hDℓ : ¬ S.Inc D ℓ := fun hDℓ ↦ hk_disj ⟨D, hDk, hDℓ⟩
    have hED : E ≠ D := by
      intro h
      rw [← h] at hDk'
      have hm_eq_k' : m = k' := eq_of_parallel_of_mem hS hEm hDk' (parallel_symm hk'm)
      exact hBm (hm_eq_k' ▸ hBk')
    have hn_eq_k : n = k := eq_line_of_mem_of_mem hS hED hEn hDn hEk hDk
    have hk_eq_ℓ : k = ℓ := eq_of_parallel_of_mem hS (hn_eq_k ▸ hBn) hBℓ hkℓ
    exact hDℓ (hk_eq_ℓ ▸ hDk)
  obtain ⟨k'', ⟨hDk'', hk''_disj⟩, _⟩ := hS.exists_unique_parallel n D hDn
  have hk''n : S.Parallel k'' n := Or.inr hk''_disj
  have hℓk''_not : ¬ S.Parallel ℓ k'' := by
    intro hpar
    have hℓn := parallel_trans hS hpar hk''n
    exact hnℓ_ne (eq_of_parallel_of_mem hS hBn hBℓ (parallel_symm hℓn))
  obtain ⟨C, hCℓ, hCk''⟩ := exists_inter_of_not_parallel hℓk''_not
  exact ⟨C, k, m, k', n, k'', D, hEk, hkℓ, hAm, hEm,
    hBk', hk'm, hDk, hDk', hEn, hBn, hDk'', hk''n, hCℓ, hCk''⟩

/-- **The symmetric point does not depend on the choices.** In a metric Wu plane, if $C$ and $C'$
are both symmetric points of $A$ with respect to $B$ (possibly through different choices of the
point $E$ and of the auxiliary lines), then $C = C'$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in *Dick de
Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and F. Yang),
Outstanding Contributions to Logic, Springer, 2024, pp. 353–377, doi:10.1007/978-3-031-47921-2_12;
read as arXiv:2012.03250v2, <https://arxiv.org/abs/2012.03250v2>: Section 2, p. 8 (the construction
of the symmetric point, whose independence of the choices the source attributes to Desargues'
axioms). The source does not prove it. -/
public theorem WuStructure.IsMetricWuPlane.isSymmetricPoint_unique {Pt Ln : Type*}
    {S : WuStructure Pt Ln} (hS : S.IsMetricWuPlane) {A B C C' : Pt}
    (hC : S.IsSymmetricPoint A B C) (hC' : S.IsSymmetricPoint A B C') : C = C' := by
  rcases hC with ⟨rfl, rfl⟩ | ⟨hAB, ℓ, k, m, k', n, k'', E, D, hAℓ, hBℓ, hEℓ, hEk, hkℓ, hAm, hEm,
      hBk', hk'm, hDk, hDk', hEn, hBn, hDk'', hk''n, hCℓ, hCk''⟩
  · rcases hC' with ⟨_, rfl⟩ | ⟨hne, _⟩
    · rfl
    · exact absurd rfl hne
  · rcases hC' with ⟨rfl, _⟩ | ⟨_, ℓ₁, k₁, m₁, k'₁, n₁, k''₁, E₁, D₁, hAℓ1, hBℓ1, hE1ℓ1,
        hE1k1, hk1ℓ1, hAm1, hE1m1, hBk'1, hk'1m1, hD1k1, hD1k'1, hE1n1, hBn1, hD1k''1, hk''1n1,
        hC'ℓ1, hC'k''1⟩
    · exact absurd rfl hAB
    · classical
      have hℓ1 : ℓ₁ = ℓ := eq_line_of_mem_of_mem hS hAB hAℓ1 hBℓ1 hAℓ hBℓ
      rw [hℓ1] at hE1ℓ1 hk1ℓ1 hC'ℓ1
      classical
      obtain ⟨E₂, hE2_not⟩ := exists_point_not_mem_finset hS {ℓ, k, m, n, k₁, m₁, n₁}
      have hE2ℓ : ¬ S.Inc E₂ ℓ := hE2_not ℓ (by simp)
      obtain ⟨C₂, k₂, m₂, k'₂, n₂, k''₂, D₂, hE2k2, hk2ℓ2, hAm2, hE2m2, hBk'2, hk'2m2,
        hD2k2, hD2k'2, hE2n2, hBn2, hD2k''2, hk''2n2, hC2ℓ2, hC2k''2⟩ :=
        construct_isSymmetricPoint hS hAB hAℓ hBℓ hE2ℓ
      have hC_eq : C = C₂ := isSymmetricPoint_unique_off hS hAB
        hAℓ hBℓ hEℓ hEk hkℓ hAm hEm hBk' hk'm hDk hDk' hEn hBn hDk'' hk''n hCℓ hCk''
        hE2ℓ hE2k2 hk2ℓ2 hAm2 hE2m2 hBk'2 hk'2m2 hD2k2 hD2k'2 hE2n2 hBn2 hD2k''2 hk''2n2
        hC2ℓ2 hC2k''2 (hE2_not k (by simp)) (hE2_not m (by simp)) (hE2_not n (by simp))
      have hC'_eq : C' = C₂ := isSymmetricPoint_unique_off hS hAB
        hAℓ hBℓ hE1ℓ1 hE1k1 hk1ℓ1 hAm1 hE1m1 hBk'1 hk'1m1 hD1k1 hD1k'1 hE1n1 hBn1
        hD1k''1 hk''1n1 hC'ℓ1 hC'k''1
        hE2ℓ hE2k2 hk2ℓ2 hAm2 hE2m2 hBk'2 hk'2m2 hD2k2 hD2k'2 hE2n2 hBn2 hD2k''2 hk''2n2
        hC2ℓ2 hC2k''2 (hE2_not k₁ (by simp)) (hE2_not m₁ (by simp)) (hE2_not n₁ (by simp))
      exact hC_eq.trans hC'_eq.symm

private lemma isSymmetricPoint_exists {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) (A B : Pt) : ∃ C : Pt, S.IsSymmetricPoint A B C := by
  by_cases hAB : A = B
  · subst hAB; exact ⟨A, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨ℓ, hAℓ, hBℓ⟩ := line_through hS A B hAB
    obtain ⟨E, hEℓ⟩ := exists_point_off_line hS ℓ
    obtain ⟨C, k, m, k', n, k'', D, hEk, hkℓ, hAm, hEm, hBk', hk'm, hDk, hDk',
      hEn, hBn, hDk'', hk''n, hCℓ, hCk''⟩ := construct_isSymmetricPoint hS hAB hAℓ hBℓ hEℓ
    exact ⟨C, Or.inr ⟨hAB, ℓ, k, m, k', n, k'', E, D, hAℓ, hBℓ, hEℓ, hEk, hkℓ, hAm, hEm,
      hBk', hk'm, hDk, hDk', hEn, hBn, hDk'', hk''n, hCℓ, hCk''⟩⟩

private lemma isSymmetricPoint_ne_left {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {A B C : Pt} (hAB : A ≠ B) (hC : S.IsSymmetricPoint A B C) :
    C ≠ A := by
  rcases hC with ⟨h, _⟩ | ⟨_, ℓ, k, m, k', n, k'', E, D, hAℓ, hBℓ, hEℓ, hEk, hkℓ, hAm, hEm,
      hBk', hk'm, hDk, hDk', hEn, hBn, hDk'', hk''n, hCℓ, hCk''⟩
  · exact absurd h hAB
  · intro hCA
    have hDℓ : ¬ S.Inc D ℓ := fun hDℓ ↦ by
      have hk_eq_ℓ : k = ℓ := eq_of_parallel_of_mem hS hDk hDℓ hkℓ
      rw [hk_eq_ℓ] at hEk
      exact hEℓ hEk
    have hA_ne : ¬ S.Collinear A E D := by
      rintro ⟨L, hAL, hEL, hDL⟩
      have hmL : L = m := eq_line_of_mem_of_mem hS (fun h ↦ by rw [← h] at hEℓ; exact hEℓ hAℓ)
        hAL hEL hAm hEm
      have hk'm_eq : k' = m := eq_of_parallel_of_mem hS hDk' (hmL ▸ hDL) hk'm
      have hBm : S.Inc B m := hk'm_eq ▸ hBk'
      have hmℓ : m = ℓ := eq_line_of_mem_of_mem hS hAB hAm hBm hAℓ hBℓ
      rw [hmℓ] at hEm
      exact hEℓ hEm
    let a : ℕ → Pt := fun i ↦ if i % 2 = 0 then A else B
    have h1 : S.InfLinesStep ℓ E D A (a 1) :=
      ⟨hBℓ, k', m, hDk', hBk', hAm, hEm, hk'm⟩
    have h2 : S.InfLinesStep ℓ E D (a 1) (a 2) := by
      have ha2 : a 2 = A := rfl
      rw [ha2, ← hCA]
      exact ⟨hCℓ, k'', n, hDk'', hCk'', hBn, hEn, hk''n⟩
    have h3 : S.InfLinesStep ℓ E D (a 2) (a 3) :=
      ⟨hBℓ, k', m, hDk', hBk', hAm, hEm, hk'm⟩
    have h13 := hS.infLines 1 3 le_rfl (by omega) A E D ℓ k hA_ne hAℓ hEℓ hDℓ hEk hDk hkℓ
      a h1 (fun j hj hjn ↦ by
        rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
        · exact h2
        · exact h3)
    exact h13 (by simp [a])

private lemma isSymmetricPoint_ne_right {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {A B C : Pt} (hAB : A ≠ B) (hC : S.IsSymmetricPoint A B C) :
    C ≠ B := by
  rcases hC with ⟨h, _⟩ | ⟨_, ℓ, k, m, k', n, k'', E, D, hAℓ, hBℓ, hEℓ, hEk, hkℓ, hAm, hEm,
      hBk', hk'm, hDk, hDk', hEn, hBn, hDk'', hk''n, hCℓ, hCk''⟩
  · exact absurd h hAB
  · intro hCB
    have hkn : k'' = n := eq_of_parallel_of_mem hS (hCB ▸ hCk'') hBn hk''n
    have hDn : S.Inc D n := hkn ▸ hDk''
    have hDℓ : ¬ S.Inc D ℓ := fun hDℓ ↦ by
      have hk_eq_ℓ : k = ℓ := eq_of_parallel_of_mem hS hDk hDℓ hkℓ
      rw [hk_eq_ℓ] at hEk
      exact hEℓ hEk
    have hED : E ≠ D := by
      intro h
      rw [h] at hEm
      have hk'm_eq : k' = m := eq_of_parallel_of_mem hS hDk' hEm hk'm
      have hBm : S.Inc B m := hk'm_eq ▸ hBk'
      have hmℓ : m = ℓ := eq_line_of_mem_of_mem hS hAB hAm hBm hAℓ hBℓ
      rw [hmℓ, ← h] at hEm
      exact hEℓ hEm
    have hn_eq_k : n = k := eq_line_of_mem_of_mem hS hED hEn hDn hEk hDk
    have hk_eq_ℓ : k = ℓ := eq_of_parallel_of_mem hS (hn_eq_k ▸ hBn) hBℓ hkℓ
    rw [hk_eq_ℓ] at hEk
    exact hEℓ hEk

private lemma isSymmetricPoint_symm {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {A B C : Pt} (hC : S.IsSymmetricPoint A B C) :
    S.IsSymmetricPoint C B A := by
  rcases hC with ⟨rfl, rfl⟩ | ⟨hAB, ℓ, k, m, k', n, k'', E, D, hAℓ, hBℓ, hEℓ, hEk, hkℓ, hAm, hEm,
      hBk', hk'm, hDk, hDk', hEn, hBn, hDk'', hk''n, hCℓ, hCk''⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · have hCB := isSymmetricPoint_ne_right hS hAB (Or.inr ⟨hAB, ℓ, k, m, k', n, k'', E, D,
      hAℓ, hBℓ, hEℓ, hEk, hkℓ, hAm, hEm, hBk', hk'm, hDk, hDk', hEn, hBn, hDk'', hk''n,
      hCℓ, hCk''⟩)
    have hDℓ : ¬ S.Inc D ℓ := fun hDℓ ↦ by
      have hk_eq_ℓ : k = ℓ := eq_of_parallel_of_mem hS hDk hDℓ hkℓ
      rw [hk_eq_ℓ] at hEk
      exact hEℓ hEk
    exact Or.inr ⟨hCB, ℓ, k, k'', n, k', m, D, E, hCℓ, hBℓ, hDℓ, hDk, hkℓ, hCk'', hDk'',
      hBn, parallel_symm hk''n, hEk, hEn, hDk', hBk', hEm, parallel_symm hk'm, hAℓ, hAm⟩

private lemma isSymmetricPoint_of_isMidpoint {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {A B M : Pt} (hM : S.IsMidpoint A B M) :
    S.IsSymmetricPoint A M B := by
  rcases hM with ⟨rfl, rfl⟩ | ⟨hAB, ℓ, ℓ', n, k, M', B', hAℓ, hBℓ, hℓ', hAℓ', hM'ℓ', hM'A, hB',
      hB'n, hBn, hM'k, hkn, hMℓ, hMk⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · have hM'ℓ : ¬ S.Inc M' ℓ := fun h ↦
      hℓ' (eq_line_of_mem_of_mem hS hM'A.symm hAℓ' hM'ℓ' hAℓ h)
    have hB'ℓ' : S.Inc B' ℓ' := by
      rcases hB' with ⟨h, _⟩ | ⟨_, L, _, _, _, _, _, _, _, hAL, hM'L, _, _, _, _, _, _, _, _,
          _, _, _, _, _, hB'L, _⟩
      · exact absurd h hM'A.symm
      · exact eq_line_of_mem_of_mem hS hM'A.symm hAL hM'L hAℓ' hM'ℓ' ▸ hB'L
    have hMA : M ≠ A := by
      intro hMA
      rw [hMA] at hMk
      have hkℓ' : k = ℓ' := (eq_line_of_mem_of_mem hS hM'A.symm hAℓ' hM'ℓ' hMk hM'k).symm
      have hnℓ' : n = ℓ' := eq_of_parallel_of_mem hS hB'n hB'ℓ'
        (parallel_trans hS (parallel_symm hkn) (hkℓ' ▸ parallel_refl S ℓ'))
      rw [hnℓ'] at hBn
      exact hℓ' (eq_line_of_mem_of_mem hS hAB hAℓ' hBn hAℓ hBℓ)
    have hMℓ' : ¬ S.Inc M ℓ' := fun h ↦
      hℓ' (eq_line_of_mem_of_mem hS hMA.symm hAℓ' h hAℓ hMℓ)
    obtain ⟨C₁, k₁, m₁, k'₁, n₁, k''₁, D₁, hE1k1, hk1ℓ', hAm1, hE1m1, hBk'1, hk'1m1,
      hD1k1, hD1k'1, hE1n1, hBn1, hD1k''1, hk''1n1, hC1ℓ', hC1k''1⟩ :=
      construct_isSymmetricPoint hS hM'A.symm hAℓ' hM'ℓ' hMℓ'
    have hC1_eq : C₁ = B' := hS.isSymmetricPoint_unique
      (Or.inr ⟨hM'A.symm, ℓ', k₁, m₁, k'₁, n₁, k''₁, M, D₁, hAℓ', hM'ℓ', hMℓ',
        hE1k1, hk1ℓ', hAm1, hE1m1, hBk'1, hk'1m1, hD1k1, hD1k'1, hE1n1, hBn1, hD1k''1, hk''1n1,
        hC1ℓ', hC1k''1⟩) hB'
    subst hC1_eq
    have hm1_eq : m₁ = ℓ := eq_line_of_mem_of_mem hS hMA.symm hAm1 hE1m1 hAℓ hMℓ
    have hn1_eq : n₁ = k := eq_line_of_mem_of_mem hS (fun h ↦ by rw [← h] at hM'ℓ; exact hM'ℓ hMℓ)
      hE1n1 hBn1 hMk hM'k
    have hk''1_eq : k''₁ = n := eq_of_parallel_of_mem hS hC1k''1 hB'n
      (parallel_trans hS hk''1n1 (hn1_eq ▸ hkn))
    have hBn_k''1 : S.Inc B k''₁ := hk''1_eq ▸ hBn
    exact Or.inr ⟨hMA.symm, ℓ, k'₁, ℓ', k₁, k, k''₁, M', D₁, hAℓ, hMℓ, hM'ℓ,
      hBk'1, hm1_eq ▸ hk'1m1, hAℓ', hM'ℓ', hE1k1, hk1ℓ', hD1k'1, hD1k1,
      hM'k, hMk, hD1k''1, hn1_eq ▸ hk''1n1, hBℓ, hBn_k''1⟩

private lemma isMidpoint_of_isSymmetricPoint {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {A B M : Pt} (hC : S.IsSymmetricPoint A M B) :
    S.IsMidpoint A B M := by
  rcases hC with ⟨rfl, rfl⟩ | ⟨hAM, ℓ, k, m, k', n, k'', E, D, hAℓ, hMℓ, hEℓ, hEk, hkℓ, hAm, hEm,
      hBk', hk'm, hDk, hDk', hEn, hMn, hDk'', hk''n, hBℓ, hBk''⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · have hBA := isSymmetricPoint_ne_left hS hAM (Or.inr ⟨hAM, ℓ, k, m, k', n, k'', E, D,
      hAℓ, hMℓ, hEℓ, hEk, hkℓ, hAm, hEm, hBk', hk'm, hDk, hDk', hEn, hMn, hDk'', hk''n,
      hBℓ, hBk''⟩)
    -- Use `M' = E` and `ℓ' = m` (`m ≠ ℓ`).
    have hmℓ : m ≠ ℓ := fun h ↦ hEℓ (h ▸ hEm)
    have hEA : E ≠ A := fun h ↦ by rw [h] at hEℓ; exact hEℓ hAℓ
    obtain ⟨B', k₂, m₂, k'₂, n₂, k''₂, D₂, hE2k2, hk2m, hAm2, hE2m2, hBk'2, hk'2m2,
      hD2k2, hD2k'2, hE2n2, hBn2, hD2k''2, hk''2n2, hB'm, hB'k''2⟩ :=
      construct_isSymmetricPoint hS hEA.symm hAm hEm (fun h ↦ hmℓ (eq_line_of_mem_of_mem hS hAM
        hAℓ hMℓ hAm h |>.symm))
    have hB' : S.IsSymmetricPoint A E B' :=
      Or.inr ⟨hEA.symm, m, k₂, m₂, k'₂, n₂, k''₂, M, D₂, hAm, hEm,
        fun h ↦ hmℓ (eq_line_of_mem_of_mem hS hAM hAℓ hMℓ hAm h |>.symm),
        hE2k2, hk2m, hAm2, hE2m2, hBk'2, hk'2m2, hD2k2, hD2k'2, hE2n2, hBn2, hD2k''2, hk''2n2,
        hB'm, hB'k''2⟩
    have hm2_eq : m₂ = ℓ := eq_line_of_mem_of_mem hS hAM hAm2 hE2m2 hAℓ hMℓ
    have hk2_eq : k₂ = k' := eq_of_parallel_of_mem hS hE2k2 hBk'
      (parallel_trans hS hk2m (parallel_symm hk'm))
    have hk'2_eq : k'₂ = k := eq_of_parallel_of_mem hS hBk'2 hEk
      (parallel_trans hS hk'2m2 (hm2_eq ▸ parallel_symm hkℓ))
    have hD_eq : D₂ = D := by
      have hk'k_not : ¬ S.Parallel k' k := fun hpar ↦
        hmℓ (eq_of_parallel_of_mem hS hAm hAℓ
          (parallel_trans hS (parallel_symm hk'm) (parallel_trans hS hpar hkℓ)))
      exact inter_unique hS hk'k_not (hk2_eq ▸ hD2k2) (hk'2_eq ▸ hD2k'2) hDk' hDk
    have hn2_eq : n₂ = n := eq_line_of_mem_of_mem hS
      (fun h ↦ by rw [← h] at hEℓ; exact hEℓ hMℓ) hE2n2 hBn2 hMn hEn
    have hk''2_eq : k''₂ = k'' := eq_of_parallel_of_mem hS (hD_eq ▸ hD2k''2) hDk''
      (parallel_trans hS hk''2n2 (hn2_eq ▸ parallel_symm hk''n))
    have hB'k'' : S.Inc B' k'' := hk''2_eq ▸ hB'k''2
    exact Or.inr ⟨hBA.symm, ℓ, m, k'', n, E, B', hAℓ, hBℓ, hmℓ, hAm, hEm, hEA, hB',
      hB'k'', hBk'', hEn, parallel_symm hk''n, hMℓ, hMn⟩

private lemma isMidpoint_unique_off {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {A B M₁ M₂ : Pt} (hAB : A ≠ B)
    {ℓ ℓ' n k : Ln} {M' B' : Pt}
    (hAℓ : S.Inc A ℓ) (hBℓ : S.Inc B ℓ) (hℓ' : ℓ' ≠ ℓ) (hAℓ' : S.Inc A ℓ')
    (hM'ℓ' : S.Inc M' ℓ') (hM'A : M' ≠ A) (hB' : S.IsSymmetricPoint A M' B')
    (hB'n : S.Inc B' n) (hBn : S.Inc B n) (hM'k : S.Inc M' k) (hkn : S.Parallel k n)
    (hM1ℓ : S.Inc M₁ ℓ) (hM1k : S.Inc M₁ k)
    {ℓ'₂ n₂ k₂ : Ln} {M'₂ B'₂ : Pt}
    (hℓ'2 : ℓ'₂ ≠ ℓ) (hAℓ'2 : S.Inc A ℓ'₂)
    (hM'2ℓ'2 : S.Inc M'₂ ℓ'₂) (hM'2A : M'₂ ≠ A) (hB'2 : S.IsSymmetricPoint A M'₂ B'₂)
    (hB'2n2 : S.Inc B'₂ n₂) (hBn2 : S.Inc B n₂) (hM'2k2 : S.Inc M'₂ k₂) (hk2n2 : S.Parallel k₂ n₂)
    (hM2ℓ : S.Inc M₂ ℓ) (hM2k2 : S.Inc M₂ k₂)
    (hM'2_not_ℓ' : ¬ S.Inc M'₂ ℓ') (hM1_not_M'M'2 : ¬ S.Collinear M' M'₂ M₁) : M₁ = M₂ := by
  have hM'ℓ : ¬ S.Inc M' ℓ := fun h ↦ hℓ' (eq_line_of_mem_of_mem hS hM'A.symm hAℓ' hM'ℓ' hAℓ h)
  have hM'2ℓ : ¬ S.Inc M'₂ ℓ := fun h ↦
    hℓ'2 (eq_line_of_mem_of_mem hS hM'2A.symm hAℓ'2 hM'2ℓ'2 hAℓ h)
  have hℓ'2_ne : ℓ'₂ ≠ ℓ' := fun h ↦ by rw [← h] at hM'2_not_ℓ'; exact hM'2_not_ℓ' hM'2ℓ'2
  have hM'_not_ℓ'2 : ¬ S.Inc M' ℓ'₂ := fun h ↦
    hℓ'2_ne (eq_line_of_mem_of_mem hS hM'A.symm hAℓ'2 h hAℓ' hM'ℓ')
  have hM'2_ne_M' : M'₂ ≠ M' := fun h ↦ by
    rw [h] at hM'2_not_ℓ'; exact hM'2_not_ℓ' hM'ℓ'
  obtain ⟨C₁, k₁, m₁, k'₁, n₁, k''₁, D₁, hE1k1, hk1ℓ', hAm1, hE1m1, hBk'1, hk'1m1,
    hD1k1, hD1k'1, hE1n1, hBn1, hD1k''1, hk''1n1, hC1ℓ', hC1k''1⟩ :=
    construct_isSymmetricPoint hS hM'A.symm hAℓ' hM'ℓ' hM'2_not_ℓ'
  have hC1_eq : C₁ = B' := hS.isSymmetricPoint_unique
    (Or.inr ⟨hM'A.symm, ℓ', k₁, m₁, k'₁, n₁, k''₁, M'₂, D₁, hAℓ', hM'ℓ', hM'2_not_ℓ',
      hE1k1, hk1ℓ', hAm1, hE1m1, hBk'1, hk'1m1, hD1k1, hD1k'1, hE1n1, hBn1, hD1k''1, hk''1n1,
      hC1ℓ', hC1k''1⟩) hB'
  subst hC1_eq
  obtain ⟨C₂, k₂', m₂', k'₂', n₂', k''₂', D₂, hE2k2, hk2ℓ'2, hAm2, hE2m2, hBk'2, hk'2m2,
    hD2k2, hD2k'2, hE2n2, hBn2', hD2k''2, hk''2n2, hC2ℓ'2, hC2k''2⟩ :=
    construct_isSymmetricPoint hS hM'2A.symm hAℓ'2 hM'2ℓ'2 hM'_not_ℓ'2
  have hC2_eq : C₂ = B'₂ := hS.isSymmetricPoint_unique
    (Or.inr ⟨hM'2A.symm, ℓ'₂, k₂', m₂', k'₂', n₂', k''₂', M', D₂, hAℓ'2, hM'2ℓ'2, hM'_not_ℓ'2,
      hE2k2, hk2ℓ'2, hAm2, hE2m2, hBk'2, hk'2m2, hD2k2, hD2k'2, hE2n2, hBn2', hD2k''2, hk''2n2,
      hC2ℓ'2, hC2k''2⟩) hB'2
  subst hC2_eq
  have hm1_eq : m₁ = ℓ'₂ := eq_line_of_mem_of_mem hS hM'2A.symm hAm1 hE1m1 hAℓ'2 hM'2ℓ'2
  have hm2_eq : m₂' = ℓ' := eq_line_of_mem_of_mem hS hM'A.symm hAm2 hE2m2 hAℓ' hM'ℓ'
  have hk1_eq : k₁ = k'₂' := eq_of_parallel_of_mem hS hE1k1 hBk'2
    (parallel_trans hS hk1ℓ' (hm2_eq ▸ parallel_symm hk'2m2))
  have hk'1_eq : k'₁ = k₂' := eq_of_parallel_of_mem hS hBk'1 hE2k2
    (parallel_trans hS hk'1m1 (hm1_eq ▸ parallel_symm hk2ℓ'2))
  have hk1_not_par : ¬ S.Parallel k₁ k'₁ := by
    intro hpar
    have hℓ'ℓ'2 := parallel_trans hS (parallel_symm hk1ℓ')
      (parallel_trans hS hpar (hm1_eq ▸ hk'1m1))
    exact hℓ'2_ne (eq_of_parallel_of_mem hS hAℓ'2 hAℓ' (parallel_symm hℓ'ℓ'2))
  have hD_eq : D₁ = D₂ :=
    inter_unique hS hk1_not_par hD1k1 hD1k'1 (hk1_eq ▸ hD2k'2) (hk'1_eq ▸ hD2k2)
  have hn1_eq : n₁ = n₂' := eq_line_of_mem_of_mem hS hM'2_ne_M'
    hE1n1 hBn1 hBn2' hE2n2
  have hk''1_eq : k''₁ = k''₂' := eq_of_parallel_of_mem hS hD1k''1 (hD_eq ▸ hD2k''2)
    (parallel_trans hS hk''1n1 (hn1_eq ▸ parallel_symm hk''2n2))
  have hC2k''1 : S.Inc C₂ k''₁ := hk''1_eq ▸ hC2k''2
  have hC1_ne_A : C₁ ≠ A := isSymmetricPoint_ne_left hS hM'A.symm hB'
  have hC2_ne_A : C₂ ≠ A := isSymmetricPoint_ne_left hS hM'2A.symm hB'2
  have hC1_ne_C2 : C₁ ≠ C₂ := fun h ↦ hC1_ne_A
    (inter_unique hS (fun hpar ↦ hℓ'2_ne (eq_of_parallel_of_mem hS hAℓ'2 hAℓ' (parallel_symm hpar)))
      hC1ℓ' (h ▸ hC2ℓ'2) hAℓ' hAℓ'2)
  have hM'C1 : M' ≠ C₁ := (isSymmetricPoint_ne_right hS hM'A.symm hB').symm
  have hM'2C2 : M'₂ ≠ C₂ := (isSymmetricPoint_ne_right hS hM'2A.symm hB'2).symm
  have hM1B : M₁ ≠ B := by
    intro h
    have hkn_eq : k = n := eq_of_parallel_of_mem hS (h ▸ hM1k) hBn hkn
    have hn_eq_ℓ' : n = ℓ' := eq_line_of_mem_of_mem hS hM'C1 (hkn_eq ▸ hM'k) hB'n hM'ℓ' hC1ℓ'
    rw [hn_eq_ℓ'] at hBn
    exact hℓ' (eq_line_of_mem_of_mem hS hAB hAℓ' hBn hAℓ hBℓ)
  have hM'2M1 : M'₂ ≠ M₁ := fun h ↦ hM'2ℓ (h ▸ hM1ℓ)
  obtain ⟨rM'2M1, hM'2r, hM1r⟩ := line_through hS M'₂ M₁ hM'2M1
  have hC1C2B : ¬ S.Collinear C₁ C₂ B := by
    rintro ⟨L, hC1L, hC2L, hBL⟩
    have hLk''1 : L = k''₁ := eq_line_of_mem_of_mem hS hC1_ne_C2 hC1L hC2L hC1k''1 hC2k''1
    have hBk''1 : S.Inc B k''₁ := hLk''1 ▸ hBL
    have hC1_ne_B : C₁ ≠ B := fun h ↦ by
      rw [h] at hC1ℓ'
      exact hℓ' (eq_line_of_mem_of_mem hS hAB hAℓ' hC1ℓ' hAℓ hBℓ)
    have hk''1_eq_n : k''₁ = n := eq_line_of_mem_of_mem hS hC1_ne_B hC1k''1 hBk''1 hB'n hBn
    have hn1_eq_k : n₁ = k := eq_of_parallel_of_mem hS hBn1 hM'k
      (parallel_trans hS (parallel_symm hk''1n1) (hk''1_eq_n ▸ parallel_symm hkn))
    exact hM1_not_M'M'2 ⟨k, hM'k, hn1_eq_k ▸ hE1n1, hM1k⟩
  have hpar_M'2M1_n2 : S.Parallel rM'2M1 n₂ :=
    hS.desargues_two M' M'₂ M₁ C₁ C₂ B rM'2M1 k n₁ n₂ n k''₁ ℓ' ℓ'₂ ℓ
      hM1_not_M'M'2 hC1C2B hM'C1 hM'2C2 hM1B
      hM'2r hM1r hM'k hM1k hBn1 hE1n1
      hB'2n2 hBn2 hB'n hBn hC1k''1 hC2k''1
      hM'ℓ' hC1ℓ' hM'2ℓ'2 hC2ℓ'2 hM1ℓ hBℓ
      (parallel_symm hk''1n1) hkn hℓ'2_ne.symm hℓ'2 hℓ'
      (Or.inl ⟨A, hAℓ', hAℓ'2, hAℓ⟩)
  have hr_eq : rM'2M1 = k₂ := eq_of_parallel_of_mem hS hM'2r hM'2k2
    (parallel_trans hS hpar_M'2M1_n2 (parallel_symm hk2n2))
  have hM1k2 : S.Inc M₁ k₂ := hr_eq ▸ hM1r
  have hk2_not_par_ℓ : ¬ S.Parallel k₂ ℓ := by
    refine not_parallel_of_inter_of_parallel hS hBn2 hBℓ ?_ hk2n2
    intro h
    have hB'2ℓ : S.Inc C₂ ℓ := h ▸ hB'2n2
    exact hC2_ne_A (inter_unique hS (fun hpar ↦ hℓ'2 (eq_of_parallel_of_mem hS hAℓ'2 hAℓ hpar))
      hC2ℓ'2 hB'2ℓ hAℓ'2 hAℓ)
  exact inter_unique hS hk2_not_par_ℓ hM1k2 hM1ℓ hM2k2 hM2ℓ

/-- **The midpoint does not depend on the choices.** In a metric Wu plane, if $M_1$ and $M_2$ are
both midpoints of $A$ and $B$ (possibly through different choices of the line $\ell'$, the point
$M'$ and the auxiliary lines), then $M_1 = M_2$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in *Dick de
Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and F. Yang),
Outstanding Contributions to Logic, Springer, 2024, pp. 353–377, doi:10.1007/978-3-031-47921-2_12;
read as arXiv:2012.03250v2, <https://arxiv.org/abs/2012.03250v2>: Section 2, p. 8 (the construction
of the midpoint and its independence of the choices). The source does not prove it. -/
public theorem WuStructure.IsMetricWuPlane.isMidpoint_unique {Pt Ln : Type*}
    {S : WuStructure Pt Ln} (hS : S.IsMetricWuPlane) {A B M₁ M₂ : Pt}
    (hM₁ : S.IsMidpoint A B M₁) (hM₂ : S.IsMidpoint A B M₂) : M₁ = M₂ := by
  classical
  rcases hM₁ with ⟨rfl, rfl⟩ | ⟨hAB, ℓ, ℓ', n, k, M', B', hAℓ, hBℓ, hℓ', hAℓ', hM'ℓ', hM'A, hB',
      hB'n, hBn, hM'k, hkn, hM1ℓ, hM1k⟩
  · rcases hM₂ with ⟨_, rfl⟩ | ⟨hne, _⟩
    · rfl
    · exact absurd rfl hne
  · rcases hM₂ with ⟨rfl, _⟩ | ⟨_, ℓ₂, ℓ'₂, n₂, k₂, M'₂, B'₂, hAℓ2, hBℓ2, hℓ'2, hAℓ'2, hM'2ℓ'2,
        hM'2A, hB'2, hB'2n2, hBn2, hM'2k2, hk2n2, hM2ℓ, hM2k2⟩
    · exact absurd rfl hAB
    · have hℓ2 : ℓ₂ = ℓ := eq_line_of_mem_of_mem hS hAB hAℓ2 hBℓ2 hAℓ hBℓ
      rw [hℓ2] at hℓ'2 hM2ℓ
      obtain ⟨M'₃, hM'3_not⟩ := exists_point_not_mem_finset hS {ℓ, ℓ', ℓ'₂, k, k₂}
      have hM'3ℓ : ¬ S.Inc M'₃ ℓ := hM'3_not ℓ (by simp)
      have hM'3A : M'₃ ≠ A := fun h ↦ hM'3ℓ (h ▸ hAℓ)
      obtain ⟨ℓ'₃, hAℓ'3, hM'3ℓ'3⟩ := line_through hS A M'₃ hM'3A.symm
      have hℓ'3 : ℓ'₃ ≠ ℓ := fun h ↦ hM'3ℓ (h ▸ hM'3ℓ'3)
      obtain ⟨B'₃, hB'3⟩ := isSymmetricPoint_exists hS A M'₃
      have hB'3_on_ℓ'3 : S.Inc B'₃ ℓ'₃ := by
        rcases hB'3 with ⟨hA, _⟩ | ⟨_, L, _, _, _, _, _, _, _, hAL, hM3L, _, _, _, _, _, _, _, _,
            _, _, _, _, _, hBL, _⟩
        · exact absurd hA hM'3A.symm
        · exact eq_line_of_mem_of_mem hS hM'3A.symm hAL hM3L hAℓ'3 hM'3ℓ'3 ▸ hBL
      have hB'3_ne_B : B'₃ ≠ B := by
        intro h
        have hB'3_ne_A := isSymmetricPoint_ne_left hS hM'3A.symm hB'3
        exact hℓ'3 (eq_line_of_mem_of_mem hS hB'3_ne_A hB'3_on_ℓ'3 hAℓ'3 (h ▸ hBℓ) hAℓ)
      obtain ⟨n₃, hB'3n3, hBn3⟩ := line_through hS B'₃ B hB'3_ne_B
      have hM'3n3 : ¬ S.Inc M'₃ n₃ := by
        intro hM'3n3
        have hB'3_ne_M'3 := isSymmetricPoint_ne_right hS hM'3A.symm hB'3
        have hn3_eq : n₃ = ℓ'₃ :=
          eq_line_of_mem_of_mem hS hB'3_ne_M'3 hB'3n3 hM'3n3 hB'3_on_ℓ'3 hM'3ℓ'3
        rw [hn3_eq] at hBn3
        exact hℓ'3 (eq_line_of_mem_of_mem hS hAB hAℓ'3 hBn3 hAℓ hBℓ)
      obtain ⟨k₃, ⟨hM'3k3, hk3_disj⟩, _⟩ := hS.exists_unique_parallel n₃ M'₃ hM'3n3
      have hk3n3 : S.Parallel k₃ n₃ := Or.inr hk3_disj
      have hk3_not_par_ℓ : ¬ S.Parallel k₃ ℓ := by
        refine not_parallel_of_inter_of_parallel hS hBn3 hBℓ ?_ hk3n3
        intro h
        rw [h] at hB'3n3
        exact hℓ'3 (eq_line_of_mem_of_mem hS (isSymmetricPoint_ne_left hS hM'3A.symm hB'3)
          hB'3_on_ℓ'3 hAℓ'3 hB'3n3 hAℓ)
      obtain ⟨M₃, hM3k3, hM3ℓ⟩ := exists_inter_of_not_parallel hk3_not_par_ℓ
      have hM1_not_M'M'3 : ¬ S.Collinear M' M'₃ M₁ := by
        rintro ⟨L, hM'L, hM'3L, hM1L⟩
        have hM1_ne_M' : M' ≠ M₁ := fun h ↦
          hℓ' (eq_line_of_mem_of_mem hS hM'A.symm hAℓ' hM'ℓ' hAℓ (h ▸ hM1ℓ))
        have hLk : L = k := eq_line_of_mem_of_mem hS hM1_ne_M' hM'L hM1L hM'k hM1k
        exact hM'3_not k (by simp) (hLk ▸ hM'3L)
      have hM2_not_M'2M'3 : ¬ S.Collinear M'₂ M'₃ M₂ := by
        rintro ⟨L, hM'2L, hM'3L, hM2L⟩
        have hM2_ne_M'2 : M'₂ ≠ M₂ := fun h ↦
          hℓ'2 (eq_line_of_mem_of_mem hS hM'2A.symm hAℓ'2 hM'2ℓ'2 hAℓ (h ▸ hM2ℓ))
        have hLk2 : L = k₂ := eq_line_of_mem_of_mem hS hM2_ne_M'2 hM'2L hM2L hM'2k2 hM2k2
        exact hM'3_not k₂ (by simp) (hLk2 ▸ hM'3L)
      have h13 : M₁ = M₃ := isMidpoint_unique_off hS hAB hAℓ hBℓ hℓ' hAℓ' hM'ℓ' hM'A hB'
        hB'n hBn hM'k hkn hM1ℓ hM1k hℓ'3 hAℓ'3 hM'3ℓ'3 hM'3A hB'3 hB'3n3 hBn3 hM'3k3 hk3n3
        hM3ℓ hM3k3 (hM'3_not ℓ' (by simp)) hM1_not_M'M'3
      have h23 : M₂ = M₃ := isMidpoint_unique_off hS hAB hAℓ hBℓ hℓ'2 hAℓ'2 hM'2ℓ'2 hM'2A hB'2
        hB'2n2 hBn2 hM'2k2 hk2n2 hM2ℓ hM2k2 hℓ'3 hAℓ'3 hM'3ℓ'3 hM'3A hB'3 hB'3n3 hBn3 hM'3k3 hk3n3
        hM3ℓ hM3k3 (hM'3_not ℓ'₂ (by simp)) hM2_not_M'2M'3
      exact h13.trans h23.symm

private lemma inter_unique_ne {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {ℓ₁ ℓ₂ : Ln} {P Q : Pt} (hne : ℓ₁ ≠ ℓ₂)
    (hP1 : S.Inc P ℓ₁) (hP2 : S.Inc P ℓ₂) (hQ1 : S.Inc Q ℓ₁) (hQ2 : S.Inc Q ℓ₂) :
    P = Q :=
  by_contra fun hPQ ↦ hne (eq_line_of_mem_of_mem hS hPQ hP1 hQ1 hP2 hQ2)

private lemma perp_of_perp_of_parallel {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {a b c : Ln} (hab : S.Perp a b) (hbc : S.Parallel b c) :
    S.Perp a c := by
  obtain ⟨P, _, _, hPc, _⟩ := hS.exists_two_points c
  obtain ⟨d, ⟨had, hPd⟩, _⟩ := hS.exists_unique_perp P a
  have hbd : S.Parallel b d := hS.parallel_of_perp a b d hab had
  have hcd : S.Parallel c d := parallel_trans hS (parallel_symm hbc) hbd
  exact (eq_of_parallel_of_mem hS hPc hPd hcd) ▸ had

private lemma perp_not_parallel {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {ℓ p : Ln} (hℓ : ¬ S.IsIsotropic ℓ) (hpℓ : S.Perp p ℓ) :
    ¬ S.Parallel p ℓ :=
  fun hpar ↦ hℓ (perp_of_perp_of_parallel hS ((hS.perp_comm p ℓ).mp hpℓ) hpar)

private lemma isSymmetricPoint_collinear {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {A B C : Pt} (hC : S.IsSymmetricPoint A B C) :
    S.Collinear A B C := by
  rcases hC with ⟨rfl, rfl⟩ | ⟨_, L, _, _, _, _, _, _, _, hAL, hBL, _, _, _, _, _, _, _, _, _, _,
      _, _, _, hCL, _⟩
  · obtain ⟨L, hCL, _⟩ := hS.exists_not_isotropic C
    exact ⟨L, hCL, hCL, hCL⟩
  · exact ⟨L, hAL, hBL, hCL⟩

private lemma isMidpoint_symm {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {A B M : Pt} (hM : S.IsMidpoint A B M) :
    S.IsMidpoint B A M :=
  isMidpoint_of_isSymmetricPoint hS
    (isSymmetricPoint_symm hS (isSymmetricPoint_of_isMidpoint hS hM))

private lemma sym_symm {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {A B : Pt} {ℓ : Ln} (h : S.Sym A ℓ B) :
    S.Sym B ℓ A := by
  rcases h with ⟨hAB, M, m, hM, hAm, hBm, hMℓ, hmℓ⟩ | ⟨rfl, hAℓ⟩
  · exact Or.inl ⟨hAB.symm, M, m, isMidpoint_symm hS hM, hBm, hAm, hMℓ, hmℓ⟩
  · exact Or.inr ⟨rfl, hAℓ⟩

private lemma sym_mem_perp {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {ℓ p : Ln}
    {A B : Pt} (hAB : S.Sym B ℓ A) (hAp : S.Inc A p) (hpℓ : S.Perp p ℓ) :
    S.Inc B p := by
  rcases hAB with ⟨_, M, m, _, hBm, hAm, _, hmℓ⟩ | ⟨rfl, _⟩
  · obtain ⟨_, _, huniq⟩ := hS.exists_unique_perp A ℓ
    have hmp : m = p := (huniq m ⟨(hS.perp_comm m ℓ).mp hmℓ, hAm⟩).trans
      (huniq p ⟨(hS.perp_comm p ℓ).mp hpℓ, hAp⟩).symm
    exact hmp ▸ hBm
  · exact hAp

private lemma sym_exists {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {ℓ : Ln} (hℓ : ¬ S.IsIsotropic ℓ) (A : Pt) :
    ∃ B : Pt, S.Sym B ℓ A := by
  by_cases hAℓ : S.Inc A ℓ
  · exact ⟨A, Or.inr ⟨rfl, hAℓ⟩⟩
  · obtain ⟨p, ⟨hℓp, hAp⟩, _⟩ := hS.exists_unique_perp A ℓ
    have hpℓ : S.Perp p ℓ := (hS.perp_comm p ℓ).mpr hℓp
    obtain ⟨M, hMp, hMℓ⟩ := exists_inter_of_not_parallel (perp_not_parallel hS hℓ hpℓ)
    have hMA : M ≠ A := fun h ↦ hAℓ (h ▸ hMℓ)
    obtain ⟨B, hB⟩ := isSymmetricPoint_exists hS A M
    have hBp : S.Inc B p := by
      obtain ⟨L, hAL, hML, hBL⟩ := isSymmetricPoint_collinear hS hB
      exact (eq_line_of_mem_of_mem hS hMA.symm hAL hML hAp hMp) ▸ hBL
    have hAB : A ≠ B := (isSymmetricPoint_ne_left hS hMA.symm hB).symm
    have hM_mid : S.IsMidpoint B A M := isMidpoint_symm hS (isMidpoint_of_isSymmetricPoint hS hB)
    exact ⟨B, Or.inl ⟨hAB.symm, M, p, hM_mid, hBp, hAp, hMℓ, hpℓ⟩⟩

private lemma isSymmetricPoint_of_sym {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {ℓ m : Ln}
    {A B M : Pt} (hAℓ : ¬ S.Inc A ℓ) (hAB : S.Sym B ℓ A)
    (hAm : S.Inc A m) (hmℓ : S.Perp m ℓ) (hMm : S.Inc M m) (hMℓ : S.Inc M ℓ) :
    S.IsSymmetricPoint A M B := by
  rcases hAB with ⟨hBA, M', m', hM', hBm', hAm', hM'ℓ, hm'ℓ⟩ | ⟨rfl, hAℓ'⟩
  · obtain ⟨_, _, huniq⟩ := hS.exists_unique_perp A ℓ
    have hm'm : m' = m := (huniq m' ⟨(hS.perp_comm m' ℓ).mp hm'ℓ, hAm'⟩).trans
      (huniq m ⟨(hS.perp_comm m ℓ).mp hmℓ, hAm⟩).symm
    have hm_ne_ℓ : m ≠ ℓ := fun h ↦ hAℓ (h ▸ hAm)
    have hM'm : S.Inc M' m := by
      obtain ⟨L, hBL, hML, hAL⟩ :=
        isSymmetricPoint_collinear hS (isSymmetricPoint_of_isMidpoint hS hM')
      exact hm'm ▸ (eq_line_of_mem_of_mem hS hBA hBL hAL hBm' hAm') ▸ hML
    have hM'M : M' = M := inter_unique_ne hS hm_ne_ℓ hM'm hM'ℓ hMm hMℓ
    exact hM'M ▸ isSymmetricPoint_of_isMidpoint hS (isMidpoint_symm hS hM')
  · exact absurd hAℓ' hAℓ

private lemma sym_unique {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {ℓ : Ln} (hℓ : ¬ S.IsIsotropic ℓ)
    {A B₁ B₂ : Pt} (h₁ : S.Sym B₁ ℓ A) (h₂ : S.Sym B₂ ℓ A) : B₁ = B₂ := by
  by_cases hAℓ : S.Inc A ℓ
  · have h_eq : ∀ {B}, S.Sym B ℓ A → B = A := by
      intro B hB
      rcases hB with ⟨hBA, M, m, hM, hBm, hAm, hMℓ, hmℓ⟩ | ⟨rfl, _⟩
      · have hm_ne_ℓ : m ≠ ℓ := fun h ↦ hℓ (h ▸ hmℓ)
        have hMm : S.Inc M m := by
          obtain ⟨L, hBL, hML, hAL⟩ :=
            isSymmetricPoint_collinear hS (isSymmetricPoint_of_isMidpoint hS hM)
          exact (eq_line_of_mem_of_mem hS hBA hBL hAL hBm hAm) ▸ hML
        have hMA : M = A := inter_unique_ne hS hm_ne_ℓ hMm hMℓ hAm hAℓ
        have hsym := isSymmetricPoint_of_isMidpoint hS hM
        rcases hsym with ⟨rfl, rfl⟩ | ⟨hBM, _⟩
        · exact absurd rfl hBA
        · exact absurd hMA.symm
            (isSymmetricPoint_ne_right hS hBM (isSymmetricPoint_of_isMidpoint hS hM))
      · rfl
    exact (h_eq h₁).trans (h_eq h₂).symm
  · obtain ⟨m, ⟨hℓm, hAm⟩, _⟩ := hS.exists_unique_perp A ℓ
    have hmℓ : S.Perp m ℓ := (hS.perp_comm m ℓ).mpr hℓm
    obtain ⟨M, hMm, hMℓ⟩ := exists_inter_of_not_parallel (perp_not_parallel hS hℓ hmℓ)
    exact hS.isSymmetricPoint_unique
      (isSymmetricPoint_of_sym hS hAℓ h₁ hAm hmℓ hMm hMℓ)
      (isSymmetricPoint_of_sym hS hAℓ h₂ hAm hmℓ hMm hMℓ)

private lemma sym_parallel_line {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {ℓ ℓ₁ : Ln} (hℓ : ¬ S.IsIsotropic ℓ)
    (hℓ1_ne : ℓ₁ ≠ ℓ) (hpar : S.Parallel ℓ₁ ℓ)
    {A₁ A₂ B₁ B₂ : Pt} (hA12 : A₁ ≠ A₂) (hA1ℓ1 : S.Inc A₁ ℓ₁) (hA2ℓ1 : S.Inc A₂ ℓ₁)
    (hB1 : S.Sym B₁ ℓ A₁) (hB2 : S.Sym B₂ ℓ A₂) :
    ∃ L : Ln, S.Inc B₁ L ∧ S.Inc B₂ L ∧ S.Parallel L ℓ := by
  have hA1ℓ : ¬ S.Inc A₁ ℓ := fun h ↦ hℓ1_ne (eq_of_parallel_of_mem hS hA1ℓ1 h hpar)
  have hA2ℓ : ¬ S.Inc A₂ ℓ := fun h ↦ hℓ1_ne (eq_of_parallel_of_mem hS hA2ℓ1 h hpar)
  obtain ⟨m₁, ⟨hℓm1, hA1m1⟩, _⟩ := hS.exists_unique_perp A₁ ℓ
  have hm1ℓ : S.Perp m₁ ℓ := (hS.perp_comm m₁ ℓ).mpr hℓm1
  obtain ⟨M₁, hM1m1, hM1ℓ⟩ := exists_inter_of_not_parallel (perp_not_parallel hS hℓ hm1ℓ)
  obtain ⟨m₂, ⟨hℓm2, hA2m2⟩, _⟩ := hS.exists_unique_perp A₂ ℓ
  have hm2ℓ : S.Perp m₂ ℓ := (hS.perp_comm m₂ ℓ).mpr hℓm2
  obtain ⟨M₂, hM2m2, hM2ℓ⟩ := exists_inter_of_not_parallel (perp_not_parallel hS hℓ hm2ℓ)
  have hm12_par : S.Parallel m₁ m₂ := hS.parallel_of_perp ℓ m₁ m₂ hℓm1 hℓm2
  have hm1_ne_ℓ1 : m₁ ≠ ℓ₁ := fun h ↦
    hℓ1_ne (eq_of_parallel_of_mem hS (h ▸ hM1m1) hM1ℓ hpar)
  have hm1_ne_m2 : m₁ ≠ m₂ := fun h ↦
    hm1_ne_ℓ1 (eq_line_of_mem_of_mem hS hA12 hA1m1 (h ▸ hA2m2) hA1ℓ1 hA2ℓ1)
  have hM12 : M₁ ≠ M₂ := fun h ↦
    hm1_ne_m2 (eq_of_parallel_of_mem hS hM1m1 (h ▸ hM2m2) hm12_par)
  have hA1_ne_M1 : A₁ ≠ M₁ := fun h ↦ hA1ℓ (h ▸ hM1ℓ)
  have hA2_not_m1 : ¬ S.Inc A₂ m₁ := fun h ↦
    hm1_ne_ℓ1 (eq_line_of_mem_of_mem hS hA12 hA1m1 h hA1ℓ1 hA2ℓ1)
  obtain ⟨C₁, k₁, m', k'₁, n₁, k''₁, D₁, hA2k1, hk1m1, hA1m', hA2m', hM1k'1, hk'1m',
      hD1k1, hD1k'1, hA2n1, hM1n1, hD1k''1, hk''1n1, hC1m1, hC1k''1⟩ :=
    construct_isSymmetricPoint hS hA1_ne_M1 hA1m1 hM1m1 hA2_not_m1
  have hC1_eq_B1 : C₁ = B₁ := hS.isSymmetricPoint_unique
    (Or.inr ⟨hA1_ne_M1, m₁, k₁, m', k'₁, n₁, k''₁, A₂, D₁, hA1m1, hM1m1, hA2_not_m1,
      hA2k1, hk1m1, hA1m', hA2m', hM1k'1, hk'1m', hD1k1, hD1k'1, hA2n1, hM1n1, hD1k''1, hk''1n1,
      hC1m1, hC1k''1⟩)
    (isSymmetricPoint_of_sym hS hA1ℓ hB1 hA1m1 hm1ℓ hM1m1 hM1ℓ)
  have hk1_eq_m2 : k₁ = m₂ :=
    eq_of_parallel_of_mem hS hA2k1 hA2m2 (parallel_trans hS hk1m1 hm12_par)
  have hm'_eq_ℓ1 : m' = ℓ₁ := eq_line_of_mem_of_mem hS hA12 hA1m' hA2m' hA1ℓ1 hA2ℓ1
  have hk'1_eq_ℓ : k'₁ = ℓ :=
    eq_of_parallel_of_mem hS hM1k'1 hM1ℓ (parallel_trans hS hk'1m' (hm'_eq_ℓ1 ▸ hpar))
  have hm2_ne_ℓ : m₂ ≠ ℓ := fun h ↦ hA2ℓ (h ▸ hA2m2)
  have hD1_eq_M2 : D₁ = M₂ :=
    inter_unique_ne hS hm2_ne_ℓ (hk1_eq_m2 ▸ hD1k1) (hk'1_eq_ℓ ▸ hD1k'1) hM2m2 hM2ℓ
  have hB1k''1 : S.Inc B₁ k''₁ := hC1_eq_B1 ▸ hC1k''1
  have hM2k''1 : S.Inc M₂ k''₁ := hD1_eq_M2 ▸ hD1k''1
  have hA2_ne_M2 : A₂ ≠ M₂ := fun h ↦ hA2ℓ (h ▸ hM2ℓ)
  have hM1_not_m2 : ¬ S.Inc M₁ m₂ := fun h ↦
    hm2_ne_ℓ (eq_line_of_mem_of_mem hS hM12 h hM2m2 hM1ℓ hM2ℓ)
  obtain ⟨C₂, k₂, m'', k'₂, n₂, k''₂, D₂, hM1k2, hk2m2, hA2m'', hM1m'', hM2k'2, hk'2m'',
      hD2k2, hD2k'2, hM1n2, hM2n2, hD2k''2, hk''2n2, hC2m2, hC2k''2⟩ :=
    construct_isSymmetricPoint hS hA2_ne_M2 hA2m2 hM2m2 hM1_not_m2
  have hC2_eq_B2 : C₂ = B₂ := hS.isSymmetricPoint_unique
    (Or.inr ⟨hA2_ne_M2, m₂, k₂, m'', k'₂, n₂, k''₂, M₁, D₂, hA2m2, hM2m2, hM1_not_m2,
      hM1k2, hk2m2, hA2m'', hM1m'', hM2k'2, hk'2m'', hD2k2, hD2k'2, hM1n2, hM2n2, hD2k''2,
      hk''2n2, hC2m2, hC2k''2⟩)
    (isSymmetricPoint_of_sym hS hA2ℓ hB2 hA2m2 hm2ℓ hM2m2 hM2ℓ)
  have hk2_eq_m1 : k₂ = m₁ :=
    eq_of_parallel_of_mem hS hM1k2 hM1m1 (parallel_trans hS hk2m2 (parallel_symm hm12_par))
  have hA2_ne_M1 : A₂ ≠ M₁ := fun h ↦ hA2ℓ (h ▸ hM1ℓ)
  have hm''_eq_n1 : m'' = n₁ := eq_line_of_mem_of_mem hS hA2_ne_M1 hA2m'' hM1m'' hA2n1 hM1n1
  have hk'2_eq_k''1 : k'₂ = k''₁ := eq_of_parallel_of_mem hS hM2k'2 hM2k''1
    (parallel_trans hS hk'2m'' (hm''_eq_n1 ▸ parallel_symm hk''1n1))
  have hm1_ne_k''1 : m₁ ≠ k''₁ := fun h ↦
    hA1ℓ ((eq_line_of_mem_of_mem hS hM12 hM1m1 (h ▸ hM2k''1) hM1ℓ hM2ℓ) ▸ hA1m1)
  have hD2_eq_B1 : D₂ = B₁ :=
    inter_unique_ne hS hm1_ne_k''1 (hk2_eq_m1 ▸ hD2k2) (hk'2_eq_k''1 ▸ hD2k'2)
      (hC1_eq_B1 ▸ hC1m1) hB1k''1
  have hn2_eq_ℓ : n₂ = ℓ := eq_line_of_mem_of_mem hS hM12 hM1n2 hM2n2 hM1ℓ hM2ℓ
  exact ⟨k''₂, hD2_eq_B1 ▸ hD2k''2, hC2_eq_B2 ▸ hC2k''2, hn2_eq_ℓ ▸ hk''2n2⟩

private lemma sym_collinear_inter {Pt Ln : Type*} {S : WuStructure Pt Ln}
    (hS : S.IsMetricWuPlane) {ℓ ℓ₁ : Ln} (hℓ : ¬ S.IsIsotropic ℓ)
    (hℓ1_ne : ℓ₁ ≠ ℓ) {P X Y X' Y' : Pt}
    (hPℓ1 : S.Inc P ℓ₁) (hPℓ : S.Inc P ℓ)
    (hXℓ1 : S.Inc X ℓ₁) (hYℓ1 : S.Inc Y ℓ₁)
    (hXP : X ≠ P) (hYP : Y ≠ P) (hXY : X ≠ Y)
    (hX' : S.Sym X' ℓ X) (hY' : S.Sym Y' ℓ Y) :
    S.Collinear P X' Y' := by
  by_cases hperp : S.Perp ℓ₁ ℓ
  · exact ⟨ℓ₁, hPℓ1, sym_mem_perp hS hX' hXℓ1 hperp, sym_mem_perp hS hY' hYℓ1 hperp⟩
  · have hXℓ : ¬ S.Inc X ℓ := fun h ↦ hℓ1_ne (eq_line_of_mem_of_mem hS hXP hXℓ1 hPℓ1 h hPℓ)
    have hYℓ : ¬ S.Inc Y ℓ := fun h ↦ hℓ1_ne (eq_line_of_mem_of_mem hS hYP hYℓ1 hPℓ1 h hPℓ)
    obtain ⟨mX, ⟨hℓmX, hXmX⟩, _⟩ := hS.exists_unique_perp X ℓ
    have hmXℓ : S.Perp mX ℓ := (hS.perp_comm mX ℓ).mpr hℓmX
    obtain ⟨MX, hMXmX, hMXℓ⟩ := exists_inter_of_not_parallel (perp_not_parallel hS hℓ hmXℓ)
    obtain ⟨mY, ⟨hℓmY, hYmY⟩, _⟩ := hS.exists_unique_perp Y ℓ
    have hmYℓ : S.Perp mY ℓ := (hS.perp_comm mY ℓ).mpr hℓmY
    obtain ⟨MY, hMYmY, hMYℓ⟩ := exists_inter_of_not_parallel (perp_not_parallel hS hℓ hmYℓ)
    have hmX_ne_ℓ1 : mX ≠ ℓ₁ := fun h ↦ hperp (h ▸ hmXℓ)
    have hP_not_mX : ¬ S.Inc P mX := fun h ↦
      hmX_ne_ℓ1 (eq_line_of_mem_of_mem hS hXP hXmX h hXℓ1 hPℓ1)
    have hmY_ne_ℓ1 : mY ≠ ℓ₁ := fun h ↦ hperp (h ▸ hmYℓ)
    have hP_not_mY : ¬ S.Inc P mY := fun h ↦
      hmY_ne_ℓ1 (eq_line_of_mem_of_mem hS hYP hYmY h hYℓ1 hPℓ1)
    have hMX_ne_P : MX ≠ P := fun h ↦ hP_not_mX (h ▸ hMXmX)
    have hMY_ne_P : MY ≠ P := fun h ↦ hP_not_mY (h ▸ hMYmY)
    have hmX_ne_mY : mX ≠ mY := fun h ↦
      hmX_ne_ℓ1 (eq_line_of_mem_of_mem hS hXY hXmX (h ▸ hYmY) hXℓ1 hYℓ1)
    have hmXY_par : S.Parallel mX mY := hS.parallel_of_perp ℓ mX mY hℓmX hℓmY
    have hMX_ne_MY : MX ≠ MY := fun h ↦
      hmX_ne_mY (eq_of_parallel_of_mem hS hMXmX (h ▸ hMYmY) hmXY_par)
    have hX_ne_MX : X ≠ MX := fun h ↦ hXℓ (h ▸ hMXℓ)
    have hY_ne_MY : Y ≠ MY := fun h ↦ hYℓ (h ▸ hMYℓ)
    obtain ⟨C₁, k₁, m₁, k'₁, n₁, k''₁, D₁, hPk1, hk1mX, hXm1, hPm1, hMXk'1, hk'1m1,
        hD1k1, hD1k'1, hPn1, hMXn1, hD1k''1, hk''1n1, hC1mX, hC1k''1⟩ :=
      construct_isSymmetricPoint hS hX_ne_MX hXmX hMXmX hP_not_mX
    have hC1_eq_X' : C₁ = X' := hS.isSymmetricPoint_unique
      (Or.inr ⟨hX_ne_MX, mX, k₁, m₁, k'₁, n₁, k''₁, P, D₁, hXmX, hMXmX, hP_not_mX,
        hPk1, hk1mX, hXm1, hPm1, hMXk'1, hk'1m1, hD1k1, hD1k'1, hPn1, hMXn1, hD1k''1, hk''1n1,
        hC1mX, hC1k''1⟩)
      (isSymmetricPoint_of_sym hS hXℓ hX' hXmX hmXℓ hMXmX hMXℓ)
    obtain ⟨C₂, k₂, m₂, k'₂, n₂, k''₂, D₂, hPk2, hk2mY, hYm2, hPm2, hMYk'2, hk'2m2,
        hD2k2, hD2k'2, hPn2, hMYn2, hD2k''2, hk''2n2, hC2mY, hC2k''2⟩ :=
      construct_isSymmetricPoint hS hY_ne_MY hYmY hMYmY hP_not_mY
    have hC2_eq_Y' : C₂ = Y' := hS.isSymmetricPoint_unique
      (Or.inr ⟨hY_ne_MY, mY, k₂, m₂, k'₂, n₂, k''₂, P, D₂, hYmY, hMYmY, hP_not_mY,
        hPk2, hk2mY, hYm2, hPm2, hMYk'2, hk'2m2, hD2k2, hD2k'2, hPn2, hMYn2, hD2k''2, hk''2n2,
        hC2mY, hC2k''2⟩)
      (isSymmetricPoint_of_sym hS hYℓ hY' hYmY hmYℓ hMYmY hMYℓ)
    have hk2_eq_k1 : k₂ = k₁ := eq_of_parallel_of_mem hS hPk2 hPk1
      (parallel_trans hS (parallel_trans hS hk2mY (parallel_symm hmXY_par)) (parallel_symm hk1mX))
    have hm1_eq_ℓ1 : m₁ = ℓ₁ := eq_line_of_mem_of_mem hS hXP hXm1 hPm1 hXℓ1 hPℓ1
    have hm2_eq_ℓ1 : m₂ = ℓ₁ := eq_line_of_mem_of_mem hS hYP hYm2 hPm2 hYℓ1 hPℓ1
    have hn1_eq_ℓ : n₁ = ℓ := eq_line_of_mem_of_mem hS hMX_ne_P.symm hPn1 hMXn1 hPℓ hMXℓ
    have hn2_eq_ℓ : n₂ = ℓ := eq_line_of_mem_of_mem hS hMY_ne_P.symm hPn2 hMYn2 hPℓ hMYℓ
    have hk'12_par : S.Parallel k'₁ k'₂ :=
      parallel_trans hS (hm1_eq_ℓ1 ▸ hk'1m1) (parallel_symm (hm2_eq_ℓ1 ▸ hk'2m2))
    have hk''12_par : S.Parallel k''₁ k''₂ :=
      parallel_trans hS (hn1_eq_ℓ ▸ hk''1n1) (parallel_symm (hn2_eq_ℓ ▸ hk''2n2))
    have hk'1_ne_ℓ : k'₁ ≠ ℓ := fun h ↦ by
      have hℓ1_par_ℓ : S.Parallel ℓ₁ ℓ :=
        parallel_trans hS (parallel_symm (hm1_eq_ℓ1 ▸ hk'1m1)) (h ▸ parallel_refl (S := S) ℓ)
      exact hℓ1_ne (eq_of_parallel_of_mem hS hPℓ1 hPℓ hℓ1_par_ℓ)
    have hk'1_ne_k'2 : k'₁ ≠ k'₂ := fun h ↦
      hk'1_ne_ℓ (eq_line_of_mem_of_mem hS hMX_ne_MY hMXk'1 (h ▸ hMYk'2) hMXℓ hMYℓ)
    have hD1_ne_D2 : D₁ ≠ D₂ := fun h ↦
      hk'1_ne_k'2 (eq_of_parallel_of_mem hS hD1k'1 (h ▸ hD2k'2) hk'12_par)
    have hX'_ne_Y' : X' ≠ Y' := fun h ↦
      hmX_ne_mY (eq_of_parallel_of_mem hS (hC1_eq_X' ▸ hC1mX) (h ▸ hC2_eq_Y' ▸ hC2mY) hmXY_par)
    have hk1_ne_mX : k₁ ≠ mX := fun h ↦ hP_not_mX (h ▸ hPk1)
    have hD1_not_mX : ¬ S.Inc D₁ mX := fun h ↦
      hk1_ne_mX (eq_of_parallel_of_mem hS hD1k1 h hk1mX)
    have hMX_ne_X' : MX ≠ X' := fun h ↦
      hX_ne_MX (sym_unique hS hℓ (sym_symm hS (h ▸ hX')) (Or.inr ⟨rfl, hMXℓ⟩))
    have htri1 : ¬ S.Collinear MX D₁ X' := fun ⟨L, h1, h2, h3⟩ ↦
      not_collinear_of_not_mem hS hMX_ne_X' hMXmX (hC1_eq_X' ▸ hC1mX) hD1_not_mX ⟨L, h1, h3, h2⟩
    have hk2_ne_mY : k₂ ≠ mY := fun h ↦ hP_not_mY (h ▸ hPk2)
    have hD2_not_mY : ¬ S.Inc D₂ mY := fun h ↦
      hk2_ne_mY (eq_of_parallel_of_mem hS hD2k2 h hk2mY)
    have hMY_ne_Y' : MY ≠ Y' := fun h ↦
      hY_ne_MY (sym_unique hS hℓ (sym_symm hS (h ▸ hY')) (Or.inr ⟨rfl, hMYℓ⟩))
    have htri2 : ¬ S.Collinear MY D₂ Y' := fun ⟨L, h1, h2, h3⟩ ↦
      not_collinear_of_not_mem hS hMY_ne_Y' hMYmY (hC2_eq_Y' ▸ hC2mY) hD2_not_mY ⟨L, h1, h3, h2⟩
    obtain ⟨r, hX'r, hY'r⟩ := line_through hS X' Y' hX'_ne_Y'
    have hdes := hS.desargues_one MX D₁ X' MY D₂ Y' k''₁ mX k'₁ k''₂ mY k'₂ ℓ k₁ r
      htri1 htri2 hMX_ne_MY hD1_ne_D2 hX'_ne_Y'
      hD1k''1 (hC1_eq_X' ▸ hC1k''1) hMXmX (hC1_eq_X' ▸ hC1mX) hMXk'1 hD1k'1
      hD2k''2 (hC2_eq_Y' ▸ hC2k''2) hMYmY (hC2_eq_Y' ▸ hC2mY) hMYk'2 hD2k'2
      hMXℓ hMYℓ hD1k1 (hk2_eq_k1 ▸ hD2k2) hX'r hY'r
      hk'12_par hmXY_par hk''12_par
    have hk1_ne_ℓ : k₁ ≠ ℓ := fun h ↦
      hP_not_mX ((eq_of_parallel_of_mem hS hMXmX (h ▸ hMXℓ) (parallel_symm hk1mX)) ▸ hPk1)
    rcases hdes with ⟨hpar_ℓ_k1, _, _⟩ | ⟨Q, hQℓ, hQk1, hQr⟩
    · exact absurd (eq_of_parallel_of_mem hS hPℓ hPk1 hpar_ℓ_k1) hk1_ne_ℓ.symm
    · have hQP : Q = P := inter_unique_ne hS hk1_ne_ℓ hQk1 hQℓ hPk1 hPℓ
      exact ⟨r, hQP ▸ hQr, hX'r, hY'r⟩

/-- **Symmetric lines exist.** In a metric Wu plane, for every line $\ell$ that is not isotropic
($\ell \not\perp \ell$) and every line $\ell_1$, the points symmetric with respect to $\ell$ to the
points of $\ell_1$ lie on a unique line: some line $\ell_2$ is the symmetric line of $\ell_1$ with
respect to $\ell$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in *Dick de
Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and F. Yang),
Outstanding Contributions to Logic, Springer, 2024, pp. 353–377, doi:10.1007/978-3-031-47921-2_12;
read as arXiv:2012.03250v2, <https://arxiv.org/abs/2012.03250v2>: Section 2, p. 9 (the symmetric
line of a line with respect to a non-isotropic line). The source does not prove it. -/
public theorem WuStructure.IsMetricWuPlane.exists_isSymmetricLine {Pt Ln : Type*}
    {S : WuStructure Pt Ln} (hS : S.IsMetricWuPlane) {ℓ : Ln} (hℓ : ¬ S.IsIsotropic ℓ)
    (ℓ₁ : Ln) : ∃ ℓ₂ : Ln, S.IsSymmetricLine ℓ₁ ℓ ℓ₂ := by
  by_cases hℓ1_eq : ℓ₁ = ℓ
  · subst hℓ1_eq
    refine ⟨ℓ₁, hℓ, fun m ↦ ⟨fun hm ↦ ?_, fun hm A B hAℓ hBA ↦ ?_⟩⟩
    · obtain ⟨A₁, A₂, hA12, hA1, hA2⟩ := hS.exists_two_points ℓ₁
      exact eq_line_of_mem_of_mem hS hA12 (hm A₁ A₁ hA1 (Or.inr ⟨rfl, hA1⟩))
        (hm A₂ A₂ hA2 (Or.inr ⟨rfl, hA2⟩)) hA1 hA2
    · rw [hm]
      have hBA' := sym_unique hS hℓ hBA (Or.inr ⟨rfl, hAℓ⟩)
      exact hBA' ▸ hAℓ
  · obtain ⟨A₁, A₂, hA12, hA1ℓ1, hA2ℓ1⟩ := hS.exists_two_points ℓ₁
    obtain ⟨B₁, hB1⟩ := sym_exists hS hℓ A₁
    obtain ⟨B₂, hB2⟩ := sym_exists hS hℓ A₂
    have hB12 : B₁ ≠ B₂ := fun h ↦
      hA12 (sym_unique hS hℓ (sym_symm hS hB1) (sym_symm hS (h ▸ hB2)))
    obtain ⟨ℓ₂, hB1ℓ2, hB2ℓ2⟩ := line_through hS B₁ B₂ hB12
    refine ⟨ℓ₂, hℓ, fun m ↦ ⟨fun hm ↦ ?_, fun hm A B hAℓ1 hBA ↦ ?_⟩⟩
    · exact eq_line_of_mem_of_mem hS hB12 (hm A₁ B₁ hA1ℓ1 hB1) (hm A₂ B₂ hA2ℓ1 hB2) hB1ℓ2 hB2ℓ2
    · rw [hm]
      by_cases hAA1 : A = A₁
      · exact (sym_unique hS hℓ (hAA1 ▸ hBA) hB1) ▸ hB1ℓ2
      · by_cases hAA2 : A = A₂
        · exact (sym_unique hS hℓ (hAA2 ▸ hBA) hB2) ▸ hB2ℓ2
        · by_cases hpar : S.Parallel ℓ₁ ℓ
          · obtain ⟨L₁, hB1L1, hB2L1, hL1ℓ⟩ :=
              sym_parallel_line hS hℓ hℓ1_eq hpar hA12 hA1ℓ1 hA2ℓ1 hB1 hB2
            have hL1_eq : L₁ = ℓ₂ := eq_line_of_mem_of_mem hS hB12 hB1L1 hB2L1 hB1ℓ2 hB2ℓ2
            obtain ⟨L₂, hB1L2, hBL2, hL2ℓ⟩ :=
              sym_parallel_line hS hℓ hℓ1_eq hpar (Ne.symm hAA1) hA1ℓ1 hAℓ1 hB1 hBA
            have hL2_eq : L₂ = ℓ₂ := eq_of_parallel_of_mem hS hB1L2 hB1ℓ2
              (parallel_trans hS hL2ℓ (parallel_symm (hL1_eq ▸ hL1ℓ)))
            exact hL2_eq ▸ hBL2
          · obtain ⟨P, hPℓ1, hPℓ⟩ := exists_inter_of_not_parallel hpar
            have hPℓ2 : S.Inc P ℓ₂ := by
              by_cases hA1P : A₁ = P
              · exact (sym_unique hS hℓ (hA1P ▸ hB1) (Or.inr ⟨rfl, hPℓ⟩)) ▸ hB1ℓ2
              · by_cases hA2P : A₂ = P
                · exact (sym_unique hS hℓ (hA2P ▸ hB2) (Or.inr ⟨rfl, hPℓ⟩)) ▸ hB2ℓ2
                · obtain ⟨L, hPL, hB1L, hB2L⟩ :=
                    sym_collinear_inter hS hℓ hℓ1_eq hPℓ1 hPℓ hA1ℓ1 hA2ℓ1 hA1P hA2P hA12 hB1 hB2
                  exact (eq_line_of_mem_of_mem hS hB12 hB1L hB2L hB1ℓ2 hB2ℓ2) ▸ hPL
            by_cases hAP : A = P
            · exact (sym_unique hS hℓ (hAP ▸ hBA) (Or.inr ⟨rfl, hPℓ⟩)) ▸ hPℓ2
            · by_cases hA1P : A₁ = P
              · have hA2P : A₂ ≠ P := fun h ↦ hA12 (hA1P.trans h.symm)
                obtain ⟨L, hPL, hB2L, hBL⟩ :=
                  sym_collinear_inter hS hℓ hℓ1_eq hPℓ1 hPℓ hA2ℓ1 hAℓ1 hA2P hAP (Ne.symm hAA2)
                    hB2 hBA
                have hP_ne_B2 : P ≠ B₂ := fun h ↦
                  hA2P (sym_unique hS hℓ (sym_symm hS hB2)
                    (sym_symm hS (h ▸ (Or.inr ⟨rfl, hPℓ⟩ : S.Sym P ℓ P))))
                exact (eq_line_of_mem_of_mem hS hP_ne_B2 hPL hB2L hPℓ2 hB2ℓ2) ▸ hBL
              · obtain ⟨L, hPL, hB1L, hBL⟩ :=
                  sym_collinear_inter hS hℓ hℓ1_eq hPℓ1 hPℓ hA1ℓ1 hAℓ1 hA1P hAP (Ne.symm hAA1)
                    hB1 hBA
                have hP_ne_B1 : P ≠ B₁ := fun h ↦
                  hA1P (sym_unique hS hℓ (sym_symm hS hB1)
                    (sym_symm hS (h ▸ (Or.inr ⟨rfl, hPℓ⟩ : S.Sym P ℓ P))))
                exact (eq_line_of_mem_of_mem hS hP_ne_B1 hPL hB1L hPℓ2 hB1ℓ2) ▸ hBL

end Synthetic

section RealPlane

private lemma coordLine_eq_iff_prop {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (h₁ : a₁ ≠ 0 ∨ b₁ ≠ 0) (h₂ : a₂ ≠ 0 ∨ b₂ ≠ 0) :
    ({p : ℝ × ℝ | a₁ * p.1 + b₁ * p.2 + c₁ = 0} = {p | a₂ * p.1 + b₂ * p.2 + c₂ = 0}) ↔
      ∃ k : ℝ, k ≠ 0 ∧ a₂ = k * a₁ ∧ b₂ = k * b₁ ∧ c₂ = k * c₁ := by
  constructor
  · intro heq
    have hmem : ∀ p : ℝ × ℝ, a₁ * p.1 + b₁ * p.2 + c₁ = 0 ↔ a₂ * p.1 + b₂ * p.2 + c₂ = 0 :=
      fun p ↦ by simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp heq p
    rcases h₁ with ha1 | hb1
    · have hp0 : a₂ * (-c₁ / a₁) + b₂ * 0 + c₂ = 0 :=
        (hmem (-c₁ / a₁, 0)).mp (by rw [mul_div_cancel₀ _ ha1]; ring)
      have hp1 : a₂ * (-(b₁ + c₁) / a₁) + b₂ * 1 + c₂ = 0 :=
        (hmem (-(b₁ + c₁) / a₁, 1)).mp (by rw [mul_div_cancel₀ _ ha1]; ring)
      have hc2 : c₂ = (a₂ / a₁) * c₁ := by
        apply mul_left_cancel₀ ha1
        rw [← mul_assoc, mul_div_cancel₀ _ ha1]
        have := congrArg (a₁ * ·) hp0
        rw [mul_zero, mul_add, mul_add, mul_left_comm a₁ a₂, mul_div_cancel₀ _ ha1] at this
        linarith
      have hb2 : b₂ = (a₂ / a₁) * b₁ := by
        apply mul_left_cancel₀ ha1
        rw [← mul_assoc, mul_div_cancel₀ _ ha1]
        have hc2' : a₁ * c₂ = a₂ * c₁ := by rw [hc2, ← mul_assoc, mul_div_cancel₀ _ ha1]
        have := congrArg (a₁ * ·) hp1
        rw [mul_zero, mul_add, mul_add, mul_left_comm a₁ a₂, mul_div_cancel₀ _ ha1, mul_one] at this
        linarith
      have ha2_ne : a₂ ≠ 0 := by
        intro ha2
        rw [ha2, zero_div, zero_mul] at hb2
        exact h₂.elim (· ha2) (· hb2)
      refine ⟨a₂ / a₁, div_ne_zero ha2_ne ha1, ?_, hb2, hc2⟩
      rw [div_mul_cancel₀ _ ha1]
    · have hp0 : a₂ * 0 + b₂ * (-c₁ / b₁) + c₂ = 0 :=
        (hmem (0, -c₁ / b₁)).mp (by rw [mul_div_cancel₀ _ hb1]; ring)
      have hp1 : a₂ * 1 + b₂ * (-(a₁ + c₁) / b₁) + c₂ = 0 :=
        (hmem (1, -(a₁ + c₁) / b₁)).mp (by rw [mul_div_cancel₀ _ hb1]; ring)
      have hc2 : c₂ = (b₂ / b₁) * c₁ := by
        apply mul_left_cancel₀ hb1
        rw [← mul_assoc, mul_div_cancel₀ _ hb1]
        have := congrArg (b₁ * ·) hp0
        rw [mul_zero, mul_add, mul_add, mul_left_comm b₁ b₂, mul_div_cancel₀ _ hb1] at this
        linarith
      have ha2 : a₂ = (b₂ / b₁) * a₁ := by
        apply mul_left_cancel₀ hb1
        rw [← mul_assoc, mul_div_cancel₀ _ hb1]
        have hc2' : b₁ * c₂ = b₂ * c₁ := by rw [hc2, ← mul_assoc, mul_div_cancel₀ _ hb1]
        have := congrArg (b₁ * ·) hp1
        rw [mul_zero, mul_add, mul_add, mul_left_comm b₁ b₂, mul_div_cancel₀ _ hb1, mul_one] at this
        linarith
      have hb2_ne : b₂ ≠ 0 := by
        intro hb2
        rw [hb2, zero_div, zero_mul] at ha2
        exact h₂.elim (· ha2) (· hb2)
      refine ⟨b₂ / b₁, div_ne_zero hb2_ne hb1, ha2, ?_, hc2⟩
      field_simp
  · rintro ⟨k, hk, rfl, rfl, rfl⟩
    ext p
    simp only [Set.mem_ofPred_eq]
    have hfac : (k * a₁) * p.1 + (k * b₁) * p.2 + (k * c₁) =
        k * (a₁ * p.1 + b₁ * p.2 + c₁) := by ring
    rw [hfac, mul_eq_zero, or_iff_right hk]

private lemma coordLine_eq_ofEquation (ℓ : CoordinateLine ℝ) :
    ∃ a b c : ℝ, ∃ h : a ≠ 0 ∨ b ≠ 0, ℓ = CoordinateLine.ofEquation a b c h := by
  rcases ℓ with ⟨_, a, b, c, h, rfl⟩
  exact ⟨a, b, c, h, rfl⟩

private lemma coordLine_eq_iff {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    {h₁ : a₁ ≠ 0 ∨ b₁ ≠ 0} {h₂ : a₂ ≠ 0 ∨ b₂ ≠ 0} :
    CoordinateLine.ofEquation a₁ b₁ c₁ h₁ = CoordinateLine.ofEquation a₂ b₂ c₂ h₂ ↔
      ∃ k : ℝ, k ≠ 0 ∧ a₂ = k * a₁ ∧ b₂ = k * b₁ ∧ c₂ = k * c₁ :=
  Subtype.ext_iff.trans (coordLine_eq_iff_prop h₁ h₂)

private lemma coord_perp_iff {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    {h₁ : a₁ ≠ 0 ∨ b₁ ≠ 0} {h₂ : a₂ ≠ 0 ∨ b₂ ≠ 0} :
    realPlane.Perp (CoordinateLine.ofEquation a₁ b₁ c₁ h₁)
        (CoordinateLine.ofEquation a₂ b₂ c₂ h₂) ↔
      a₁ * a₂ + b₁ * b₂ = 0 := by
  constructor
  · rintro ⟨a'₁, b'₁, c'₁, a'₂, b'₂, c'₂, hℓ1, hℓ2, hdot⟩
    have h'1 : a'₁ ≠ 0 ∨ b'₁ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rcases hcon with ⟨rfl, rfl⟩
      have hmem1 := fun p ↦ by
        simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp hℓ1 p
      rcases h₁ with ha1 | hb1
      · have h2 := (hmem1 (-c₁ / a₁, 0)).mp
          (by change a₁ * (-c₁ / a₁) + b₁ * 0 + c₁ = 0; rw [mul_div_cancel₀ _ ha1]; ring)
        have hc'₁ : c'₁ = 0 := by ring_nf at h2; linarith
        have h1 := (hmem1 ((-c₁ - 1) / a₁, 0)).mpr (by rw [hc'₁]; ring)
        change a₁ * ((-c₁ - 1) / a₁) + b₁ * 0 + c₁ = 0 at h1
        rw [mul_div_cancel₀ _ ha1] at h1; linarith
      · have h2 := (hmem1 (0, -c₁ / b₁)).mp
          (by change a₁ * 0 + b₁ * (-c₁ / b₁) + c₁ = 0; rw [mul_div_cancel₀ _ hb1]; ring)
        have hc'₁ : c'₁ = 0 := by ring_nf at h2; linarith
        have h1 := (hmem1 (0, (-c₁ - 1) / b₁)).mpr (by rw [hc'₁]; ring)
        change a₁ * 0 + b₁ * ((-c₁ - 1) / b₁) + c₁ = 0 at h1
        rw [mul_div_cancel₀ _ hb1] at h1; linarith
    have h'2 : a'₂ ≠ 0 ∨ b'₂ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rcases hcon with ⟨rfl, rfl⟩
      have hmem2 := fun p ↦ by
        simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp hℓ2 p
      rcases h₂ with ha2 | hb2
      · have h2 := (hmem2 (-c₂ / a₂, 0)).mp
          (by change a₂ * (-c₂ / a₂) + b₂ * 0 + c₂ = 0; rw [mul_div_cancel₀ _ ha2]; ring)
        have hc'₂ : c'₂ = 0 := by ring_nf at h2; linarith
        have h1 := (hmem2 ((-c₂ - 1) / a₂, 0)).mpr (by rw [hc'₂]; ring)
        change a₂ * ((-c₂ - 1) / a₂) + b₂ * 0 + c₂ = 0 at h1
        rw [mul_div_cancel₀ _ ha2] at h1; linarith
      · have h2 := (hmem2 (0, -c₂ / b₂)).mp
          (by change a₂ * 0 + b₂ * (-c₂ / b₂) + c₂ = 0; rw [mul_div_cancel₀ _ hb2]; ring)
        have hc'₂ : c'₂ = 0 := by ring_nf at h2; linarith
        have h1 := (hmem2 (0, (-c₂ - 1) / b₂)).mpr (by rw [hc'₂]; ring)
        change a₂ * 0 + b₂ * ((-c₂ - 1) / b₂) + c₂ = 0 at h1
        rw [mul_div_cancel₀ _ hb2] at h1; linarith
    obtain ⟨k₁, hk1, ha1, hb1, _⟩ := (coordLine_eq_iff_prop h₁ h'1).mp hℓ1
    obtain ⟨k₂, hk2, ha2, hb2, _⟩ := (coordLine_eq_iff_prop h₂ h'2).mp hℓ2
    rw [ha1, hb1, ha2, hb2] at hdot
    have hfac : (k₁ * a₁) * (k₂ * a₂) + (k₁ * b₁) * (k₂ * b₂) =
        (k₁ * k₂) * (a₁ * a₂ + b₁ * b₂) := by ring
    rw [hfac, mul_eq_zero] at hdot
    exact hdot.resolve_left (mul_ne_zero hk1 hk2)
  · intro hdot
    exact ⟨a₁, b₁, c₁, a₂, b₂, c₂, rfl, rfl, hdot⟩

private lemma coord_not_isotropic (ℓ : CoordinateLine ℝ) : ¬ realPlane.IsIsotropic ℓ := by
  obtain ⟨a, b, c, h, rfl⟩ := coordLine_eq_ofEquation ℓ
  intro hiso
  rw [WuStructure.IsIsotropic, coord_perp_iff] at hiso
  have h0 : a = 0 ∧ b = 0 := ⟨by nlinarith [sq_nonneg a, sq_nonneg b],
    by nlinarith [sq_nonneg a, sq_nonneg b]⟩
  exact h.elim (· h0.1) (· h0.2)

private lemma coord_parallel_iff {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    {h₁ : a₁ ≠ 0 ∨ b₁ ≠ 0} {h₂ : a₂ ≠ 0 ∨ b₂ ≠ 0} :
    realPlane.Parallel (CoordinateLine.ofEquation a₁ b₁ c₁ h₁)
        (CoordinateLine.ofEquation a₂ b₂ c₂ h₂) ↔
      a₁ * b₂ = a₂ * b₁ := by
  constructor
  · rintro (heq | hdisj)
    · obtain ⟨k, _, rfl, rfl, _⟩ := coordLine_eq_iff.mp heq
      ring
    · by_contra hdet
      have hdet' : a₁ * b₂ - a₂ * b₁ ≠ 0 := sub_ne_zero.mpr hdet
      let P : ℝ × ℝ :=
        ((b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁),
         (c₁ * a₂ - c₂ * a₁) / (a₁ * b₂ - a₂ * b₁))
      have hP1 : realPlane.Inc P (CoordinateLine.ofEquation a₁ b₁ c₁ h₁) := by
        change a₁ * P.1 + b₁ * P.2 + c₁ = 0
        apply mul_right_cancel₀ hdet'
        dsimp [P]
        simp only [zero_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hdet']
        ring
      have hP2 : realPlane.Inc P (CoordinateLine.ofEquation a₂ b₂ c₂ h₂) := by
        change a₂ * P.1 + b₂ * P.2 + c₂ = 0
        apply mul_right_cancel₀ hdet'
        dsimp [P]
        simp only [zero_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hdet']
        ring
      exact hdisj ⟨P, hP1, hP2⟩
  · intro hdet
    by_cases hc : a₁ * c₂ = a₂ * c₁ ∧ b₁ * c₂ = b₂ * c₁
    · left
      rw [coordLine_eq_iff]
      rcases h₁ with ha1 | hb1
      · have ha2 : a₂ ≠ 0 := fun ha2 ↦ by
          rw [ha2, zero_mul] at hdet
          exact h₂.elim (· ha2) (· (mul_eq_zero.mp hdet |>.resolve_left ha1))
        refine ⟨a₂ / a₁, div_ne_zero ha2 ha1, by field_simp, ?_, ?_⟩
        · have : a₁ * b₂ = b₁ * a₂ := by linarith
          field_simp; linarith
        · have : a₁ * c₂ = c₁ * a₂ := by linarith [hc.1]
          field_simp; linarith
      · have hb2 : b₂ ≠ 0 := fun hb2 ↦ by
          rw [hb2, mul_zero] at hdet
          exact h₂.elim (· (mul_eq_zero.mp hdet.symm |>.resolve_right hb1)) (· hb2)
        refine ⟨b₂ / b₁, div_ne_zero hb2 hb1, ?_, by field_simp, ?_⟩
        · have : a₁ * b₂ = a₂ * b₁ := hdet
          field_simp; linarith
        · have : b₁ * c₂ = c₁ * b₂ := by linarith [hc.2]
          field_simp; linarith
    · right
      rintro ⟨P, hP1, hP2⟩
      change a₁ * P.1 + b₁ * P.2 + c₁ = 0 at hP1
      change a₂ * P.1 + b₂ * P.2 + c₂ = 0 at hP2
      apply hc
      constructor
      · linear_combination a₁ * hP2 - a₂ * hP1 - P.2 * hdet
      · linear_combination b₁ * hP2 - b₂ * hP1 + P.1 * hdet

private lemma coord_collinear_iff {A B C : ℝ × ℝ} :
    realPlane.Collinear A B C ↔
      (B.1 - A.1) * (C.2 - A.2) = (B.2 - A.2) * (C.1 - A.1) := by
  constructor
  · rintro ⟨m, hA, hB, hC⟩
    obtain ⟨a, b, c, h, rfl⟩ := coordLine_eq_ofEquation m
    change a * A.1 + b * A.2 + c = 0 at hA
    change a * B.1 + b * B.2 + c = 0 at hB
    change a * C.1 + b * C.2 + c = 0 at hC
    rcases h with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination (C.2 - A.2) * (hB - hA) - (B.2 - A.2) * (hC - hA)
    · apply mul_left_cancel₀ hb
      linear_combination -(C.1 - A.1) * (hB - hA) + (B.1 - A.1) * (hC - hA)
  · intro hdet
    by_cases hAB : A = B
    · subst hAB
      by_cases hAC : A = C
      · subst hAC
        refine ⟨CoordinateLine.ofEquation 1 0 (-A.1) (Or.inl one_ne_zero), ?_, ?_, ?_⟩ <;>
          (change 1 * A.1 + 0 * A.2 + -A.1 = 0; ring)
      · have hne : A.2 - C.2 ≠ 0 ∨ C.1 - A.1 ≠ 0 := by
          by_contra hcon; push Not at hcon
          exact hAC (Prod.ext (by linarith) (by linarith))
        refine ⟨CoordinateLine.ofEquation (A.2 - C.2) (C.1 - A.1) (A.1 * C.2 - C.1 * A.2) hne,
          ?_, ?_, ?_⟩
        · change (A.2 - C.2) * A.1 + (C.1 - A.1) * A.2 + (A.1 * C.2 - C.1 * A.2) = 0; ring
        · change (A.2 - C.2) * A.1 + (C.1 - A.1) * A.2 + (A.1 * C.2 - C.1 * A.2) = 0; ring
        · change (A.2 - C.2) * C.1 + (C.1 - A.1) * C.2 + (A.1 * C.2 - C.1 * A.2) = 0; ring
    · have hne : A.2 - B.2 ≠ 0 ∨ B.1 - A.1 ≠ 0 := by
        by_contra hcon; push Not at hcon
        exact hAB (Prod.ext (by linarith) (by linarith))
      refine ⟨CoordinateLine.ofEquation (A.2 - B.2) (B.1 - A.1) (A.1 * B.2 - B.1 * A.2) hne,
        ?_, ?_, ?_⟩
      · change (A.2 - B.2) * A.1 + (B.1 - A.1) * A.2 + (A.1 * B.2 - B.1 * A.2) = 0; ring
      · change (A.2 - B.2) * B.1 + (B.1 - A.1) * B.2 + (A.1 * B.2 - B.1 * A.2) = 0; ring
      · change (A.2 - B.2) * C.1 + (B.1 - A.1) * C.2 + (A.1 * B.2 - B.1 * A.2) = 0; linarith

private noncomputable def reflectPt (a b c : ℝ) (P : ℝ × ℝ) : ℝ × ℝ :=
  let t := 2 * (a * P.1 + b * P.2 + c) / (a ^ 2 + b ^ 2)
  (P.1 - a * t, P.2 - b * t)

private lemma coord_sym_iff {a b c : ℝ} {h : a ≠ 0 ∨ b ≠ 0} {P Q : ℝ × ℝ} :
    realPlane.Sym Q (CoordinateLine.ofEquation a b c h) P ↔ Q = reflectPt a b c P := by
  have hsq : a ^ 2 + b ^ 2 > 0 := by
    rcases h with ha | hb <;> positivity
  have hsq_ne : a ^ 2 + b ^ 2 ≠ 0 := ne_of_gt hsq
  constructor
  · intro hsym
    rcases hsym with ⟨hQP, M, m, hM, hQm, hPm, hMℓ, hmℓ⟩ | ⟨rfl, hQℓ⟩
    · obtain ⟨a', b', c', h', rfl⟩ := coordLine_eq_ofEquation m
      change (coordinatePlane ℝ).IsMidpoint Q P M at hM
      rw [coordinatePlane_isMidpoint_iff (by norm_num : (2 : ℝ) ≠ 0)] at hM
      have hM1 : 2 * M.1 = Q.1 + P.1 := by
        simpa [Prod.smul_fst, Prod.fst_add, smul_eq_mul] using congrArg Prod.fst hM
      have hM2 : 2 * M.2 = Q.2 + P.2 := by
        simpa [Prod.smul_snd, Prod.snd_add, smul_eq_mul] using congrArg Prod.snd hM
      rw [coord_perp_iff] at hmℓ
      change a' * Q.1 + b' * Q.2 + c' = 0 at hQm
      change a' * P.1 + b' * P.2 + c' = 0 at hPm
      change a * M.1 + b * M.2 + c = 0 at hMℓ
      have horth : a' * (Q.1 - P.1) + b' * (Q.2 - P.2) = 0 := by linarith
      have hpar_vec : b * (Q.1 - P.1) = a * (Q.2 - P.2) := by
        rcases h' with ha' | hb'
        · apply mul_left_cancel₀ ha'
          linear_combination b * horth - (Q.2 - P.2) * hmℓ
        · apply mul_left_cancel₀ hb'
          linear_combination -a * horth + (Q.1 - P.1) * hmℓ
      have hmid_eq : a * (Q.1 - P.1) + b * (Q.2 - P.2) = -2 * (a * P.1 + b * P.2 + c) := by
        linear_combination 2 * hMℓ - a * hM1 - b * hM2
      ext <;> dsimp [reflectPt] <;> apply mul_left_cancel₀ hsq_ne <;>
        rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ hsq_ne]
      · linear_combination a * hmid_eq + b * hpar_vec
      · linear_combination b * hmid_eq - a * hpar_vec
    · change a * Q.1 + b * Q.2 + c = 0 at hQℓ
      ext <;> simp [reflectPt, hQℓ]
  · intro hQ
    rw [hQ]
    by_cases hPℓ : a * P.1 + b * P.2 + c = 0
    · have href : reflectPt a b c P = P := by ext <;> simp [reflectPt, hPℓ]
      rw [href]
      exact Or.inr ⟨rfl, hPℓ⟩
    · left
      have hQP : reflectPt a b c P ≠ P := by
        intro heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        dsimp [reflectPt] at h1 h2
        have h1' : a * (2 * (a * P.1 + b * P.2 + c) / (a ^ 2 + b ^ 2)) = 0 := by linarith
        have h2' : b * (2 * (a * P.1 + b * P.2 + c) / (a ^ 2 + b ^ 2)) = 0 := by linarith
        rcases h with ha | hb
        · have := (mul_eq_zero.mp h1').resolve_left ha
          exact hPℓ (by field_simp at this; linarith)
        · have := (mul_eq_zero.mp h2').resolve_left hb
          exact hPℓ (by field_simp at this; linarith)
      let Q := reflectPt a b c P
      let M : ℝ × ℝ := ((Q.1 + P.1) / 2, (Q.2 + P.2) / 2)
      have hM : (coordinatePlane ℝ).IsMidpoint Q P M := by
        rw [coordinatePlane_isMidpoint_iff (by norm_num : (2 : ℝ) ≠ 0)]
        ext <;> simp [M, smul_eq_mul] <;> ring
      have hMℓ : a * M.1 + b * M.2 + c = 0 := by
        dsimp [M, Q, reflectPt]; field_simp; ring
      have hm_ne : -b ≠ 0 ∨ a ≠ 0 := h.symm.imp (neg_ne_zero.mpr) id
      let m := CoordinateLine.ofEquation (-b) a (b * P.1 - a * P.2) hm_ne
      have hQm : realPlane.Inc Q m := by
        change (-b) * Q.1 + a * Q.2 + (b * P.1 - a * P.2) = 0
        dsimp [Q, reflectPt]; field_simp; ring
      have hPm : realPlane.Inc P m := by
        change (-b) * P.1 + a * P.2 + (b * P.1 - a * P.2) = 0
        ring
      have hmℓ : realPlane.Perp m (CoordinateLine.ofEquation a b c h) :=
        (coord_perp_iff).mpr (by ring)
      exact ⟨hQP, M, m, hM, hQm, hPm, hMℓ, hmℓ⟩

private lemma realPlane_exists_unique_line (A B : ℝ × ℝ) (hAB : A ≠ B) :
    ∃! ℓ : CoordinateLine ℝ, realPlane.Inc A ℓ ∧ realPlane.Inc B ℓ := by
    have hne : A.2 - B.2 ≠ 0 ∨ B.1 - A.1 ≠ 0 := by
      by_contra hcon; push Not at hcon
      exact hAB (Prod.ext (by linarith) (by linarith))
    refine ⟨CoordinateLine.ofEquation (A.2 - B.2) (B.1 - A.1) (A.1 * B.2 - B.1 * A.2) hne,
      ⟨by change (A.2 - B.2) * A.1 + (B.1 - A.1) * A.2 + (A.1 * B.2 - B.1 * A.2) = 0; ring,
       by change (A.2 - B.2) * B.1 + (B.1 - A.1) * B.2 + (A.1 * B.2 - B.1 * A.2) = 0; ring⟩, ?_⟩
    rintro m ⟨hA, hB⟩
    obtain ⟨a, b, c, h, rfl⟩ := coordLine_eq_ofEquation m
    change a * A.1 + b * A.2 + c = 0 at hA
    change a * B.1 + b * B.2 + c = 0 at hB
    rw [coordLine_eq_iff]
    rcases hne with h1 | h2
    · have ha : a ≠ 0 := fun ha ↦ by
        rw [ha, zero_mul, zero_add] at hA hB
        have hb : b ≠ 0 := h.resolve_left (not_not.mpr ha)
        exact h1 (mul_left_cancel₀ hb (by linarith))
      refine ⟨(A.2 - B.2) / a, div_ne_zero h1 ha, by rw [div_mul_cancel₀ _ ha], ?_, ?_⟩
      · apply mul_left_cancel₀ ha
        rw [← mul_assoc, mul_div_cancel₀ _ ha]; linear_combination hB - hA
      · apply mul_left_cancel₀ ha
        rw [← mul_assoc, mul_div_cancel₀ _ ha]; linear_combination B.2 * hA - A.2 * hB
    · have hb : b ≠ 0 := fun hb ↦ by
        rw [hb, zero_mul, add_zero] at hA hB
        have ha : a ≠ 0 := h.resolve_right (not_not.mpr hb)
        exact h2 (mul_left_cancel₀ ha (by linarith))
      refine ⟨(B.1 - A.1) / b, div_ne_zero h2 hb, ?_, by rw [div_mul_cancel₀ _ hb], ?_⟩
      · apply mul_left_cancel₀ hb
        rw [← mul_assoc, mul_div_cancel₀ _ hb]; linear_combination -(hB - hA)
      · apply mul_left_cancel₀ hb
        rw [← mul_assoc, mul_div_cancel₀ _ hb]; linear_combination A.1 * hB - B.1 * hA

private lemma realPlane_desargues_one (A B C A' B' C' : ℝ × ℝ)
    (a b c a' b' c' p q r : CoordinateLine ℝ)
    (htri : ¬ realPlane.Collinear A B C) (_ : ¬ realPlane.Collinear A' B' C')
    (hAA' : A ≠ A') (_ : B ≠ B') (_ : C ≠ C')
    (hBa : realPlane.Inc B a) (hCa : realPlane.Inc C a)
    (hAb : realPlane.Inc A b) (hCb : realPlane.Inc C b)
    (hAc : realPlane.Inc A c) (hBc : realPlane.Inc B c)
    (hB'a' : realPlane.Inc B' a') (hC'a' : realPlane.Inc C' a')
    (hA'b' : realPlane.Inc A' b') (hC'b' : realPlane.Inc C' b')
    (hA'c' : realPlane.Inc A' c') (hB'c' : realPlane.Inc B' c')
    (hAp : realPlane.Inc A p) (hA'p : realPlane.Inc A' p)
    (hBq : realPlane.Inc B q) (hB'q : realPlane.Inc B' q)
    (hCr : realPlane.Inc C r) (hC'r : realPlane.Inc C' r)
    (hcc' : realPlane.Parallel c c') (hbb' : realPlane.Parallel b b')
    (haa' : realPlane.Parallel a a') :
    (realPlane.Parallel p q ∧ realPlane.Parallel q r ∧ realPlane.Parallel p r) ∨
      ∃ O : ℝ × ℝ, realPlane.Inc O p ∧ realPlane.Inc O q ∧ realPlane.Inc O r := by
    obtain ⟨aa, ba, ca, ha, rfl⟩ := coordLine_eq_ofEquation a
    obtain ⟨ab, bb, cb, hb, rfl⟩ := coordLine_eq_ofEquation b
    obtain ⟨ac, bc, cc, hc, rfl⟩ := coordLine_eq_ofEquation c
    obtain ⟨aa', ba', ca', ha', rfl⟩ := coordLine_eq_ofEquation a'
    obtain ⟨ab', bb', cb', hb', rfl⟩ := coordLine_eq_ofEquation b'
    obtain ⟨ac', bc', cc', hc', rfl⟩ := coordLine_eq_ofEquation c'
    obtain ⟨ap, bp, cp, hp, rfl⟩ := coordLine_eq_ofEquation p
    obtain ⟨aq, bq, cq, hq, rfl⟩ := coordLine_eq_ofEquation q
    obtain ⟨ar, br, cr, hr, rfl⟩ := coordLine_eq_ofEquation r
    rw [coord_parallel_iff] at hcc' hbb' haa'
    have hΔ : (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) ≠ 0 :=
      sub_ne_zero.mpr (mt coord_collinear_iff.mpr htri)
    have hdir_c : (B.1 - A.1) * (B'.2 - A'.2) = (B.2 - A.2) * (B'.1 - A'.1) := by
      have h1 : ac * (B.1 - A.1) + bc * (B.2 - A.2) = 0 := by
        change ac * A.1 + bc * A.2 + cc = 0 at hAc
        change ac * B.1 + bc * B.2 + cc = 0 at hBc; linarith
      have h2 : ac' * (B'.1 - A'.1) + bc' * (B'.2 - A'.2) = 0 := by
        change ac' * A'.1 + bc' * A'.2 + cc' = 0 at hA'c'
        change ac' * B'.1 + bc' * B'.2 + cc' = 0 at hB'c'; linarith
      rcases hc with hac | hbc
      · have hac' : ac' ≠ 0 := fun h ↦ by
          rw [h, zero_mul] at hcc'
          exact hc'.elim (· h) (· (mul_eq_zero.mp hcc' |>.resolve_left hac))
        apply mul_left_cancel₀ (mul_ne_zero hac hac')
        linear_combination (ac' * (B'.2 - A'.2)) * h1 - (ac * (B.2 - A.2)) * h2 +
          (B.2 - A.2) * (B'.2 - A'.2) * hcc'
      · have hbc' : bc' ≠ 0 := fun h ↦ by
          rw [h, mul_zero] at hcc'
          exact hc'.elim (· (mul_eq_zero.mp hcc'.symm |>.resolve_right hbc)) (· h)
        apply mul_left_cancel₀ (mul_ne_zero hbc hbc')
        linear_combination -(bc' * (B'.1 - A'.1)) * h1 + (bc * (B.1 - A.1)) * h2 +
          (B.1 - A.1) * (B'.1 - A'.1) * hcc'
    have hdir_b : (C.1 - A.1) * (C'.2 - A'.2) = (C.2 - A.2) * (C'.1 - A'.1) := by
      have h1 : ab * (C.1 - A.1) + bb * (C.2 - A.2) = 0 := by
        change ab * A.1 + bb * A.2 + cb = 0 at hAb
        change ab * C.1 + bb * C.2 + cb = 0 at hCb; linarith
      have h2 : ab' * (C'.1 - A'.1) + bb' * (C'.2 - A'.2) = 0 := by
        change ab' * A'.1 + bb' * A'.2 + cb' = 0 at hA'b'
        change ab' * C'.1 + bb' * C'.2 + cb' = 0 at hC'b'; linarith
      rcases hb with hab | hbb
      · have hab' : ab' ≠ 0 := fun h ↦ by
          rw [h, zero_mul] at hbb'
          exact hb'.elim (· h) (· (mul_eq_zero.mp hbb' |>.resolve_left hab))
        apply mul_left_cancel₀ (mul_ne_zero hab hab')
        linear_combination (ab' * (C'.2 - A'.2)) * h1 - (ab * (C.2 - A.2)) * h2 +
          (C.2 - A.2) * (C'.2 - A'.2) * hbb'
      · have hbb'_ne : bb' ≠ 0 := fun h ↦ by
          rw [h, mul_zero] at hbb'
          exact hb'.elim (· ((mul_eq_zero.mp hbb'.symm).resolve_right hbb)) (not_not.mpr h)
        apply mul_left_cancel₀ (mul_ne_zero hbb hbb'_ne)
        linear_combination -(bb' * (C'.1 - A'.1)) * h1 + (bb * (C.1 - A.1)) * h2 +
          (C.1 - A.1) * (C'.1 - A'.1) * hbb'
    have hdir_a : (C.1 - B.1) * (C'.2 - B'.2) = (C.2 - B.2) * (C'.1 - B'.1) := by
      have h1 : aa * (C.1 - B.1) + ba * (C.2 - B.2) = 0 := by
        change aa * B.1 + ba * B.2 + ca = 0 at hBa
        change aa * C.1 + ba * C.2 + ca = 0 at hCa; linarith
      have h2 : aa' * (C'.1 - B'.1) + ba' * (C'.2 - B'.2) = 0 := by
        change aa' * B'.1 + ba' * B'.2 + ca' = 0 at hB'a'
        change aa' * C'.1 + ba' * C'.2 + ca' = 0 at hC'a'; linarith
      rcases ha with haa | hba
      · have haa'_ne : aa' ≠ 0 := fun h ↦ by
          rw [h, zero_mul] at haa'
          exact ha'.elim (not_not.mpr h) (· ((mul_eq_zero.mp haa').resolve_left haa))
        apply mul_left_cancel₀ (mul_ne_zero haa haa'_ne)
        linear_combination (aa' * (C'.2 - B'.2)) * h1 - (aa * (C.2 - B.2)) * h2 +
          (C.2 - B.2) * (C'.2 - B'.2) * haa'
      · have hba'_ne : ba' ≠ 0 := fun h ↦ by
          rw [h, mul_zero] at haa'
          exact ha'.elim (· ((mul_eq_zero.mp haa'.symm).resolve_right hba)) (not_not.mpr h)
        apply mul_left_cancel₀ (mul_ne_zero hba hba'_ne)
        linear_combination -(ba' * (C'.1 - B'.1)) * h1 + (ba * (C.1 - B.1)) * h2 +
          (C.1 - B.1) * (C'.1 - B'.1) * haa'
    let s : ℝ := ((B'.1 - A'.1) * (C.2 - A.2) - (B'.2 - A'.2) * (C.1 - A.1)) /
      ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1))
    let t : ℝ := ((B.1 - A.1) * (C'.2 - A'.2) - (B.2 - A.2) * (C'.1 - A'.1)) /
      ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1))
    have hs1 : B'.1 - A'.1 = s * (B.1 - A.1) := by
      apply mul_right_cancel₀ hΔ; dsimp [s]; rw [mul_right_comm, div_mul_cancel₀ _ hΔ]
      linear_combination (C.1 - A.1) * hdir_c
    have hs2 : B'.2 - A'.2 = s * (B.2 - A.2) := by
      apply mul_right_cancel₀ hΔ; dsimp [s]; rw [mul_right_comm, div_mul_cancel₀ _ hΔ]
      linear_combination (C.2 - A.2) * hdir_c
    have ht1 : C'.1 - A'.1 = t * (C.1 - A.1) := by
      apply mul_right_cancel₀ hΔ; dsimp [t]; rw [mul_right_comm, div_mul_cancel₀ _ hΔ]
      linear_combination -(B.1 - A.1) * hdir_b
    have ht2 : C'.2 - A'.2 = t * (C.2 - A.2) := by
      apply mul_right_cancel₀ hΔ; dsimp [t]; rw [mul_right_comm, div_mul_cancel₀ _ hΔ]
      linear_combination -(B.2 - A.2) * hdir_b
    have hst : s = t := by
      apply sub_eq_zero.mp
      apply mul_right_cancel₀ hΔ
      have hsub : (s - t) * ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) =
          (C.1 - B.1) * (C'.2 - B'.2) - (C.2 - B.2) * (C'.1 - B'.1) := by
        rw [show C'.2 - B'.2 = (C'.2 - A'.2) - (B'.2 - A'.2) by ring,
            show C'.1 - B'.1 = (C'.1 - A'.1) - (B'.1 - A'.1) by ring,
            hs1, hs2, ht1, ht2]
        ring
      rw [hsub]; linarith
    rw [← hst] at ht1 ht2
    have hdir_p : ap * (A'.1 - A.1) + bp * (A'.2 - A.2) = 0 := by
      change ap * A.1 + bp * A.2 + cp = 0 at hAp
      change ap * A'.1 + bp * A'.2 + cp = 0 at hA'p; linarith
    have hdir_q : aq * (B'.1 - B.1) + bq * (B'.2 - B.2) = 0 := by
      change aq * B.1 + bq * B.2 + cq = 0 at hBq
      change aq * B'.1 + bq * B'.2 + cq = 0 at hB'q; linarith
    have hdir_r : ar * (C'.1 - C.1) + br * (C'.2 - C.2) = 0 := by
      change ar * C.1 + br * C.2 + cr = 0 at hCr
      change ar * C'.1 + br * C'.2 + cr = 0 at hC'r; linarith
    by_cases hs : s = 1
    · left
      rw [hs] at hs1 hs2 ht1 ht2
      have hB'B : B'.1 - B.1 = A'.1 - A.1 ∧ B'.2 - B.2 = A'.2 - A.2 := ⟨by linarith, by linarith⟩
      have hC'C : C'.1 - C.1 = A'.1 - A.1 ∧ C'.2 - C.2 = A'.2 - A.2 := ⟨by linarith, by linarith⟩
      have hdir_q' : aq * (A'.1 - A.1) + bq * (A'.2 - A.2) = 0 := by
        rw [hB'B.1, hB'B.2] at hdir_q; exact hdir_q
      have hdir_r' : ar * (A'.1 - A.1) + br * (A'.2 - A.2) = 0 := by
        rw [hC'C.1, hC'C.2] at hdir_r; exact hdir_r
      have hneA : A'.1 - A.1 ≠ 0 ∨ A'.2 - A.2 ≠ 0 := by
        by_contra hcon; push Not at hcon
        exact hAA' (Prod.ext (by linarith) (by linarith))
      refine ⟨(coord_parallel_iff).mpr ?_, (coord_parallel_iff).mpr ?_, (coord_parallel_iff).mpr ?_⟩
      · rcases hneA with h1 | h2
        · apply mul_left_cancel₀ h1; linear_combination bq * hdir_p - bp * hdir_q'
        · apply mul_left_cancel₀ h2; linear_combination -aq * hdir_p + ap * hdir_q'
      · rcases hneA with h1 | h2
        · apply mul_left_cancel₀ h1; linear_combination br * hdir_q' - bq * hdir_r'
        · apply mul_left_cancel₀ h2; linear_combination -ar * hdir_q' + aq * hdir_r'
      · rcases hneA with h1 | h2
        · apply mul_left_cancel₀ h1; linear_combination br * hdir_p - bp * hdir_r'
        · apply mul_left_cancel₀ h2; linear_combination -ar * hdir_p + ap * hdir_r'
    · right
      have hs' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
      let O : ℝ × ℝ := ((A'.1 - s * A.1) / (1 - s), (A'.2 - s * A.2) / (1 - s))
      refine ⟨O, ?_, ?_, ?_⟩
      · change ap * O.1 + bp * O.2 + cp = 0
        change ap * A.1 + bp * A.2 + cp = 0 at hAp
        change ap * A'.1 + bp * A'.2 + cp = 0 at hA'p
        dsimp [O]; field_simp; linear_combination hA'p - s * hAp
      · change aq * O.1 + bq * O.2 + cq = 0
        change aq * B.1 + bq * B.2 + cq = 0 at hBq
        change aq * B'.1 + bq * B'.2 + cq = 0 at hB'q
        dsimp [O]; field_simp
        linear_combination hB'q - s * hBq - aq * hs1 - bq * hs2
      · change ar * O.1 + br * O.2 + cr = 0
        change ar * C.1 + br * C.2 + cr = 0 at hCr
        change ar * C'.1 + br * C'.2 + cr = 0 at hC'r
        dsimp [O]; field_simp
        linear_combination hC'r - s * hCr - ar * ht1 - br * ht2

private lemma realPlane_desargues_two (A B C A' B' C' : ℝ × ℝ)
    (a b c a' b' c' p q r : CoordinateLine ℝ)
    (htri : ¬ realPlane.Collinear A B C) (htri' : ¬ realPlane.Collinear A' B' C')
    (hAA' : A ≠ A') (_ : B ≠ B') (_ : C ≠ C')
    (hBa : realPlane.Inc B a) (hCa : realPlane.Inc C a)
    (hAb : realPlane.Inc A b) (hCb : realPlane.Inc C b)
    (hAc : realPlane.Inc A c) (hBc : realPlane.Inc B c)
    (hB'a' : realPlane.Inc B' a') (hC'a' : realPlane.Inc C' a')
    (hA'b' : realPlane.Inc A' b') (hC'b' : realPlane.Inc C' b')
    (hA'c' : realPlane.Inc A' c') (hB'c' : realPlane.Inc B' c')
    (hAp : realPlane.Inc A p) (hA'p : realPlane.Inc A' p)
    (hBq : realPlane.Inc B q) (hB'q : realPlane.Inc B' q)
    (hCr : realPlane.Inc C r) (hC'r : realPlane.Inc C' r)
    (hcc' : realPlane.Parallel c c') (hbb' : realPlane.Parallel b b')
    (hpq : p ≠ q) (_ : q ≠ r) (hpr : p ≠ r)
    (hconc : (∃ O : ℝ × ℝ, realPlane.Inc O p ∧ realPlane.Inc O q ∧ realPlane.Inc O r) ∨
      (realPlane.Parallel p q ∧ realPlane.Parallel q r ∧ realPlane.Parallel p r)) :
    realPlane.Parallel a a' := by
    obtain ⟨aa, ba, ca, ha, rfl⟩ := coordLine_eq_ofEquation a
    obtain ⟨ab, bb, cb, hb, rfl⟩ := coordLine_eq_ofEquation b
    obtain ⟨ac, bc, cc, hc, rfl⟩ := coordLine_eq_ofEquation c
    obtain ⟨aa', ba', ca', ha', rfl⟩ := coordLine_eq_ofEquation a'
    obtain ⟨ab', bb', cb', hb', rfl⟩ := coordLine_eq_ofEquation b'
    obtain ⟨ac', bc', cc', hc', rfl⟩ := coordLine_eq_ofEquation c'
    obtain ⟨ap, bp, cp, hp, rfl⟩ := coordLine_eq_ofEquation p
    obtain ⟨aq, bq, cq, hq, rfl⟩ := coordLine_eq_ofEquation q
    obtain ⟨ar, br, cr, hr, rfl⟩ := coordLine_eq_ofEquation r
    rw [coord_parallel_iff] at hcc' hbb'
    rw [coord_parallel_iff]
    have hΔ : (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) ≠ 0 :=
      sub_ne_zero.mpr (mt coord_collinear_iff.mpr htri)
    have hdir_c : (B.1 - A.1) * (B'.2 - A'.2) = (B.2 - A.2) * (B'.1 - A'.1) := by
      have h1 : ac * (B.1 - A.1) + bc * (B.2 - A.2) = 0 := by
        change ac * A.1 + bc * A.2 + cc = 0 at hAc
        change ac * B.1 + bc * B.2 + cc = 0 at hBc; linarith
      have h2 : ac' * (B'.1 - A'.1) + bc' * (B'.2 - A'.2) = 0 := by
        change ac' * A'.1 + bc' * A'.2 + cc' = 0 at hA'c'
        change ac' * B'.1 + bc' * B'.2 + cc' = 0 at hB'c'; linarith
      rcases hc with hac | hbc
      · have hac' : ac' ≠ 0 := fun h ↦ by
          rw [h, zero_mul] at hcc'
          exact hc'.elim (· h) (· (mul_eq_zero.mp hcc' |>.resolve_left hac))
        apply mul_left_cancel₀ (mul_ne_zero hac hac')
        linear_combination (ac' * (B'.2 - A'.2)) * h1 - (ac * (B.2 - A.2)) * h2 +
          (B.2 - A.2) * (B'.2 - A'.2) * hcc'
      · have hbc' : bc' ≠ 0 := fun h ↦ by
          rw [h, mul_zero] at hcc'
          exact hc'.elim (· (mul_eq_zero.mp hcc'.symm |>.resolve_right hbc)) (· h)
        apply mul_left_cancel₀ (mul_ne_zero hbc hbc')
        linear_combination -(bc' * (B'.1 - A'.1)) * h1 + (bc * (B.1 - A.1)) * h2 +
          (B.1 - A.1) * (B'.1 - A'.1) * hcc'
    have hdir_b : (C.1 - A.1) * (C'.2 - A'.2) = (C.2 - A.2) * (C'.1 - A'.1) := by
      have h1 : ab * (C.1 - A.1) + bb * (C.2 - A.2) = 0 := by
        change ab * A.1 + bb * A.2 + cb = 0 at hAb
        change ab * C.1 + bb * C.2 + cb = 0 at hCb; linarith
      have h2 : ab' * (C'.1 - A'.1) + bb' * (C'.2 - A'.2) = 0 := by
        change ab' * A'.1 + bb' * A'.2 + cb' = 0 at hA'b'
        change ab' * C'.1 + bb' * C'.2 + cb' = 0 at hC'b'; linarith
      rcases hb with hab | hbb
      · have hab' : ab' ≠ 0 := fun h ↦ by
          rw [h, zero_mul] at hbb'
          exact hb'.elim (· h) (· (mul_eq_zero.mp hbb' |>.resolve_left hab))
        apply mul_left_cancel₀ (mul_ne_zero hab hab')
        linear_combination (ab' * (C'.2 - A'.2)) * h1 - (ab * (C.2 - A.2)) * h2 +
          (C.2 - A.2) * (C'.2 - A'.2) * hbb'
      · have hbb'_ne : bb' ≠ 0 := fun h ↦ by
          rw [h, mul_zero] at hbb'
          exact hb'.elim (· ((mul_eq_zero.mp hbb'.symm).resolve_right hbb)) (not_not.mpr h)
        apply mul_left_cancel₀ (mul_ne_zero hbb hbb'_ne)
        linear_combination -(bb' * (C'.1 - A'.1)) * h1 + (bb * (C.1 - A.1)) * h2 +
          (C.1 - A.1) * (C'.1 - A'.1) * hbb'
    let s : ℝ := ((B'.1 - A'.1) * (C.2 - A.2) - (B'.2 - A'.2) * (C.1 - A.1)) /
      ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1))
    let t : ℝ := ((B.1 - A.1) * (C'.2 - A'.2) - (B.2 - A.2) * (C'.1 - A'.1)) /
      ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1))
    have hs1 : B'.1 - A'.1 = s * (B.1 - A.1) := by
      apply mul_right_cancel₀ hΔ; dsimp [s]; rw [mul_right_comm, div_mul_cancel₀ _ hΔ]
      linear_combination (C.1 - A.1) * hdir_c
    have hs2 : B'.2 - A'.2 = s * (B.2 - A.2) := by
      apply mul_right_cancel₀ hΔ; dsimp [s]; rw [mul_right_comm, div_mul_cancel₀ _ hΔ]
      linear_combination (C.2 - A.2) * hdir_c
    have ht1 : C'.1 - A'.1 = t * (C.1 - A.1) := by
      apply mul_right_cancel₀ hΔ; dsimp [t]; rw [mul_right_comm, div_mul_cancel₀ _ hΔ]
      linear_combination -(B.1 - A.1) * hdir_b
    have ht2 : C'.2 - A'.2 = t * (C.2 - A.2) := by
      apply mul_right_cancel₀ hΔ; dsimp [t]; rw [mul_right_comm, div_mul_cancel₀ _ hΔ]
      linear_combination -(B.2 - A.2) * hdir_b
    have hst : s = t := by
      rcases hconc with ⟨O, hOp, hOq, hOr⟩ | ⟨hpq_par, _, hpr_par⟩
      · change ap * A.1 + bp * A.2 + cp = 0 at hAp
        change ap * A'.1 + bp * A'.2 + cp = 0 at hA'p
        change ap * O.1 + bp * O.2 + cp = 0 at hOp
        change aq * B.1 + bq * B.2 + cq = 0 at hBq
        change aq * B'.1 + bq * B'.2 + cq = 0 at hB'q
        change aq * O.1 + bq * O.2 + cq = 0 at hOq
        change ar * C.1 + br * C.2 + cr = 0 at hCr
        change ar * C'.1 + br * C'.2 + cr = 0 at hC'r
        change ar * O.1 + br * O.2 + cr = 0 at hOr
        let W : ℝ × ℝ := ((1 - s) * O.1 - (A'.1 - s * A.1), (1 - s) * O.2 - (A'.2 - s * A.2))
        have hWp : ap * W.1 + bp * W.2 = 0 := by
          dsimp [W]; linear_combination (1 - s) * (hOp - hAp) - (hA'p - hAp)
        have hWq : aq * W.1 + bq * W.2 = 0 := by
          dsimp [W]
          linear_combination (1 - s) * (hOq - hBq) - (hB'q - hBq) + aq * hs1 + bq * hs2
        have hdet_pq_ne : ap * bq - aq * bp ≠ 0 := by
          intro hdet0
          have hpar_pq : realPlane.Parallel (CoordinateLine.ofEquation ap bp cp hp)
              (CoordinateLine.ofEquation aq bq cq hq) :=
            (coord_parallel_iff).mpr (sub_eq_zero.mp hdet0)
          rcases hpar_pq with heq | hdisj
          · exact hpq heq
          · exact hdisj ⟨O, hOp, hOq⟩
        have hW0 : W.1 = 0 ∧ W.2 = 0 := ⟨
          mul_left_cancel₀ hdet_pq_ne (by linear_combination bq * hWp - bp * hWq),
          mul_left_cancel₀ hdet_pq_ne (by linear_combination -aq * hWp + ap * hWq)⟩
        have hO_eq1 : (1 - s) * O.1 = A'.1 - s * A.1 := by dsimp [W] at hW0; linarith [hW0.1]
        have hO_eq2 : (1 - s) * O.2 = A'.2 - s * A.2 := by dsimp [W] at hW0; linarith [hW0.2]
        let W' : ℝ × ℝ := ((1 - t) * O.1 - (A'.1 - t * A.1), (1 - t) * O.2 - (A'.2 - t * A.2))
        have hW'p : ap * W'.1 + bp * W'.2 = 0 := by
          dsimp [W']; linear_combination (1 - t) * (hOp - hAp) - (hA'p - hAp)
        have hW'r : ar * W'.1 + br * W'.2 = 0 := by
          dsimp [W']
          linear_combination (1 - t) * (hOr - hCr) - (hC'r - hCr) + ar * ht1 + br * ht2
        have hdet_pr_ne : ap * br - ar * bp ≠ 0 := by
          intro hdet0
          have hpar_pr : realPlane.Parallel (CoordinateLine.ofEquation ap bp cp hp)
              (CoordinateLine.ofEquation ar br cr hr) :=
            (coord_parallel_iff).mpr (sub_eq_zero.mp hdet0)
          rcases hpar_pr with heq | hdisj
          · exact hpr heq
          · exact hdisj ⟨O, hOp, hOr⟩
        have hW'0 : W'.1 = 0 ∧ W'.2 = 0 := ⟨
          mul_left_cancel₀ hdet_pr_ne (by linear_combination br * hW'p - bp * hW'r),
          mul_left_cancel₀ hdet_pr_ne (by linear_combination -ar * hW'p + ap * hW'r)⟩
        have hO_eq1' : (1 - t) * O.1 = A'.1 - t * A.1 := by dsimp [W'] at hW'0; linarith [hW'0.1]
        have hO_eq2' : (1 - t) * O.2 = A'.2 - t * A.2 := by dsimp [W'] at hW'0; linarith [hW'0.2]
        have hOA_ne : O.1 - A.1 ≠ 0 ∨ O.2 - A.2 ≠ 0 := by
          by_contra hcon; push Not at hcon
          have hOA : O = A := Prod.ext (by linarith) (by linarith)
          have hA'1 : A'.1 = A.1 := by rw [hOA] at hO_eq1; linarith
          have hA'2 : A'.2 = A.2 := by rw [hOA] at hO_eq2; linarith
          exact hAA' (Prod.ext hA'1.symm hA'2.symm)
        rcases hOA_ne with hO1 | hO2
        · apply mul_right_cancel₀ hO1
          linarith [show (s - t) * (O.1 - A.1) = 0 by linarith]
        · apply mul_right_cancel₀ hO2
          linarith [show (s - t) * (O.2 - A.2) = 0 by linarith]
      · rw [coord_parallel_iff] at hpq_par hpr_par
        change ap * A.1 + bp * A.2 + cp = 0 at hAp
        change ap * A'.1 + bp * A'.2 + cp = 0 at hA'p
        change aq * B.1 + bq * B.2 + cq = 0 at hBq
        change aq * B'.1 + bq * B'.2 + cq = 0 at hB'q
        change ar * C.1 + br * C.2 + cr = 0 at hCr
        change ar * C'.1 + br * C'.2 + cr = 0 at hC'r
        have h1 : ap * (B'.1 - B.1) + bp * (B'.2 - B.2) = 0 := by
          rcases hq with haq | hbq
          · apply mul_left_cancel₀ haq
            linear_combination ap * (hB'q - hBq) - (B'.2 - B.2) * hpq_par
          · apply mul_left_cancel₀ hbq
            linear_combination bp * (hB'q - hBq) + (B'.1 - B.1) * hpq_par
        have h2 : ap * (C'.1 - C.1) + bp * (C'.2 - C.2) = 0 := by
          rcases hr with har | hbr
          · apply mul_left_cancel₀ har
            linear_combination ap * (hC'r - hCr) - (C'.2 - C.2) * hpr_par
          · apply mul_left_cancel₀ hbr
            linear_combination bp * (hC'r - hCr) + (C'.1 - C.1) * hpr_par
        have hBp_not : ap * (B.1 - A.1) + bp * (B.2 - A.2) ≠ 0 := by
          intro hBp
          have hdisj : ¬ ∃ P, realPlane.Inc P (CoordinateLine.ofEquation ap bp cp hp) ∧
              realPlane.Inc P (CoordinateLine.ofEquation aq bq cq hq) := by
            rcases (coord_parallel_iff).mpr hpq_par with heq | hdisj
            · exact absurd heq hpq
            · exact hdisj
          exact hdisj ⟨B, by change ap * B.1 + bp * B.2 + cp = 0; linarith, hBq⟩
        have hCp_not : ap * (C.1 - A.1) + bp * (C.2 - A.2) ≠ 0 := by
          intro hCp
          have hdisj : ¬ ∃ P, realPlane.Inc P (CoordinateLine.ofEquation ap bp cp hp) ∧
              realPlane.Inc P (CoordinateLine.ofEquation ar br cr hr) := by
            rcases (coord_parallel_iff).mpr hpr_par with heq | hdisj
            · exact absurd heq hpr
            · exact hdisj
          exact hdisj ⟨C, by change ap * C.1 + bp * C.2 + cp = 0; linarith, hCr⟩
        have hs_eq : (s - 1) * (ap * (B.1 - A.1) + bp * (B.2 - A.2)) = 0 := by
          linear_combination h1 - (hA'p - hAp) - ap * hs1 - bp * hs2
        have ht_eq : (t - 1) * (ap * (C.1 - A.1) + bp * (C.2 - A.2)) = 0 := by
          linear_combination h2 - (hA'p - hAp) - ap * ht1 - bp * ht2
        have hs1' : s = 1 := by linarith [(mul_eq_zero.mp hs_eq).resolve_right hBp_not]
        have ht1' : t = 1 := by linarith [(mul_eq_zero.mp ht_eq).resolve_right hCp_not]
        exact hs1'.trans ht1'.symm
    have hdir_a : (C.1 - B.1) * (C'.2 - B'.2) = (C.2 - B.2) * (C'.1 - B'.1) := by
      rw [show C'.2 - B'.2 = (C'.2 - A'.2) - (B'.2 - A'.2) by ring,
          show C'.1 - B'.1 = (C'.1 - A'.1) - (B'.1 - A'.1) by ring,
          hs1, hs2, ht1, ht2, hst]
      ring
    have hneBC : C.1 - B.1 ≠ 0 ∨ C.2 - B.2 ≠ 0 := by
      by_contra hcon; push Not at hcon
      apply htri
      rw [coord_collinear_iff]
      have : C = B := Prod.ext (by linarith) (by linarith)
      rw [this]; ring
    have h1 : aa * (C.1 - B.1) + ba * (C.2 - B.2) = 0 := by
      change aa * B.1 + ba * B.2 + ca = 0 at hBa
      change aa * C.1 + ba * C.2 + ca = 0 at hCa; linarith
    have h2 : aa' * (C'.1 - B'.1) + ba' * (C'.2 - B'.2) = 0 := by
      change aa' * B'.1 + ba' * B'.2 + ca' = 0 at hB'a'
      change aa' * C'.1 + ba' * C'.2 + ca' = 0 at hC'a'; linarith
    rcases hneBC with hBC1 | hBC2
    · apply mul_left_cancel₀ hBC1
      have hneB'C' : C'.1 - B'.1 ≠ 0 ∨ C'.2 - B'.2 ≠ 0 := by
        by_contra hcon; push Not at hcon
        apply htri'
        rw [coord_collinear_iff]
        have : C' = B' := Prod.ext (by linarith) (by linarith)
        rw [this]; ring
      rcases hneB'C' with hB'C'1 | hB'C'2
      · apply mul_left_cancel₀ hB'C'1
        linear_combination (C'.1 - B'.1) * ba' * h1 - (C.1 - B.1) * ba * h2 + ba * ba' * hdir_a
      · have hB'C'1_ne : C'.1 - B'.1 ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hdir_a
          exact mul_ne_zero hBC1 hB'C'2 hdir_a
        apply mul_left_cancel₀ hB'C'1_ne
        linear_combination (C'.1 - B'.1) * ba' * h1 - (C.1 - B.1) * ba * h2 + ba * ba' * hdir_a
    · apply mul_left_cancel₀ hBC2
      have hB'C'2_ne : C'.2 - B'.2 ≠ 0 := by
        intro h
        have hB'C'1_0 : C'.1 - B'.1 = 0 := by
          rw [h, mul_zero] at hdir_a
          exact (mul_eq_zero.mp hdir_a.symm).resolve_left hBC2
        apply htri'
        rw [coord_collinear_iff]
        have : C' = B' := Prod.ext (by linarith) (by linarith)
        rw [this]; ring
      apply mul_left_cancel₀ hB'C'2_ne
      linear_combination -(C'.2 - B'.2) * aa' * h1 + (C.2 - B.2) * aa * h2 + aa * aa' * hdir_a

private lemma realPlane_altitudes_concurrent (A B C : ℝ × ℝ) (a b c hA hB hC : CoordinateLine ℝ)
    (htri : ¬ realPlane.Collinear A B C)
    (hBa : realPlane.Inc B a) (hCa : realPlane.Inc C a)
    (hAb : realPlane.Inc A b) (hCb : realPlane.Inc C b)
    (hAc : realPlane.Inc A c) (hBc : realPlane.Inc B c)
    (hAhA : realPlane.Inc A hA) (hperpA : realPlane.Perp a hA)
    (hBhB : realPlane.Inc B hB) (hperpB : realPlane.Perp b hB)
    (hChC : realPlane.Inc C hC) (hperpC : realPlane.Perp c hC) :
    ∃ H : ℝ × ℝ, realPlane.Inc H hA ∧ realPlane.Inc H hB ∧ realPlane.Inc H hC := by
    obtain ⟨aa, ba, ca, ha, rfl⟩ := coordLine_eq_ofEquation a
    obtain ⟨ab, bb, cb, hb, rfl⟩ := coordLine_eq_ofEquation b
    obtain ⟨ac, bc, cc, hc, rfl⟩ := coordLine_eq_ofEquation c
    obtain ⟨aA, bA, cA, _, rfl⟩ := coordLine_eq_ofEquation hA
    obtain ⟨aB, bB, cB, _, rfl⟩ := coordLine_eq_ofEquation hB
    obtain ⟨aC, bC, cC, _, rfl⟩ := coordLine_eq_ofEquation hC
    rw [coord_perp_iff] at hperpA hperpB hperpC
    have hΔ : (C.1 - B.1) * (C.2 - A.2) - (C.2 - B.2) * (C.1 - A.1) ≠ 0 := by
      have hne := mt coord_collinear_iff.mpr htri
      intro h0
      exact hne (by linear_combination -h0)
    let Δ : ℝ := (C.1 - B.1) * (C.2 - A.2) - (C.2 - B.2) * (C.1 - A.1)
    have hΔ' : Δ ≠ 0 := hΔ
    let rhs1 : ℝ := (C.1 - B.1) * A.1 + (C.2 - B.2) * A.2
    let rhs2 : ℝ := (C.1 - A.1) * B.1 + (C.2 - A.2) * B.2
    let H : ℝ × ℝ :=
      ((rhs1 * (C.2 - A.2) - rhs2 * (C.2 - B.2)) / Δ,
       (rhs2 * (C.1 - B.1) - rhs1 * (C.1 - A.1)) / Δ)
    have hH1 : H.1 * Δ = rhs1 * (C.2 - A.2) - rhs2 * (C.2 - B.2) := div_mul_cancel₀ _ hΔ'
    have hH2 : H.2 * Δ = rhs2 * (C.1 - B.1) - rhs1 * (C.1 - A.1) := div_mul_cancel₀ _ hΔ'
    have hHA : (C.1 - B.1) * (H.1 - A.1) + (C.2 - B.2) * (H.2 - A.2) = 0 := by
      apply mul_right_cancel₀ hΔ'
      linear_combination (C.1 - B.1) * hH1 + (C.2 - B.2) * hH2
    have hHB : (C.1 - A.1) * (H.1 - B.1) + (C.2 - A.2) * (H.2 - B.2) = 0 := by
      apply mul_right_cancel₀ hΔ'
      linear_combination (C.1 - A.1) * hH1 + (C.2 - A.2) * hH2
    have hHC : (B.1 - A.1) * (H.1 - C.1) + (B.2 - A.2) * (H.2 - C.2) = 0 := by
      linear_combination hHB - hHA
    refine ⟨H, ?_, ?_, ?_⟩
    · change aA * H.1 + bA * H.2 + cA = 0
      change aA * A.1 + bA * A.2 + cA = 0 at hAhA
      have h1 : aa * (C.1 - B.1) + ba * (C.2 - B.2) = 0 := by
        change aa * B.1 + ba * B.2 + ca = 0 at hBa
        change aa * C.1 + ba * C.2 + ca = 0 at hCa; linarith
      have hneBC : C.1 - B.1 ≠ 0 ∨ C.2 - B.2 ≠ 0 := by
        by_contra hcon; push Not at hcon; apply hΔ; rw [hcon.1, hcon.2]; ring
      have hdet : aA * (C.2 - B.2) = bA * (C.1 - B.1) := by
        rcases ha with haa | hba
        · apply mul_left_cancel₀ haa; linear_combination (C.2 - B.2) * hperpA - bA * h1
        · apply mul_left_cancel₀ hba; linear_combination -(C.1 - B.1) * hperpA + aA * h1
      rcases hneBC with h1' | h2'
      · apply mul_left_cancel₀ h1'
        linear_combination (C.1 - B.1) * hAhA + aA * hHA - (H.2 - A.2) * hdet
      · apply mul_left_cancel₀ h2'
        linear_combination (C.2 - B.2) * hAhA + bA * hHA + (H.1 - A.1) * hdet
    · change aB * H.1 + bB * H.2 + cB = 0
      change aB * B.1 + bB * B.2 + cB = 0 at hBhB
      have h1 : ab * (C.1 - A.1) + bb * (C.2 - A.2) = 0 := by
        change ab * A.1 + bb * A.2 + cb = 0 at hAb
        change ab * C.1 + bb * C.2 + cb = 0 at hCb; linarith
      have hneAC : C.1 - A.1 ≠ 0 ∨ C.2 - A.2 ≠ 0 := by
        by_contra hcon; push Not at hcon; apply hΔ; rw [hcon.1, hcon.2]; ring
      have hdet : aB * (C.2 - A.2) = bB * (C.1 - A.1) := by
        rcases hb with hab | hbb
        · apply mul_left_cancel₀ hab; linear_combination (C.2 - A.2) * hperpB - bB * h1
        · apply mul_left_cancel₀ hbb; linear_combination -(C.1 - A.1) * hperpB + aB * h1
      rcases hneAC with h1' | h2'
      · apply mul_left_cancel₀ h1'
        linear_combination (C.1 - A.1) * hBhB + aB * hHB - (H.2 - B.2) * hdet
      · apply mul_left_cancel₀ h2'
        linear_combination (C.2 - A.2) * hBhB + bB * hHB + (H.1 - B.1) * hdet
    · change aC * H.1 + bC * H.2 + cC = 0
      change aC * C.1 + bC * C.2 + cC = 0 at hChC
      have h1 : ac * (B.1 - A.1) + bc * (B.2 - A.2) = 0 := by
        change ac * A.1 + bc * A.2 + cc = 0 at hAc
        change ac * B.1 + bc * B.2 + cc = 0 at hBc; linarith
      have hneAB : B.1 - A.1 ≠ 0 ∨ B.2 - A.2 ≠ 0 := by
        by_contra hcon; push Not at hcon; apply hΔ
        have : C.1 - B.1 = C.1 - A.1 := by linarith
        have : C.2 - B.2 = C.2 - A.2 := by linarith
        linarith [show (C.1 - B.1) * (C.2 - A.2) - (C.2 - B.2) * (C.1 - A.1) = 0 by
          rw [‹C.1 - B.1 = C.1 - A.1›, ‹C.2 - B.2 = C.2 - A.2›]; ring]
      have hdet : aC * (B.2 - A.2) = bC * (B.1 - A.1) := by
        rcases hc with hac | hbc
        · apply mul_left_cancel₀ hac; linear_combination (B.2 - A.2) * hperpC - bC * h1
        · apply mul_left_cancel₀ hbc; linear_combination -(B.1 - A.1) * hperpC + aC * h1
      rcases hneAB with h1' | h2'
      · apply mul_left_cancel₀ h1'
        linear_combination (B.1 - A.1) * hChC + aC * hHC - (H.2 - C.2) * hdet
      · apply mul_left_cancel₀ h2'
        linear_combination (B.2 - A.2) * hChC + bC * hHC + (H.1 - C.1) * hdet
private lemma realPlane_exists_isSymmetricAxis (ℓ₁ ℓ₂ : CoordinateLine ℝ)
    (hP : ∃ P : ℝ × ℝ, realPlane.Inc P ℓ₁ ∧ realPlane.Inc P ℓ₂)
    (_ : ¬ realPlane.IsIsotropic ℓ₁) (_ : ¬ realPlane.IsIsotropic ℓ₂) :
    ∃ ℓ : CoordinateLine ℝ, realPlane.IsSymmetricAxis ℓ ℓ₁ ℓ₂ := by
    obtain ⟨P, hP1, hP2⟩ := hP
    obtain ⟨a₁, b₁, c₁, h₁, rfl⟩ := coordLine_eq_ofEquation ℓ₁
    obtain ⟨a₂, b₂, c₂, h₂, rfl⟩ := coordLine_eq_ofEquation ℓ₂
    change a₁ * P.1 + b₁ * P.2 + c₁ = 0 at hP1
    change a₂ * P.1 + b₂ * P.2 + c₂ = 0 at hP2
    let r₁ := Real.sqrt (a₁ ^ 2 + b₁ ^ 2)
    let r₂ := Real.sqrt (a₂ ^ 2 + b₂ ^ 2)
    have hr1_pos : 0 < r₁ := Real.sqrt_pos.mpr (by
      rcases h₁ with ha | hb
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b₁)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg a₁) (sq_pos_of_ne_zero hb))
    have hr2_pos : 0 < r₂ := Real.sqrt_pos.mpr (by
      rcases h₂ with ha | hb
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b₂)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg a₂) (sq_pos_of_ne_zero hb))
    have hr1_sq : r₁ ^ 2 = a₁ ^ 2 + b₁ ^ 2 := Real.sq_sqrt (by positivity)
    have hr2_sq : r₂ ^ 2 = a₂ ^ 2 + b₂ ^ 2 := Real.sq_sqrt (by positivity)
    let u₁ := a₁ / r₁; let v₁ := b₁ / r₁
    let u₂ := a₂ / r₂; let v₂ := b₂ / r₂
    have hu1 : u₁ ^ 2 + v₁ ^ 2 = 1 := by
      dsimp [u₁, v₁]
      rw [div_pow, div_pow, ← add_div, hr1_sq, div_self (hr1_sq ▸ ne_of_gt (sq_pos_of_pos hr1_pos))]
    have hu2 : u₂ ^ 2 + v₂ ^ 2 = 1 := by
      dsimp [u₂, v₂]
      rw [div_pow, div_pow, ← add_div, hr2_sq, div_self (hr2_sq ▸ ne_of_gt (sq_pos_of_pos hr2_pos))]
    have hbis_exists : ∃ (u v : ℝ), (u ≠ 0 ∨ v ≠ 0) ∧
        (u = u₁ + u₂ ∧ v = v₁ + v₂ ∨ u = u₁ - u₂ ∧ v = v₁ - v₂) := by
      by_cases hsum : u₁ + u₂ ≠ 0 ∨ v₁ + v₂ ≠ 0
      · exact ⟨u₁ + u₂, v₁ + v₂, hsum, Or.inl ⟨rfl, rfl⟩⟩
      · push Not at hsum
        have hdiff : u₁ - u₂ ≠ 0 ∨ v₁ - v₂ ≠ 0 := by
          by_contra hcon; push Not at hcon
          have hu1_0 : u₁ = 0 := by linarith
          have hv1_0 : v₁ = 0 := by linarith
          rw [hu1_0, hv1_0] at hu1; norm_num at hu1
        exact ⟨u₁ - u₂, v₁ - v₂, hdiff, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨u, v, huv, huv_eq⟩ := hbis_exists
    let w := -(u * P.1 + v * P.2)
    let m := CoordinateLine.ofEquation u v w huv
    have h_mem : ∀ A B : ℝ × ℝ,
        realPlane.Inc A (CoordinateLine.ofEquation a₁ b₁ c₁ h₁) →
        realPlane.Sym B m A →
        realPlane.Inc B (CoordinateLine.ofEquation a₂ b₂ c₂ h₂) := by
      intro A B hA hBA
      rw [coord_sym_iff] at hBA; subst hBA
      change a₁ * A.1 + b₁ * A.2 + c₁ = 0 at hA
      change a₂ * (reflectPt u v w A).1 + b₂ * (reflectPt u v w A).2 + c₂ = 0
      have huv_pos : u ^ 2 + v ^ 2 ≠ 0 := by rcases huv with hu | hv <;> positivity
      have hA_diff : u₁ * (A.1 - P.1) + v₁ * (A.2 - P.2) = 0 := by
        dsimp [u₁, v₁]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]
        left; linarith
      have href_perp : (u ^ 2 + v ^ 2) * (u₂ * (reflectPt u v w A).1 +
          v₂ * (reflectPt u v w A).2 - (u₂ * P.1 + v₂ * P.2)) =
          (u ^ 2 + v ^ 2) * (u₂ * (A.1 - P.1) + v₂ * (A.2 - P.2)) -
          2 * (u₂ * u + v₂ * v) * (u * (A.1 - P.1) + v * (A.2 - P.2)) := by
        dsimp [reflectPt, w]
        field_simp [huv_pos]; ring
      have h_u2 : u₂ * (reflectPt u v w A).1 +
          v₂ * (reflectPt u v w A).2 - (u₂ * P.1 + v₂ * P.2) = 0 := by
        apply mul_left_cancel₀ huv_pos
        rw [mul_zero, href_perp]
        rcases huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hsym_alg : (u₁ + u₂) ^ 2 + (v₁ + v₂) ^ 2 = 2 * (1 + (u₁ * u₂ + v₁ * v₂)) := by
            linear_combination hu1 + hu2
          have hdot2 : u₂ * (u₁ + u₂) + v₂ * (v₁ + v₂) = 1 + (u₁ * u₂ + v₁ * v₂) := by
            linear_combination hu2
          linear_combination (u₂ * (A.1 - P.1) + v₂ * (A.2 - P.2)) * hsym_alg -
            2 * ((u₁ + u₂) * (A.1 - P.1) + (v₁ + v₂) * (A.2 - P.2)) * hdot2 -
            2 * (1 + (u₁ * u₂ + v₁ * v₂)) * hA_diff
        · have hsym_alg : (u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2 = 2 * (1 - (u₁ * u₂ + v₁ * v₂)) := by
            linear_combination hu1 + hu2
          have hdot2 : u₂ * (u₁ - u₂) + v₂ * (v₁ - v₂) = -(1 - (u₁ * u₂ + v₁ * v₂)) := by
            linear_combination -hu2
          linear_combination (u₂ * (A.1 - P.1) + v₂ * (A.2 - P.2)) * hsym_alg -
            2 * ((u₁ - u₂) * (A.1 - P.1) + (v₁ - v₂) * (A.2 - P.2)) * hdot2 +
            2 * (1 - (u₁ * u₂ + v₁ * v₂)) * hA_diff
      have h_a2 : a₂ * (reflectPt u v w A).1 +
          b₂ * (reflectPt u v w A).2 + c₂ =
          r₂ * (u₂ * (reflectPt u v w A).1 +
            v₂ * (reflectPt u v w A).2 - (u₂ * P.1 + v₂ * P.2)) := by
        dsimp [u₂, v₂]
        have h_mul : ∀ x : ℝ, r₂ * (x / r₂) = x := fun x ↦ mul_div_cancel₀ x (ne_of_gt hr2_pos)
        simp only [mul_sub, mul_add, ← mul_assoc, h_mul]
        linarith
      rw [h_a2, h_u2, mul_zero]
    refine ⟨m, coord_not_isotropic m, fun L ↦ ⟨fun hL ↦ ?_, fun hL A B hA hBA ↦ ?_⟩⟩
    · have htwo : ∃ A₁ A₂ : ℝ × ℝ, A₁ ≠ A₂ ∧
          realPlane.Inc A₁ (CoordinateLine.ofEquation a₁ b₁ c₁ h₁) ∧
          realPlane.Inc A₂ (CoordinateLine.ofEquation a₁ b₁ c₁ h₁) := by
        rcases h₁ with ha1 | hb1
        · exact ⟨(-c₁ / a₁, 0), (-(b₁ + c₁) / a₁, 1),
            fun h ↦ by have := congrArg Prod.snd h; norm_num at this,
            by change a₁ * (-c₁ / a₁) + b₁ * 0 + c₁ = 0; rw [mul_div_cancel₀ _ ha1]; ring,
            by change a₁ * (-(b₁ + c₁) / a₁) + b₁ * 1 + c₁ = 0; rw [mul_div_cancel₀ _ ha1]; ring⟩
        · exact ⟨(0, -c₁ / b₁), (1, -(a₁ + c₁) / b₁),
            fun h ↦ by have := congrArg Prod.fst h; norm_num at this,
            by change a₁ * 0 + b₁ * (-c₁ / b₁) + c₁ = 0; rw [mul_div_cancel₀ _ hb1]; ring,
            by change a₁ * 1 + b₁ * (-(a₁ + c₁) / b₁) + c₁ = 0; rw [mul_div_cancel₀ _ hb1]; ring⟩
      obtain ⟨A₁, A₂, hA12, hA1, hA2⟩ := htwo
      let B₁ := reflectPt u v w A₁
      let B₂ := reflectPt u v w A₂
      have hB1_sym : realPlane.Sym B₁ m A₁ := (coord_sym_iff).mpr rfl
      have hB2_sym : realPlane.Sym B₂ m A₂ := (coord_sym_iff).mpr rfl
      have hB12 : B₁ ≠ B₂ := by
        intro hB
        have h1 : A₁ = reflectPt u v w B₁ := by
          have := hB1_sym
          -- sym_symm needs IsMetricWuPlane; use reflectPt involution directly!
          dsimp [B₁, reflectPt]
          have huv_pos : u ^ 2 + v ^ 2 ≠ 0 := by rcases huv with hu | hv <;> positivity
          ext <;> dsimp <;> field_simp [huv_pos] <;> ring
        have h2 : A₂ = reflectPt u v w B₂ := by
          dsimp [B₂, reflectPt]
          have huv_pos : u ^ 2 + v ^ 2 ≠ 0 := by rcases huv with hu | hv <;> positivity
          ext <;> dsimp <;> field_simp [huv_pos] <;> ring
        exact hA12 (h1.trans (hB ▸ h2.symm))
      have h_ne : B₁ ≠ B₂ := hB12
      -- Avoid circularity with realPlane_isMetricWuPlane by using coordLine_eq_iff!
      obtain ⟨aL, bL, cL, hL', rfl⟩ := coordLine_eq_ofEquation L
      have hB1L := hL A₁ B₁ hA1 hB1_sym
      have hB2L := hL A₂ B₂ hA2 hB2_sym
      have hB1_2 := h_mem A₁ B₁ hA1 hB1_sym
      have hB2_2 := h_mem A₂ B₂ hA2 hB2_sym
      change aL * B₁.1 + bL * B₁.2 + cL = 0 at hB1L
      change aL * B₂.1 + bL * B₂.2 + cL = 0 at hB2L
      change a₂ * B₁.1 + b₂ * B₁.2 + c₂ = 0 at hB1_2
      change a₂ * B₂.1 + b₂ * B₂.2 + c₂ = 0 at hB2_2
      rw [coordLine_eq_iff]
      have hneB : B₁.1 - B₂.1 ≠ 0 ∨ B₁.2 - B₂.2 ≠ 0 := by
        by_contra hcon; push Not at hcon; exact h_ne (Prod.ext (by linarith) (by linarith))
      have hdet : aL * b₂ = a₂ * bL := by
        rcases hneB with hB1' | hB2'
        · apply mul_left_cancel₀ hB1'; linear_combination b₂ * (hB1L - hB2L) - bL * (hB1_2 - hB2_2)
        · apply mul_left_cancel₀ hB2'; linear_combination -a₂ * (hB1L - hB2L) + aL * (hB1_2 - hB2_2)
      rcases hL' with haL | hbL
      · have ha2 : a₂ ≠ 0 := fun ha2 ↦ by
          rw [ha2, zero_mul] at hdet
          exact h₂.elim (not_not.mpr ha2) (· ((mul_eq_zero.mp hdet).resolve_left haL))
        refine ⟨a₂ / aL, div_ne_zero ha2 haL, by rw [div_mul_cancel₀ _ haL], ?_, ?_⟩
        · apply mul_left_cancel₀ haL; rw [← mul_assoc, mul_div_cancel₀ _ haL]; linarith
        · apply mul_left_cancel₀ haL; rw [← mul_assoc, mul_div_cancel₀ _ haL]
          linear_combination -a₂ * hB1L + aL * hB1_2 - B₁.2 * hdet
      · have hb2 : b₂ ≠ 0 := fun hb2 ↦ by
          rw [hb2, mul_zero] at hdet
          exact h₂.elim (· ((mul_eq_zero.mp hdet.symm).resolve_right hbL)) (not_not.mpr hb2)
        refine ⟨b₂ / bL, div_ne_zero hb2 hbL, ?_, by rw [div_mul_cancel₀ _ hbL], ?_⟩
        · apply mul_left_cancel₀ hbL; rw [← mul_assoc, mul_div_cancel₀ _ hbL]; linarith
        · apply mul_left_cancel₀ hbL; rw [← mul_assoc, mul_div_cancel₀ _ hbL]
          linear_combination -b₂ * hB1L + bL * hB1_2 + B₁.1 * hdet
    · exact hL ▸ h_mem A B hA hBA

private lemma realPlane_isMetricWuPlane : realPlane.toWuStructure.IsMetricWuPlane where
  exists_unique_line := realPlane_exists_unique_line
  exists_two_points ℓ := by
    obtain ⟨a, b, c, h, rfl⟩ := coordLine_eq_ofEquation ℓ
    rcases h with ha | hb
    · refine ⟨(-c / a, 0), (-(b + c) / a, 1), ?_, ?_, ?_⟩
      · intro h; have := congrArg Prod.snd h; norm_num at this
      · change a * (-c / a) + b * 0 + c = 0; rw [mul_div_cancel₀ _ ha]; ring
      · change a * (-(b + c) / a) + b * 1 + c = 0; rw [mul_div_cancel₀ _ ha]; ring
    · refine ⟨(0, -c / b), (1, -(a + c) / b), ?_, ?_, ?_⟩
      · intro h; have := congrArg Prod.fst h; norm_num at this
      · change a * 0 + b * (-c / b) + c = 0; rw [mul_div_cancel₀ _ hb]; ring
      · change a * 1 + b * (-(a + c) / b) + c = 0; rw [mul_div_cancel₀ _ hb]; ring
  exists_noncollinear := by
    refine ⟨(0, 0), (1, 0), (0, 1), by norm_num, by norm_num, by norm_num, ?_⟩
    rw [coord_collinear_iff]; norm_num
  exists_unique_parallel ℓ A hAℓ := by
    obtain ⟨a, b, c, h, rfl⟩ := coordLine_eq_ofEquation ℓ
    change ¬ (a * A.1 + b * A.2 + c = 0) at hAℓ
    refine ⟨CoordinateLine.ofEquation a b (-(a * A.1 + b * A.2)) h, ⟨?_, ?_⟩, ?_⟩
    · change a * A.1 + b * A.2 + -(a * A.1 + b * A.2) = 0; ring
    · rintro ⟨P, hP1, hP2⟩
      change a * P.1 + b * P.2 + -(a * A.1 + b * A.2) = 0 at hP1
      change a * P.1 + b * P.2 + c = 0 at hP2
      exact hAℓ (by linarith)
    · rintro m ⟨hAm, hm_disj⟩
      obtain ⟨a', b', c', h', rfl⟩ := coordLine_eq_ofEquation m
      have hpar : realPlane.Parallel (CoordinateLine.ofEquation a' b' c' h')
          (CoordinateLine.ofEquation a b c h) := Or.inr hm_disj
      rw [coord_parallel_iff] at hpar
      change a' * A.1 + b' * A.2 + c' = 0 at hAm
      rw [coordLine_eq_iff]
      rcases h' with ha' | hb'
      · have ha : a ≠ 0 := fun ha ↦ by
          rw [ha, zero_mul] at hpar
          exact h.elim (not_not.mpr ha) (· ((mul_eq_zero.mp hpar).resolve_left ha'))
        refine ⟨a / a', div_ne_zero ha ha', by rw [div_mul_cancel₀ _ ha'], ?_, ?_⟩
        · apply mul_left_cancel₀ ha'; rw [← mul_assoc, mul_div_cancel₀ _ ha']; linarith
        · apply mul_left_cancel₀ ha'; rw [← mul_assoc, mul_div_cancel₀ _ ha']
          linear_combination -a * hAm - A.2 * hpar
      · have hb : b ≠ 0 := fun hb ↦ by
          rw [hb, mul_zero] at hpar
          exact h.elim (· ((mul_eq_zero.mp hpar.symm).resolve_right hb')) (not_not.mpr hb)
        refine ⟨b / b', div_ne_zero hb hb', ?_, by rw [div_mul_cancel₀ _ hb'], ?_⟩
        · apply mul_left_cancel₀ hb'; rw [← mul_assoc, mul_div_cancel₀ _ hb']; linarith
        · apply mul_left_cancel₀ hb'; rw [← mul_assoc, mul_div_cancel₀ _ hb']
          linear_combination -b * hAm + A.1 * hpar
  infLines := (coordinatePlane_infLines_iff_charZero ℝ).mpr inferInstance
  desargues_one := realPlane_desargues_one
  desargues_two := realPlane_desargues_two
  perp_comm ℓ₁ ℓ₂ := by
    obtain ⟨a₁, b₁, c₁, h₁, rfl⟩ := coordLine_eq_ofEquation ℓ₁
    obtain ⟨a₂, b₂, c₂, h₂, rfl⟩ := coordLine_eq_ofEquation ℓ₂
    simp only [coord_perp_iff]
    rw [mul_comm a₁ a₂, mul_comm b₁ b₂]
  exists_unique_perp O ℓ₁ := by
    obtain ⟨a, b, c, h, rfl⟩ := coordLine_eq_ofEquation ℓ₁
    have hperp_ne : -b ≠ 0 ∨ a ≠ 0 := h.symm.imp neg_ne_zero.mpr id
    refine ⟨CoordinateLine.ofEquation (-b) a (b * O.1 - a * O.2) hperp_ne,
      ⟨(coord_perp_iff).mpr (by ring),
       by change (-b) * O.1 + a * O.2 + (b * O.1 - a * O.2) = 0; ring⟩, ?_⟩
    rintro m ⟨hperp, hO⟩
    obtain ⟨a', b', c', h', rfl⟩ := coordLine_eq_ofEquation m
    rw [coord_perp_iff] at hperp
    change a' * O.1 + b' * O.2 + c' = 0 at hO
    rw [coordLine_eq_iff]
    rcases h with ha | hb
    · have hb' : b' ≠ 0 := fun hb' ↦ by
        rw [hb', mul_zero, add_zero] at hperp
        exact h'.elim (· ((mul_eq_zero.mp hperp).resolve_left ha)) (not_not.mpr hb')
      refine ⟨a / b', div_ne_zero ha hb', ?_, by rw [div_mul_cancel₀ _ hb'], ?_⟩
      · apply mul_left_cancel₀ hb'; rw [← mul_assoc, mul_div_cancel₀ _ hb']
        linear_combination -hperp
      · apply mul_left_cancel₀ hb'; rw [← mul_assoc, mul_div_cancel₀ _ hb']
        linear_combination -a * hO + O.1 * hperp
    · have ha' : a' ≠ 0 := fun ha' ↦ by
        rw [ha', mul_zero, zero_add] at hperp
        exact h'.elim (not_not.mpr ha') (· ((mul_eq_zero.mp hperp).resolve_left hb))
      refine ⟨(-b) / a', div_ne_zero (neg_ne_zero.mpr hb) ha',
        by rw [div_mul_cancel₀ _ ha'], ?_, ?_⟩
      · apply mul_left_cancel₀ ha'; rw [← mul_assoc, mul_div_cancel₀ _ ha']
        linear_combination hperp
      · apply mul_left_cancel₀ ha'; rw [← mul_assoc, mul_div_cancel₀ _ ha']
        linear_combination b * hO - O.2 * hperp
  parallel_of_perp ℓ₁ ℓ₂ ℓ₃ h12 h13 := by
    obtain ⟨a₁, b₁, c₁, h₁, rfl⟩ := coordLine_eq_ofEquation ℓ₁
    obtain ⟨a₂, b₂, c₂, h₂, rfl⟩ := coordLine_eq_ofEquation ℓ₂
    obtain ⟨a₃, b₃, c₃, h₃, rfl⟩ := coordLine_eq_ofEquation ℓ₃
    rw [coord_perp_iff] at h12 h13
    rw [coord_parallel_iff]
    rcases h₁ with ha1 | hb1
    · apply mul_left_cancel₀ ha1
      linear_combination b₃ * h12 - b₂ * h13
    · apply mul_left_cancel₀ hb1
      linear_combination -a₃ * h12 + a₂ * h13
  exists_not_isotropic O := by
    refine ⟨CoordinateLine.ofEquation 1 0 (-O.1) (Or.inl one_ne_zero),
      by change 1 * O.1 + 0 * O.2 + -O.1 = 0; ring, coord_not_isotropic _⟩
  altitudes_concurrent := realPlane_altitudes_concurrent
  exists_isSymmetricAxis := realPlane_exists_isSymmetricAxis

private lemma sbtw_iff_coord {A B C : ℝ × ℝ} :
    Sbtw ℝ A B C ↔
      A ≠ C ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        B = (A.1 + t * (C.1 - A.1), A.2 + t * (C.2 - A.2)) := by
  constructor
  · intro h
    refine ⟨h.left_ne_right, ?_⟩
    have hw : B ∈ segment ℝ A C := by
      rw [← affineSegment_eq_segment]; simpa [Wbtw] using h.wbtw
    rw [segment_eq_image_lineMap ℝ A C] at hw
    obtain ⟨t, ⟨ht0, ht1⟩, hline⟩ := hw
    refine ⟨t, ?_, ?_, ?_⟩
    · by_contra ht0'
      have ht_eq : t = 0 := le_antisymm (not_lt.mp ht0') ht0
      rw [ht_eq, AffineMap.lineMap_apply_zero] at hline
      exact h.ne_left hline.symm
    · by_contra ht1'
      have ht_eq : t = 1 := le_antisymm ht1 (not_lt.mp ht1')
      rw [ht_eq, AffineMap.lineMap_apply_one] at hline
      exact h.ne_right hline.symm
    · rw [← hline]
      ext <;> simp [AffineMap.lineMap_apply_module] <;> ring
  · rintro ⟨hAC, t, ht0, ht1, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold Wbtw
      rw [affineSegment_eq_segment, segment_eq_image_lineMap ℝ A C]
      exact ⟨t, ⟨le_of_lt ht0, le_of_lt ht1⟩,
        by ext <;> simp [AffineMap.lineMap_apply_module] <;> ring⟩
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      have hCA1 : C.1 - A.1 = 0 := (mul_eq_zero.mp (by linarith : t * (C.1 - A.1) = 0)).resolve_left
        (ne_of_gt ht0)
      have hCA2 : C.2 - A.2 = 0 := (mul_eq_zero.mp (by linarith : t * (C.2 - A.2) = 0)).resolve_left
        (ne_of_gt ht0)
      exact hAC (Prod.ext (by linarith) (by linarith))
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      have hCA1 : C.1 - A.1 = 0 := (mul_eq_zero.mp
        (by linarith : (1 - t) * (C.1 - A.1) = 0)).resolve_left (by linarith)
      have hCA2 : C.2 - A.2 = 0 := (mul_eq_zero.mp
        (by linarith : (1 - t) * (C.2 - A.2) = 0)).resolve_left (by linarith)
      exact hAC (Prod.ext (by linarith) (by linarith))

private lemma realPlane_isOrderedMetricWuPlane : realPlane.IsOrderedMetricWuPlane where
  toIsMetricWuPlane := realPlane_isMetricWuPlane
  distinct_collinear_of_be A B C h := by
    refine ⟨h.ne_left.symm, h.left_ne_right, h.ne_right, ?_⟩
    obtain ⟨_, t, _, _, rfl⟩ := sbtw_iff_coord.mp h
    rw [coord_collinear_iff]; ring
  be_symm A B C _ _ _ _ h := by
    obtain ⟨hAC, t, ht0, ht1, rfl⟩ := sbtw_iff_coord.mp h
    refine sbtw_iff_coord.mpr ⟨hAC.symm, 1 - t, by linarith, by linarith, ?_⟩
    ext <;> simp <;> ring
  exists_be A C ℓ hAC hAℓ hCℓ := by
    refine ⟨((A.1 + C.1) / 2, (A.2 + C.2) / 2), (2 * C.1 - A.1, 2 * C.2 - A.2), ?_, ?_, ?_, ?_⟩
    · rcases ℓ with ⟨_, a, b, c, _, rfl⟩
      change a * A.1 + b * A.2 + c = 0 at hAℓ
      change a * C.1 + b * C.2 + c = 0 at hCℓ
      change a * ((A.1 + C.1) / 2) + b * ((A.2 + C.2) / 2) + c = 0
      linarith
    · rcases ℓ with ⟨_, a, b, c, _, rfl⟩
      change a * A.1 + b * A.2 + c = 0 at hAℓ
      change a * C.1 + b * C.2 + c = 0 at hCℓ
      change a * (2 * C.1 - A.1) + b * (2 * C.2 - A.2) + c = 0
      linarith
    · refine sbtw_iff_coord.mpr ⟨hAC, 1 / 2, by norm_num, by norm_num, ?_⟩
      ext <;> simp <;> ring
    · have hAD : A ≠ (2 * C.1 - A.1, 2 * C.2 - A.2) := by
        intro h
        exact hAC (Prod.ext (by have := congrArg Prod.fst h; simp at this; linarith)
          (by have := congrArg Prod.snd h; simp at this; linarith))
      refine sbtw_iff_coord.mpr ⟨hAD, 1 / 2, by norm_num, by norm_num, ?_⟩
      ext <;> simp <;> ring
  be_trichotomy A B C hAB hAC hBC hcol := by
    rw [coord_collinear_iff] at hcol
    have htri : realPlane.Be A B C ∨ realPlane.Be B A C ∨ realPlane.Be A C B := by
      have hAC_ne : C.1 - A.1 ≠ 0 ∨ C.2 - A.2 ≠ 0 := by
        by_contra hcon; push Not at hcon
        exact hAC (Prod.ext (by linarith) (by linarith))
      let r : ℝ := if C.1 - A.1 ≠ 0 then (B.1 - A.1) / (C.1 - A.1)
        else (B.2 - A.2) / (C.2 - A.2)
      have hr1 : B.1 - A.1 = r * (C.1 - A.1) := by
        by_cases h1 : C.1 - A.1 ≠ 0
        · have hr : r = (B.1 - A.1) / (C.1 - A.1) := by simp [r, h1]
          rw [hr, div_mul_cancel₀ _ h1]
        · have hr : r = (B.2 - A.2) / (C.2 - A.2) := by simp [r, h1]
          have h1' : C.1 - A.1 = 0 := not_ne_iff.mp h1
          have h2 : C.2 - A.2 ≠ 0 := hAC_ne.resolve_left h1
          have hB1 : B.1 - A.1 = 0 := by
            rw [h1', mul_zero] at hcol
            exact (mul_eq_zero.mp hcol).resolve_right h2
          rw [h1', hB1, mul_zero]
      have hr2 : B.2 - A.2 = r * (C.2 - A.2) := by
        by_cases h1 : C.1 - A.1 ≠ 0
        · have hr : r = (B.1 - A.1) / (C.1 - A.1) := by simp [r, h1]
          rw [hr]; apply mul_left_cancel₀ h1
          rw [← mul_assoc, mul_div_cancel₀ _ h1]; linarith
        · have hr : r = (B.2 - A.2) / (C.2 - A.2) := by simp [r, h1]
          have h2 : C.2 - A.2 ≠ 0 := hAC_ne.resolve_left h1
          rw [hr, div_mul_cancel₀ _ h2]
      have hr0 : r ≠ 0 := by
        intro hr0; rw [hr0, zero_mul] at hr1 hr2
        exact hAB (Prod.ext (by linarith) (by linarith))
      have hr1_ne : r ≠ 1 := by
        intro hr1'; rw [hr1', one_mul] at hr1 hr2
        exact hBC (Prod.ext (by linarith) (by linarith))
      rcases lt_trichotomy r 0 with hr_neg | hr_0 | hr_pos
      · right; left
        refine sbtw_iff_coord.mpr ⟨hBC, -r / (1 - r),
          div_pos (neg_pos.mpr hr_neg) (by linarith),
          (div_lt_one (by linarith)).mpr (by linarith), ?_⟩
        ext <;> simp <;> field_simp <;> linarith
      · exact absurd hr_0 hr0
      · rcases lt_trichotomy r 1 with hr_lt1 | hr_1 | hr_gt1
        · left
          refine sbtw_iff_coord.mpr ⟨hAC, r, hr_pos, hr_lt1, ?_⟩
          ext <;> simp <;> linarith
        · exact absurd hr_1 hr1_ne
        · right; right
          refine sbtw_iff_coord.mpr ⟨hAB, 1 / r, div_pos one_pos hr_pos,
            (div_lt_one hr_pos).mpr hr_gt1, ?_⟩
          ext <;> simp <;> field_simp <;> linarith
    refine ⟨htri, ?_, ?_, ?_⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨_, t₁, ht10, _, heq1⟩ := sbtw_iff_coord.mp h1
      obtain ⟨_, t₂, ht20, _, heq2⟩ := sbtw_iff_coord.mp h2
      have hfst1 := congrArg Prod.fst heq1; have hsnd1 := congrArg Prod.snd heq1
      have hfst2 := congrArg Prod.fst heq2; have hsnd2 := congrArg Prod.snd heq2
      simp only at hfst1 hsnd1 hfst2 hsnd2
      have hAC1 : t₁ * (C.1 - A.1) = B.1 - A.1 := by linarith
      have hAC2 : t₁ * (C.2 - A.2) = B.2 - A.2 := by linarith
      have hBC1 : t₂ * (C.1 - B.1) = A.1 - B.1 := by linarith
      have hBC2 : t₂ * (C.2 - B.2) = A.2 - B.2 := by linarith
      have hprod1 : (t₁ + t₂ - t₁ * t₂) * (C.1 - A.1) = 0 := by
        linear_combination hAC1 + hBC1 - t₂ * hAC1
      have hprod2 : (t₁ + t₂ - t₁ * t₂) * (C.2 - A.2) = 0 := by
        linear_combination hAC2 + hBC2 - t₂ * hAC2
      have hpos : t₁ + t₂ - t₁ * t₂ > 0 := by nlinarith
      have hAC_ne' : C.1 - A.1 ≠ 0 ∨ C.2 - A.2 ≠ 0 := by
        by_contra hcon; push Not at hcon
        exact hAC (Prod.ext (by linarith) (by linarith))
      rcases hAC_ne' with h | h
      · exact ne_of_gt hpos ((mul_eq_zero.mp hprod1).resolve_right h)
      · exact ne_of_gt hpos ((mul_eq_zero.mp hprod2).resolve_right h)
    · rintro ⟨h1, h2⟩
      obtain ⟨_, t₁, _, ht11, heq1⟩ := sbtw_iff_coord.mp h1
      obtain ⟨_, t₂, _, ht21, heq2⟩ := sbtw_iff_coord.mp h2
      have hfst1 := congrArg Prod.fst heq1; have hsnd1 := congrArg Prod.snd heq1
      have hfst2 := congrArg Prod.fst heq2; have hsnd2 := congrArg Prod.snd heq2
      simp only at hfst1 hsnd1 hfst2 hsnd2
      have hpos : 1 - t₁ * t₂ > 0 := by nlinarith
      have hC1 : C.1 - A.1 = 0 := by
        have h' : t₁ * t₂ * (C.1 - A.1) = C.1 - A.1 := by
          have : B.1 - A.1 = t₁ * (C.1 - A.1) := by linarith
          have : C.1 - A.1 = t₂ * (B.1 - A.1) := by linarith
          linarith [show t₂ * (B.1 - A.1) = t₁ * t₂ * (C.1 - A.1) by
            rw [‹B.1 - A.1 = t₁ * (C.1 - A.1)›]; ring]
        exact (mul_eq_zero.mp (by linarith : (1 - t₁ * t₂) * (C.1 - A.1) = 0)).resolve_left
          (ne_of_gt hpos)
      have hC2 : C.2 - A.2 = 0 := by
        have h' : t₁ * t₂ * (C.2 - A.2) = C.2 - A.2 := by
          have : B.2 - A.2 = t₁ * (C.2 - A.2) := by linarith
          have : C.2 - A.2 = t₂ * (B.2 - A.2) := by linarith
          linarith [show t₂ * (B.2 - A.2) = t₁ * t₂ * (C.2 - A.2) by
            rw [‹B.2 - A.2 = t₁ * (C.2 - A.2)›]; ring]
        exact (mul_eq_zero.mp (by linarith : (1 - t₁ * t₂) * (C.2 - A.2) = 0)).resolve_left
          (ne_of_gt hpos)
      exact hAC (Prod.ext (by linarith) (by linarith))
    · rintro ⟨h1, h2⟩
      obtain ⟨_, t₁, ht10, _, heq1⟩ := sbtw_iff_coord.mp h1
      obtain ⟨_, t₂, _, ht21, heq2⟩ := sbtw_iff_coord.mp h2
      have hfst1 := congrArg Prod.fst heq1; have hsnd1 := congrArg Prod.snd heq1
      have hfst2 := congrArg Prod.fst heq2; have hsnd2 := congrArg Prod.snd heq2
      simp only at hfst1 hsnd1 hfst2 hsnd2
      have hpos : 1 - t₁ * (1 - t₂) > 0 := by nlinarith
      have h1' : A.1 - B.1 = t₁ * (C.1 - B.1) := by linarith
      have h2' : C.1 - A.1 = t₂ * (B.1 - A.1) := by linarith
      have hC1 : C.1 - B.1 = 0 := by
        have : (1 - t₁ * (1 - t₂)) * (C.1 - B.1) = 0 := by nlinarith
        exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hpos)
      have h1'' : A.2 - B.2 = t₁ * (C.2 - B.2) := by linarith
      have h2'' : C.2 - A.2 = t₂ * (B.2 - A.2) := by linarith
      have hC2 : C.2 - B.2 = 0 := by
        have : (1 - t₁ * (1 - t₂)) * (C.2 - B.2) = 0 := by nlinarith
        exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hpos)
      exact hBC (Prod.ext (by linarith) (by linarith))
  pasch A B C D ℓ m htri hAℓ hBℓ hCℓ _ _ hDℓ _ hADB := by
    rcases ℓ with ⟨_, a, b, c, _, rfl⟩
    change ¬ (a * A.1 + b * A.2 + c = 0) at hAℓ
    change ¬ (a * B.1 + b * B.2 + c = 0) at hBℓ
    change ¬ (a * C.1 + b * C.2 + c = 0) at hCℓ
    change a * D.1 + b * D.2 + c = 0 at hDℓ
    obtain ⟨_, t, ht0, ht1, heq⟩ := sbtw_iff_coord.mp hADB
    have hD1 := congrArg Prod.fst heq; have hD2 := congrArg Prod.snd heq
    simp only at hD1 hD2
    let fA := a * A.1 + b * A.2 + c
    let fB := a * B.1 + b * B.2 + c
    let fC := a * C.1 + b * C.2 + c
    have h_lin : (1 - t) * fA + t * fB = 0 := by
      dsimp [fA, fB]; linear_combination hDℓ - a * hD1 - b * hD2
    have hAB_neg : fA * fB < 0 := by
      have ht_ne : t ≠ 0 := ne_of_gt ht0
      have hB_eq : fB = -((1 - t) / t) * fA := by
        rw [neg_mul, eq_neg_iff_add_eq_zero, add_comm]
        apply mul_left_cancel₀ ht_ne; rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ ht_ne]
        linarith
      rw [hB_eq]
      have hsq : fA ^ 2 > 0 := sq_pos_of_ne_zero hAℓ
      have hpos : (1 - t) / t > 0 := div_pos (by linarith) ht0
      nlinarith
    have hAC_ne : A ≠ C := fun hAC ↦ htri (by rw [hAC, coord_collinear_iff]; ring)
    have hBC_ne : B ≠ C := fun hBC ↦ htri (by rw [hBC, coord_collinear_iff]; ring)
    by_cases hAC_neg : fA * fC < 0
    · have hdenom : fA - fC ≠ 0 := by
        intro h0; have : fA = fC := sub_eq_zero.mp h0; rw [this] at hAC_neg
        nlinarith [sq_nonneg fC]
      let t' := fA / (fA - fC)
      have ht'0 : 0 < t' := by
        dsimp [t']
        rcases lt_or_gt_of_ne (show fA ≠ 0 from hAℓ) with hA | hA
        · have hC : 0 < fC := by nlinarith
          exact div_pos_of_neg_of_neg hA (by linarith)
        · have hC : fC < 0 := by nlinarith
          exact div_pos hA (by linarith)
      have ht'1 : t' < 1 := by
        dsimp [t']
        rcases lt_or_gt_of_ne (show fA ≠ 0 from hAℓ) with hA | hA
        · have hC : 0 < fC := by nlinarith
          rw [div_lt_one_of_neg (by linarith)]; linarith
        · have hC : fC < 0 := by nlinarith
          rw [div_lt_one (by linarith)]; linarith
      refine ⟨(A.1 + t' * (C.1 - A.1), A.2 + t' * (C.2 - A.2)), ?_, Or.inl ?_⟩
      · change a * (A.1 + t' * (C.1 - A.1)) + b * (A.2 + t' * (C.2 - A.2)) + c = 0
        dsimp [t', fA, fC] at hdenom ⊢; field_simp [hdenom]; ring
      · exact sbtw_iff_coord.mpr ⟨hAC_ne, t', ht'0, ht'1, rfl⟩
    · have hBC_neg : fB * fC < 0 := by
        have h1 : fA * fC ≥ 0 := le_of_not_gt hAC_neg
        rcases lt_or_gt_of_ne (show fC ≠ 0 from hCℓ) with hC | hC
        · have hA_le : fA ≤ 0 := by nlinarith
          have hB_pos : 0 < fB := by nlinarith
          nlinarith
        · have hA_ge : 0 ≤ fA := by nlinarith
          have hB_neg : fB < 0 := by nlinarith
          nlinarith
      have hdenom : fB - fC ≠ 0 := by
        intro h0; have : fB = fC := sub_eq_zero.mp h0; rw [this] at hBC_neg
        nlinarith [sq_nonneg fC]
      let t' := fB / (fB - fC)
      have ht'0 : 0 < t' := by
        dsimp [t']
        rcases lt_or_gt_of_ne (show fB ≠ 0 from hBℓ) with hB | hB
        · have hC : 0 < fC := by nlinarith
          exact div_pos_of_neg_of_neg hB (by linarith)
        · have hC : fC < 0 := by nlinarith
          exact div_pos hB (by linarith)
      have ht'1 : t' < 1 := by
        dsimp [t']
        rcases lt_or_gt_of_ne (show fB ≠ 0 from hBℓ) with hB | hB
        · have hC : 0 < fC := by nlinarith
          rw [div_lt_one_of_neg (by linarith)]; linarith
        · have hC : fC < 0 := by nlinarith
          rw [div_lt_one (by linarith)]; linarith
      refine ⟨(B.1 + t' * (C.1 - B.1), B.2 + t' * (C.2 - B.2)), ?_, Or.inr ?_⟩
      · change a * (B.1 + t' * (C.1 - B.1)) + b * (B.2 + t' * (C.2 - B.2)) + c = 0
        dsimp [t', fB, fC] at hdenom ⊢; field_simp [hdenom]; ring
      · exact sbtw_iff_coord.mpr ⟨hBC_ne, t', ht'0, ht'1, rfl⟩

private lemma realPlane_axiomH5 : realPlane.AxiomH5 := by
  intro P₁ P₂ ℓ₁ ⟨H, B', m, hHℓ, hP2m, hHmB', hB'⟩
  obtain ⟨a, b, c, h, rfl⟩ := coordLine_eq_ofEquation ℓ₁
  obtain ⟨u, v, w, huv, rfl⟩ := coordLine_eq_ofEquation m
  change a * H.1 + b * H.2 + c = 0 at hHℓ
  change u * P₂.1 + v * P₂.2 + w = 0 at hP2m
  rw [coord_sym_iff] at hHmB'
  have hdist_sym : (H.1 - P₂.1) ^ 2 + (H.2 - P₂.2) ^ 2 =
      (B'.1 - P₂.1) ^ 2 + (B'.2 - P₂.2) ^ 2 := by
    rw [hHmB']
    dsimp [reflectPt]
    have huv_ne : u ^ 2 + v ^ 2 ≠ 0 := by rcases huv with hu | hv <;> positivity
    field_simp
    have : ((u ^ 2 + v ^ 2) * B'.1 - 2 * u * (u * B'.1 + v * B'.2 + w) -
          (u ^ 2 + v ^ 2) * P₂.1) ^ 2 +
        ((u ^ 2 + v ^ 2) * B'.2 - 2 * v * (u * B'.1 + v * B'.2 + w) -
          (u ^ 2 + v ^ 2) * P₂.2) ^ 2 -
        ((u ^ 2 + v ^ 2) * (B'.1 - P₂.1)) ^ 2 - ((u ^ 2 + v ^ 2) * (B'.2 - P₂.2)) ^ 2 =
        4 * (u ^ 2 + v ^ 2) * (u * B'.1 + v * B'.2 + w) * (u * P₂.1 + v * P₂.2 + w) := by ring
    linear_combination this + 4 * (u ^ 2 + v ^ 2) * (u * B'.1 + v * B'.2 + w) * hP2m
  have hdist_be : (B'.1 - P₂.1) ^ 2 + (B'.2 - P₂.2) ^ 2 ≤
      (P₁.1 - P₂.1) ^ 2 + (P₁.2 - P₂.2) ^ 2 := by
    rcases hB' with hbe | rfl
    · obtain ⟨_, t, ht0, ht1, heq⟩ := sbtw_iff_coord.mp hbe
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      simp only at h1 h2
      have hB1 : B'.1 - P₂.1 = t * (P₁.1 - P₂.1) := by linarith
      have hB2 : B'.2 - P₂.2 = t * (P₁.2 - P₂.2) := by linarith
      rw [hB1, hB2]
      have htsq : t ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (P₁.1 - P₂.1), sq_nonneg (P₁.2 - P₂.2)]
    · exact le_rfl
  have hcs : (a * P₂.1 + b * P₂.2 + c) ^ 2 ≤
      (a ^ 2 + b ^ 2) * ((H.1 - P₂.1) ^ 2 + (H.2 - P₂.2) ^ 2) := by
    have hdiff : a * P₂.1 + b * P₂.2 + c = a * (P₂.1 - H.1) + b * (P₂.2 - H.2) := by linarith
    rw [hdiff]
    nlinarith [sq_nonneg (a * (P₂.2 - H.2) - b * (P₂.1 - H.1))]
  have hab_pos : 0 < a ^ 2 + b ^ 2 := by rcases h with ha | hb <;> positivity
  have hdist_ineq : (a * P₂.1 + b * P₂.2 + c) ^ 2 ≤
      (a ^ 2 + b ^ 2) * ((P₁.1 - P₂.1) ^ 2 + (P₁.2 - P₂.2) ^ 2) := by
    nlinarith
  let d := a * P₂.1 + b * P₂.2 + c
  let H₀ : ℝ × ℝ := (P₂.1 - a * d / (a ^ 2 + b ^ 2), P₂.2 - b * d / (a ^ 2 + b ^ 2))
  let R2 : ℝ := (P₁.1 - P₂.1) ^ 2 + (P₁.2 - P₂.2) ^ 2 - d ^ 2 / (a ^ 2 + b ^ 2)
  have hR2 : 0 ≤ R2 := by
    dsimp [R2, d]
    rw [sub_nonneg, div_le_iff₀ hab_pos]
    linarith
  let s := Real.sqrt (R2 / (a ^ 2 + b ^ 2))
  have hs_sq : s ^ 2 = R2 / (a ^ 2 + b ^ 2) := Real.sq_sqrt (div_nonneg hR2 (le_of_lt hab_pos))
  let Q : ℝ × ℝ := (H₀.1 - b * s, H₀.2 + a * s)
  have hQℓ : a * Q.1 + b * Q.2 + c = 0 := by
    dsimp [Q, H₀, d]
    field_simp [ne_of_gt hab_pos]; ring
  have hQ_dist : (Q.1 - P₂.1) ^ 2 + (Q.2 - P₂.2) ^ 2 =
      (P₁.1 - P₂.1) ^ 2 + (P₁.2 - P₂.2) ^ 2 := by
    dsimp [Q, H₀]
    have hexpand : (-a * d / (a ^ 2 + b ^ 2) - b * s) ^ 2 +
        (-b * d / (a ^ 2 + b ^ 2) + a * s) ^ 2 =
        d ^ 2 / (a ^ 2 + b ^ 2) + (a ^ 2 + b ^ 2) * s ^ 2 := by
      field_simp [ne_of_gt hab_pos]; ring
    rw [show H₀.1 - b * s - P₂.1 = -a * d / (a ^ 2 + b ^ 2) - b * s by dsimp [H₀]; ring,
        show H₀.2 + a * s - P₂.2 = -b * d / (a ^ 2 + b ^ 2) + a * s by dsimp [H₀]; ring,
        hexpand, hs_sq]
    dsimp [R2]; field_simp [ne_of_gt hab_pos]; ring
  by_cases hQP1 : Q = P₁
  · by_cases hP12 : P₁ = P₂
    · refine ⟨CoordinateLine.ofEquation 1 0 (-P₁.1) (Or.inl one_ne_zero),
        ⟨Q, Or.inr ⟨hQP1, by rw [hQP1]; change 1 * P₁.1 + 0 * P₁.2 + -P₁.1 = 0; ring⟩, hQℓ⟩,
        by rw [← hP12]; change 1 * P₁.1 + 0 * P₁.2 + -P₁.1 = 0; ring⟩
    · have hne : P₁.2 - P₂.2 ≠ 0 ∨ P₂.1 - P₁.1 ≠ 0 := by
        by_contra hcon; push Not at hcon; exact hP12 (Prod.ext (by linarith) (by linarith))
      let mf := CoordinateLine.ofEquation (P₁.2 - P₂.2) (P₂.1 - P₁.1)
        (P₁.1 * P₂.2 - P₂.1 * P₁.2) hne
      refine ⟨mf, ⟨Q, Or.inr ⟨hQP1, by
          rw [hQP1]
          change (P₁.2 - P₂.2) * P₁.1 + (P₂.1 - P₁.1) * P₁.2 + (P₁.1 * P₂.2 - P₂.1 * P₁.2) = 0
          ring⟩, hQℓ⟩,
        by change (P₁.2 - P₂.2) * P₂.1 + (P₂.1 - P₁.1) * P₂.2 + (P₁.1 * P₂.2 - P₂.1 * P₁.2) = 0
           ring⟩
  · have hne : Q.1 - P₁.1 ≠ 0 ∨ Q.2 - P₁.2 ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hQP1 (Prod.ext (by linarith) (by linarith))
    let mf := CoordinateLine.ofEquation (Q.1 - P₁.1) (Q.2 - P₁.2)
      (-((Q.1 - P₁.1) * (P₁.1 + Q.1) / 2 + (Q.2 - P₁.2) * (P₁.2 + Q.2) / 2)) hne
    refine ⟨mf, ⟨Q, ?_, hQℓ⟩, ?_⟩
    · rw [coord_sym_iff]
      have hsq_ne : (Q.1 - P₁.1) ^ 2 + (Q.2 - P₁.2) ^ 2 ≠ 0 := by
        rcases hne with h1 | h2 <;> positivity
      ext <;> dsimp [reflectPt] <;> field_simp <;> ring
    · change (Q.1 - P₁.1) * P₂.1 + (Q.2 - P₁.2) * P₂.2 +
        (-((Q.1 - P₁.1) * (P₁.1 + Q.1) / 2 + (Q.2 - P₁.2) * (P₁.2 + Q.2) / 2)) = 0
      linarith

private lemma realPlane_axiomH6 : realPlane.AxiomH6 := by
  rw [WuStructure.axiomH6_iff]
  intro P₁ P₂ ℓ₁ ℓ₂ hP1ℓ1 hP2ℓ2 hnot_par
  obtain ⟨a₁, b₁, c₁, h₁, rfl⟩ := coordLine_eq_ofEquation ℓ₁
  obtain ⟨a₂, b₂, c₂, h₂, rfl⟩ := coordLine_eq_ofEquation ℓ₂
  rw [coord_parallel_iff] at hnot_par
  have hdet : a₁ * b₂ - a₂ * b₁ ≠ 0 := sub_ne_zero.mpr hnot_par
  let d₁ : ℝ := a₁ * P₁.1 + b₁ * P₁.2 + c₁
  let d₂ : ℝ := a₂ * P₂.1 + b₂ * P₂.2 + c₂
  have hd1 : d₁ ≠ 0 := hP1ℓ1
  have hd2 : d₂ ≠ 0 := hP2ℓ2
  let f : ℝ → ℝ → ℝ := fun u v ↦
    (u ^ 2 + v ^ 2) * (d₁ * (a₂ * u + b₂ * v) - d₂ * (a₁ * u + b₁ * v)) -
      2 * (a₁ * u + b₁ * v) * (a₂ * u + b₂ * v) * (u * (P₁.1 - P₂.1) + v * (P₁.2 - P₂.2))
  have hroot_exists : ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ f u v = 0 := by
    by_cases hf01 : f 0 1 = 0
    · exact ⟨0, 1, Or.inr one_ne_zero, hf01⟩
    · let g : ℝ → ℝ := fun t ↦ f 1 t
      let c₃ : ℝ := f 0 1
      let c₂' : ℝ := d₁ * a₂ - d₂ * a₁ - 2 * ((a₁ * b₂ + a₂ * b₁) * (P₁.2 - P₂.2) +
        b₁ * b₂ * (P₁.1 - P₂.1))
      let c₁' : ℝ := d₁ * b₂ - d₂ * b₁ - 2 * (a₁ * a₂ * (P₁.2 - P₂.2) +
        (a₁ * b₂ + a₂ * b₁) * (P₁.1 - P₂.1))
      let c₀' : ℝ := f 1 0
      have hg_expand : ∀ t : ℝ, g t = c₃ * t ^ 3 + c₂' * t ^ 2 + c₁' * t + c₀' := by
        intro t; dsimp [g, f, c₃, c₂', c₁', c₀']; ring
      let M : ℝ := 1 + |c₂' / c₃| + |c₁' / c₃| + |c₀' / c₃|
      have hM_pos' : 0 < M := by
        dsimp [M]
        linarith [abs_nonneg (c₂' / c₃), abs_nonneg (c₁' / c₃), abs_nonneg (c₀' / c₃)]
      have hM_ge1 : 1 ≤ M := by
        dsimp [M]
        linarith [abs_nonneg (c₂' / c₃), abs_nonneg (c₁' / c₃), abs_nonneg (c₀' / c₃)]
      have h_div_pos : 0 < g M / c₃ := by
        rw [hg_expand M]
        have h1 : (c₃ * M ^ 3 + c₂' * M ^ 2 + c₁' * M + c₀') / c₃ =
            M ^ 3 + (c₂' / c₃) * M ^ 2 + (c₁' / c₃) * M + (c₀' / c₃) := by
          rw [add_div, add_div, add_div, mul_div_cancel_left₀ _ hf01,
            mul_div_right_comm, mul_div_right_comm]
        rw [h1]
        have hM_le_sq : M ≤ M ^ 2 := by nlinarith
        have h1_le_sq : 1 ≤ M ^ 2 := by nlinarith
        have h2 : |c₂' / c₃| * M ^ 2 + |c₁' / c₃| * M + |c₀' / c₃| ≤
            (|c₂' / c₃| + |c₁' / c₃| + |c₀' / c₃|) * M ^ 2 := by
          nlinarith [abs_nonneg (c₁' / c₃), abs_nonneg (c₀' / c₃)]
        have h3 : -(c₂' / c₃) * M ^ 2 ≤ |c₂' / c₃| * M ^ 2 := by
          nlinarith [neg_le_abs (c₂' / c₃), sq_nonneg M]
        have h4 : -(c₁' / c₃) * M ≤ |c₁' / c₃| * M := by
          nlinarith [neg_le_abs (c₁' / c₃)]
        have h5 : -(c₀' / c₃) ≤ |c₀' / c₃| := neg_le_abs (c₀' / c₃)
        have hM3 : (|c₂' / c₃| + |c₁' / c₃| + |c₀' / c₃|) * M ^ 2 < M ^ 3 := by
          have : |c₂' / c₃| + |c₁' / c₃| + |c₀' / c₃| < M := by dsimp [M]; linarith
          nlinarith [sq_pos_of_pos hM_pos']
        linarith
      have h_div_neg : g (-M) / c₃ < 0 := by
        rw [hg_expand (-M)]
        have h1 : (c₃ * (-M) ^ 3 + c₂' * (-M) ^ 2 + c₁' * (-M) + c₀') / c₃ =
            -(M ^ 3) + (c₂' / c₃) * M ^ 2 - (c₁' / c₃) * M + (c₀' / c₃) := by
          rw [show c₃ * (-M) ^ 3 + c₂' * (-M) ^ 2 + c₁' * (-M) + c₀' =
              c₃ * -(M ^ 3) + c₂' * M ^ 2 - c₁' * M + c₀' by ring,
            add_div, sub_div, add_div, mul_div_cancel_left₀ _ hf01,
            mul_div_right_comm, mul_div_right_comm]
        rw [h1]
        have hM_le_sq : M ≤ M ^ 2 := by nlinarith
        have h1_le_sq : 1 ≤ M ^ 2 := by nlinarith
        have h2 : |c₂' / c₃| * M ^ 2 + |c₁' / c₃| * M + |c₀' / c₃| ≤
            (|c₂' / c₃| + |c₁' / c₃| + |c₀' / c₃|) * M ^ 2 := by
          nlinarith [abs_nonneg (c₁' / c₃), abs_nonneg (c₀' / c₃)]
        have h3 : (c₂' / c₃) * M ^ 2 ≤ |c₂' / c₃| * M ^ 2 := by
          nlinarith [le_abs_self (c₂' / c₃), sq_nonneg M]
        have h4 : -(c₁' / c₃) * M ≤ |c₁' / c₃| * M := by
          nlinarith [neg_le_abs (c₁' / c₃)]
        have h5 : (c₀' / c₃) ≤ |c₀' / c₃| := le_abs_self (c₀' / c₃)
        have hM3 : (|c₂' / c₃| + |c₁' / c₃| + |c₀' / c₃|) * M ^ 2 < M ^ 3 := by
          have : |c₂' / c₃| + |c₁' / c₃| + |c₀' / c₃| < M := by dsimp [M]; linarith
          nlinarith [sq_pos_of_pos hM_pos']
        linarith
      have hcont : Continuous g := by fun_prop
      have hIVT : (0 : ℝ) ∈ Set.Icc (g (-M)) (g M) ∨ (0 : ℝ) ∈ Set.Icc (g M) (g (-M)) := by
        rcases lt_or_gt_of_ne hf01 with hc3 | hc3
        · right
          have hgM : g M < 0 := by
            rw [← div_mul_cancel₀ (g M) hf01]; exact mul_neg_of_pos_of_neg h_div_pos hc3
          have hgmM : 0 < g (-M) := by
            rw [← div_mul_cancel₀ (g (-M)) hf01]; exact mul_pos_of_neg_of_neg h_div_neg hc3
          exact ⟨le_of_lt hgM, le_of_lt hgmM⟩
        · left
          have hgM : 0 < g M := by
            rw [← div_mul_cancel₀ (g M) hf01]; exact mul_pos h_div_pos hc3
          have hgmM : g (-M) < 0 := by
            rw [← div_mul_cancel₀ (g (-M)) hf01]; exact mul_neg_of_neg_of_pos h_div_neg hc3
          exact ⟨le_of_lt hgmM, le_of_lt hgM⟩
      have hmem : ∃ t ∈ Set.Icc (-M) M, g t = 0 := by
        rcases hIVT with h_left | h_right
        · exact intermediate_value_Icc (by linarith) hcont.continuousOn h_left
        · exact intermediate_value_Icc' (by linarith) hcont.continuousOn h_right
      obtain ⟨t, _, ht⟩ := hmem
      exact ⟨1, t, Or.inl one_ne_zero, ht⟩
  obtain ⟨u, v, huv, hfuv⟩ := hroot_exists
  have huv_pos : u ^ 2 + v ^ 2 ≠ 0 := by rcases huv with hu | hv <;> positivity
  let k₁ : ℝ := a₁ * u + b₁ * v
  let k₂ : ℝ := a₂ * u + b₂ * v
  have hk1 : k₁ ≠ 0 := by
    intro hk1
    have hk2 : k₂ = 0 := by
      have hf' : (u ^ 2 + v ^ 2) * (d₁ * k₂ - d₂ * k₁) -
          2 * k₁ * k₂ * (u * (P₁.1 - P₂.1) + v * (P₁.2 - P₂.2)) = 0 := hfuv
      rw [hk1, mul_zero, sub_zero, mul_zero, zero_mul, zero_mul, sub_zero] at hf'
      exact ((mul_eq_zero.mp hf').resolve_left huv_pos |> mul_eq_zero.mp).resolve_left hd1
    have hu0 : u = 0 := mul_left_cancel₀ hdet (by linear_combination b₂ * hk1 - b₁ * hk2)
    have hv0 : v = 0 := mul_left_cancel₀ hdet (by linear_combination -a₂ * hk1 + a₁ * hk2)
    exact huv.elim (· hu0) (· hv0)
  have hk2 : k₂ ≠ 0 := by
    intro hk2
    have hk1' : k₁ = 0 := by
      have hf' : (u ^ 2 + v ^ 2) * (d₁ * k₂ - d₂ * k₁) -
          2 * k₁ * k₂ * (u * (P₁.1 - P₂.1) + v * (P₁.2 - P₂.2)) = 0 := hfuv
      rw [hk2, mul_zero, zero_sub, mul_zero, zero_mul, sub_zero] at hf'
      have hneg : -(d₂ * k₁) = 0 := (mul_eq_zero.mp hf').resolve_left huv_pos
      exact (mul_eq_zero.mp (neg_eq_zero.mp hneg)).resolve_left hd2
    exact hk1 hk1'
  let w : ℝ := d₁ * (u ^ 2 + v ^ 2) / (2 * k₁) - (u * P₁.1 + v * P₁.2)
  let m := CoordinateLine.ofEquation u v w huv
  refine ⟨m, ⟨reflectPt u v w P₁, (coord_sym_iff).mpr rfl, ?_⟩,
      ⟨reflectPt u v w P₂, (coord_sym_iff).mpr rfl, ?_⟩⟩
  · change a₁ * (reflectPt u v w P₁).1 + b₁ * (reflectPt u v w P₁).2 + c₁ = 0
    dsimp [reflectPt, w]
    field_simp [huv_pos, hk1]
    dsimp [d₁, k₁]; ring
  · change a₂ * (reflectPt u v w P₂).1 + b₂ * (reflectPt u v w P₂).2 + c₂ = 0
    dsimp [reflectPt, w]
    field_simp [huv_pos, hk1]
    have hf' : (u ^ 2 + v ^ 2) * (d₁ * k₂ - d₂ * k₁) -
        2 * k₁ * k₂ * (u * (P₁.1 - P₂.1) + v * (P₁.2 - P₂.2)) = 0 := hfuv
    dsimp [d₁, d₂, k₁, k₂] at hf' ⊢
    linear_combination -hf'

end RealPlane

/-- **The real plane is an ordered origami plane, as a statement to prove.** The real plane
$\Pi_\mathbb{R}$ (the plane over $\mathbb{R}$ with strict betweenness) is an ordered origami
plane.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in *Dick de
Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and F. Yang),
Outstanding Contributions to Logic, Springer, 2024, pp. 353–377, doi:10.1007/978-3-031-47921-2_12;
read as arXiv:2012.03250v2, <https://arxiv.org/abs/2012.03250v2>: Section 9 ((H*5), (H*6), the
relation Closer, Definitions 10–12 and Theorem 8 (i)). The source does not prove it with the
corrected schema: its Theorem 8 (i) (p. 27) gives the conclusion for the coordinate plane over every
Vieta field (by its Definition 11, p. 26, a Euclidean field all of whose elements have cube roots;
$\mathbb{R}$ is one), but that theorem is stated for (InfLines) as the source prints it, and for its
own reading of (H*6), both of which the definition of ordered origami planes corrects. -/
public theorem realPlane_isOrderedOrigamiPlane : realPlane.IsOrderedOrigamiPlane where
  toIsOrderedMetricWuPlane := realPlane_isOrderedMetricWuPlane
  axiomH5 := realPlane_axiomH5
  axiomH6 := realPlane_axiomH6

end WuPlane

