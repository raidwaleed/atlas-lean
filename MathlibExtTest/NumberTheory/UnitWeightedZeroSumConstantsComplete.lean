/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.UnitWeightedZeroSumConstantsComplete
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

open scoped ArithmeticFunction.Omega

namespace MetaMathlibExt.UnitWeightedZeroSumConstantsCompleteTest

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

-- Positive test for `consecutive_prod_ge` on `ZMod 2 × ZMod 2` with weight set `{1}`.
private lemma isLeast_consecutive_zmod2 :
    IsLeast
      {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod 2,
        ∃ s t : Fin k, s ≤ t ∧
          ∃ a : Fin k → ZMod 2,
            (∀ i ∈ Finset.Icc s t, a i ∈ ({1} : Set (ZMod 2))) ∧
            ∑ i ∈ Finset.Icc s t, a i • x i = 0}
      2 := by
  refine ⟨⟨by decide, fun x => ?_⟩, ?_⟩
  · by_cases h0 : x 0 = 0
    · exact ⟨0, 0, le_rfl, fun _ => 1, fun _ _ => rfl, by simp [h0]⟩
    · by_cases h1 : x 1 = 0
      · exact ⟨1, 1, le_rfl, fun _ => 1, fun _ _ => rfl, by simp [h1]⟩
      · have hx0 : x 0 = 1 := zmod2_eq_one_of_ne_zero h0
        have hx1 : x 1 = 1 := zmod2_eq_one_of_ne_zero h1
        refine ⟨0, 1, by decide, fun _ => 1, fun _ _ => rfl, ?_⟩
        rw [show (Finset.Icc (0 : Fin 2) 1) = Finset.univ by decide, Fin.sum_univ_two]
        simp [hx0, hx1]
        decide
  · intro k hk
    by_contra hlt
    have hk1 : k = 1 := by have := hk.1; omega
    subst hk1
    obtain ⟨s, t, _, a, ha, hsum⟩ := hk.2 ![1]
    have hs : s = 0 := Fin.eq_zero s
    have ht : t = 0 := Fin.eq_zero t
    subst hs; subst ht
    have ha0 : a 0 = 1 := ha 0 (Finset.left_mem_Icc.mpr le_rfl)
    simp [ha0] at hsum

private lemma isLeast_consecutive_zmod2_prod :
    IsLeast
      {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod 2 × ZMod 2,
        ∃ s t : Fin k, s ≤ t ∧
          ∃ a : Fin k → ZMod 2,
            (∀ i ∈ Finset.Icc s t, a i ∈ ({1} : Set (ZMod 2))) ∧
            ∑ i ∈ Finset.Icc s t, a i • x i = 0}
      4 := by
  refine ⟨⟨by decide, fun x => ?_⟩, ?_⟩
  · -- Pigeonhole on the 5 prefix sums `P 0, ..., P 4` in `ZMod 2 × ZMod 2`.
    let P (m : Fin 5) : ZMod 2 × ZMod 2 :=
      ∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i.val < m.val), x i
    have hnotinj : ¬ Function.Injective P := fun hinj => by
      have := Fintype.card_le_of_injective P hinj
      norm_num at this
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨m₁, m₂, hPeq, hne⟩ := hnotinj
    wlog hlt : m₁ < m₂ generalizing m₁ m₂
    · exact this m₂ m₁ hPeq.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    let s : Fin 4 := ⟨m₁.val, by omega⟩
    let t : Fin 4 := ⟨m₂.val - 1, by omega⟩
    have hst : s ≤ t := by change m₁.val ≤ m₂.val - 1; omega
    refine ⟨s, t, hst, fun _ => 1, fun _ _ => rfl, ?_⟩
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin 4 => i.val < m₁.val))
        (Finset.Icc s t) := by
      refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
      have h1 : i.val < m₁.val := (Finset.mem_filter.mp hi1).2
      have h2 : m₁.val ≤ i.val := (Finset.mem_Icc.mp hi2).1
      omega
    have hunion :
        (Finset.univ.filter (fun i : Fin 4 => i.val < m₁.val)) ∪ Finset.Icc s t =
        Finset.univ.filter (fun i : Fin 4 => i.val < m₂.val) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
      change (i.val < m₁.val ∨ m₁.val ≤ i.val ∧ i.val ≤ m₂.val - 1) ↔ i.val < m₂.val
      omega
    have hsum_add : P m₁ + ∑ i ∈ Finset.Icc s t, x i = P m₂ := by
      dsimp only [P]
      rw [← Finset.sum_union hdisj, hunion]
    have hsum0 : ∑ i ∈ Finset.Icc s t, x i = 0 := by
      have := congrArg (· - P m₁) hsum_add
      simpa [hPeq] using this
    simpa using hsum0
  · intro k hk
    by_contra hlt
    have hle : k ≤ 3 := by omega
    let x : Fin 3 → ZMod 2 × ZMod 2 := ![(1, 0), (0, 1), (1, 0)]
    obtain ⟨s, t, hst, a, ha, hsum⟩ := hk.2 (fun i => x (Fin.castLE hle i))
    have hsum' : ∑ i ∈ Finset.Icc s t, x (Fin.castLE hle i) = 0 := by
      have heq : ∑ i ∈ Finset.Icc s t, a i • x (Fin.castLE hle i) =
          ∑ i ∈ Finset.Icc s t, x (Fin.castLE hle i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hai : a i = 1 := ha i hi
        simp [hai]
      rwa [heq] at hsum
    have hsum_eq :
        ∑ i ∈ Finset.Icc s t, x (Fin.castLE hle i) =
        ∑ j ∈ Finset.Icc (Fin.castLE hle s) (Fin.castLE hle t), x j := by
      refine Finset.sum_nbij (fun i => Fin.castLE hle i) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2⟩
      · intro i₁ _ i₂ _ hEq
        exact Fin.ext (by simpa using congrArg Fin.val hEq)
      · intro j hj
        have hj1 : s.val ≤ j.val := (Finset.mem_Icc.mp hj).1
        have hj2 : j.val ≤ t.val := (Finset.mem_Icc.mp hj).2
        refine ⟨⟨j.val, lt_of_le_of_lt hj2 t.isLt⟩, ?_, Fin.ext rfl⟩
        exact Finset.mem_Icc.mpr ⟨hj1, hj2⟩
      · intro _ _; rfl
    rw [hsum_eq] at hsum'
    have hle_st : Fin.castLE hle s ≤ Fin.castLE hle t := hst
    generalize hs' : Fin.castLE hle s = s' at hsum' hle_st
    generalize ht' : Fin.castLE hle t = t' at hsum' hle_st
    fin_cases s' <;> fin_cases t'
    all_goals first | exact absurd hsum' (by decide) | exact absurd hle_st (by decide)

example : 2 * 2 ≤ 4 :=
  consecutive_prod_ge (R := ZMod 2) (M := ZMod 2) (N := ZMod 2) ({1} : Set (ZMod 2))
    isLeast_consecutive_zmod2 isLeast_consecutive_zmod2 isLeast_consecutive_zmod2_prod

-- Positive test for `exists_unitWeightedZeroSum_card` at `n = 6`, `m = 4`.
private lemma omega_six : Ω 6 = 2 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl,
    ArithmeticFunction.cardFactors_mul (by decide) (by decide),
    ArithmeticFunction.cardFactors_apply_prime (by decide),
    ArithmeticFunction.cardFactors_apply_prime (by decide)]

example :
    ∃ I : Finset (Fin (4 + Ω 6)), I.card = 4 ∧
      ∃ a : Fin (4 + Ω 6) → ZMod 6, (∀ i ∈ I, IsUnit (a i)) ∧
        ∑ i ∈ I, a i * (![1, 2, 3, 4, 5, 1] : Fin 6 → ZMod 6)
          (Fin.cast (by rw [omega_six]) i) = 0 :=
  exists_unitWeightedZeroSum_card (n := 6) (m := 4) (by decide) ⟨2, rfl⟩
    (by rw [omega_six]; decide) _

-- Positive test for `exists_weight_mem_subspace` at `a = 1`, `m = 2`.
example :
    ∃ v ∈ LinearMap.range
        ({ toFun := fun u : Fin 2 → ZMod 2 => ![u 0, u 1, 0]
           map_add' := fun u w => by ext i; fin_cases i <;> simp
           map_smul' := fun c u => by ext i; fin_cases i <;> simp } :
          (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin (2 + 1) → ZMod 2)),
      (Finset.univ.filter fun j => v j = 1).card = 2 := by
  let f : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin (2 + 1) → ZMod 2) :=
    { toFun := fun u => ![u 0, u 1, 0]
      map_add' := fun u w => by ext i; fin_cases i <;> simp
      map_smul' := fun c u => by ext i; fin_cases i <;> simp }
  have hinj : Function.Injective f := by
    intro u w hEq
    ext i
    fin_cases i
    · simpa [f] using congrFun hEq 0
    · simpa [f] using congrFun hEq 1
  have hfin : Module.finrank (ZMod 2) (LinearMap.range f) = 2 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]
  exact exists_weight_mem_subspace (a := 1) (m := 2) ⟨1, rfl⟩ (by decide) (LinearMap.range f) hfin

-- Positive test for `gao_unit_constant_of_even` at `n = 6` (`Ω 6 = 2`, constant `8`).
example :
    IsLeast
      {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod 6,
        ∃ I : Finset (Fin k), I.card = 6 ∧
          ∃ a : Fin k → ZMod 6, (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * x i = 0}
      (6 + Ω 6) :=
  gao_unit_constant_of_even (n := 6) (by decide) ⟨3, rfl⟩

-- Positive test for `unitEquiv_profile_of_eExtremal` at `r = 2`, `x = ![1, 2, 0, 0, 0]`.
example :
    ∃ y : Fin (2 ^ 2 + 2 - 1) → ZMod (2 ^ 2),
      ((∀ i < 2 - 1, (Finset.univ.filter fun j => y j = 2 ^ i).card = 1) ∧
        Odd (Finset.univ.filter fun j => y j = 2 ^ (2 - 1)).card ∧
        ∀ j, y j = 0 ∨ ∃ i < 2, y j = 2 ^ i) ∧
      ∃ c : ZMod (2 ^ 2), IsUnit c ∧ ∃ σ : Equiv.Perm (Fin (2 ^ 2 + 2 - 1)),
        ∃ b : Fin (2 ^ 2 + 2 - 1) → ZMod (2 ^ 2), (∀ i, IsUnit (b i)) ∧
          ∀ i, c * y (σ i) = b i * (![1, 2, 0, 0, 0] : Fin 5 → ZMod 4) i := by
  refine unitEquiv_profile_of_eExtremal (r := 2) (by decide)
    (![1, 2, 0, 0, 0] : Fin 5 → ZMod 4) ?_
  change ¬ ∃ I : Finset (Fin 5), I.card = 4 ∧
    ∃ a : Fin 5 → ZMod 4, (∀ i ∈ I, IsUnit (a i)) ∧
      ∑ i ∈ I, a i * (![1, 2, 0, 0, 0] : Fin 5 → ZMod 4) i = 0
  rintro ⟨I, hIcard, a, ha, hsum⟩
  have hunit_odd : ∀ u : ZMod 4, IsUnit u → u = 1 ∨ u = 3 := by
    intro u hu
    rw [← ZMod.natCast_zmod_val u, ZMod.isUnit_iff_coprime] at hu
    fin_cases u
    · exact absurd hu (by decide)
    · exact Or.inl rfl
    · exact absurd hu (by decide)
    · exact Or.inr rfl
  have hsum_zero : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 →
      (![1, 2, 0, 0, 0] : Fin 5 → ZMod 4) j = 0 := by
    intro j h0 h1
    fin_cases j <;> simp_all
  by_cases h0 : (0 : Fin 5) ∈ I
  · by_cases h1 : (1 : Fin 5) ∈ I
    · have heq : ∑ j ∈ I, a j * (![1, 2, 0, 0, 0] : Fin 5 → ZMod 4) j =
          a 0 * 1 + a 1 * 2 := by
        rw [← Finset.sum_subset (show ({0, 1} : Finset (Fin 5)) ⊆ I by
          intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> assumption)]
        · rw [Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1)]
          rfl
        · intro j _ hjnot
          have hne0 : j ≠ 0 := fun h => hjnot (by simp [h])
          have hne1 : j ≠ 1 := fun h => hjnot (by simp [h])
          simp [hsum_zero j hne0 hne1]
      rw [heq] at hsum
      rcases hunit_odd (a 0) (ha 0 h0) with h0' | h0' <;>
        rcases hunit_odd (a 1) (ha 1 h1) with h1' | h1' <;>
        (simp [h0', h1'] at hsum; exact absurd hsum (by decide))
    · have heq : ∑ j ∈ I, a j * (![1, 2, 0, 0, 0] : Fin 5 → ZMod 4) j = a 0 * 1 := by
        rw [Finset.sum_eq_single (0 : Fin 5)]
        · rfl
        · intro j hjI hne0
          have hne1 : j ≠ 1 := fun h => h1 (h ▸ hjI)
          simp [hsum_zero j hne0 hne1]
        · intro h; exact absurd h0 h
      rw [heq] at hsum
      rcases hunit_odd (a 0) (ha 0 h0) with h0' | h0' <;>
        (simp [h0'] at hsum; exact absurd hsum (by decide))
  · have h1 : (1 : Fin 5) ∈ I := by
      by_contra h1
      have hIsub : I ⊆ ({2, 3, 4} : Finset (Fin 5)) := by
        intro j hj
        have hne0 : j ≠ 0 := fun h => h0 (h ▸ hj)
        have hne1 : j ≠ 1 := fun h => h1 (h ▸ hj)
        fin_cases j <;> simp_all
      have := Finset.card_le_card hIsub
      simp [hIcard] at this
    have heq : ∑ j ∈ I, a j * (![1, 2, 0, 0, 0] : Fin 5 → ZMod 4) j = a 1 * 2 := by
      rw [Finset.sum_eq_single (1 : Fin 5)]
      · rfl
      · intro j hjI hne1
        have hne0 : j ≠ 0 := fun h => h0 (h ▸ hjI)
        simp [hsum_zero j hne0 hne1]
      · intro h; exact absurd h1 h
    rw [heq] at hsum
    rcases hunit_odd (a 1) (ha 1 h1) with h1' | h1' <;>
      (simp [h1'] at hsum; exact absurd hsum (by decide))

-- Positive test for `davenport_proper_subgroup_ge_three` on `F = ZMod 5`, `A = ⊥`.
example :
    2 ∉ {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod 5,
      ∃ I : Finset (Fin k), I.Nonempty ∧
        ∃ a : Fin k → ZMod 5,
          (∀ i ∈ I, a i ∈ (((↑) : (ZMod 5)ˣ → ZMod 5) '' ((⊥ : Subgroup (ZMod 5)ˣ) : Set _))) ∧
          ∑ i ∈ I, a i • x i = 0} := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine davenport_proper_subgroup_ge_three (F := ZMod 5) ⊥ ?_
  intro htop
  have h2ne : (2 : ZMod 5) ≠ 0 := fun h => by
    have := congrArg ZMod.val h
    change 2 = 0 at this
    omega
  have hmem : (Units.mk0 (2 : ZMod 5) h2ne) ∈ (⊥ : Subgroup (ZMod 5)ˣ) :=
    htop.symm ▸ trivial
  rw [Subgroup.mem_bot] at hmem
  have hval := congrArg (fun u : (ZMod 5)ˣ => (u : ZMod 5).val) hmem
  change 2 = 1 at hval
  omega

-- Positive test for `davenport_unit_pow_ge_three` at `k = 2`, `p = 5`.
example :
    2 ∉ {k' : ℕ | 0 < k' ∧ ∀ x : Fin k' → ZMod 5,
      ∃ I : Finset (Fin k'), I.Nonempty ∧
        ∃ a : Fin k' → ZMod 5,
          (∀ i ∈ I, a i ∈ {x : ZMod 5 | ∃ u : ZMod 5, IsUnit u ∧ x = u ^ 2}) ∧
          ∑ i ∈ I, a i • x i = 0} :=
  davenport_unit_pow_ge_three (k := 2) (p := 5) (by decide) (by decide) (by decide)

-- Negative boundary test for `davenport_unit_pow_ge_three`:
-- dropping `p % k = 1` at `k = 2`, `p = 2` makes `2` belong to the Davenport set.
example :
    2 ∈ {k' : ℕ | 0 < k' ∧ ∀ x : Fin k' → ZMod 2,
      ∃ I : Finset (Fin k'), I.Nonempty ∧
        ∃ a : Fin k' → ZMod 2,
          (∀ i ∈ I, a i ∈ {x : ZMod 2 | ∃ u : ZMod 2, IsUnit u ∧ x = u ^ 2}) ∧
          ∑ i ∈ I, a i • x i = 0} := by
  refine ⟨by decide, fun x => ?_⟩
  have h1mem : (1 : ZMod 2) ∈ {y : ZMod 2 | ∃ u : ZMod 2, IsUnit u ∧ y = u ^ 2} :=
    ⟨1, isUnit_one, by decide⟩
  by_cases h0 : x 0 = 0
  · exact ⟨{0}, Finset.singleton_nonempty 0, fun _ => 1, fun _ _ => h1mem, by simp [h0]⟩
  · by_cases h1 : x 1 = 0
    · exact ⟨{1}, Finset.singleton_nonempty 1, fun _ => 1, fun _ _ => h1mem, by simp [h1]⟩
    · have hx0 : x 0 = 1 := zmod2_eq_one_of_ne_zero h0
      have hx1 : x 1 = 1 := zmod2_eq_one_of_ne_zero h1
      refine ⟨Finset.univ, Finset.univ_nonempty, fun _ => 1, fun _ _ => h1mem, ?_⟩
      rw [Fin.sum_univ_two]
      simp [hx0, hx1]
      decide

-- Negative boundary test for `davenport_proper_subgroup_ge_three`:
-- dropping `A ≠ ⊤` at `F = ZMod 2`, `A = ⊤` makes `2` belong to the Davenport set.
example :
    2 ∈ {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod 2,
      ∃ I : Finset (Fin k), I.Nonempty ∧
        ∃ a : Fin k → ZMod 2,
          (∀ i ∈ I, a i ∈ (((↑) : (ZMod 2)ˣ → ZMod 2) '' ((⊤ : Subgroup (ZMod 2)ˣ) : Set _))) ∧
          ∑ i ∈ I, a i • x i = 0} := by
  refine ⟨by decide, fun x => ?_⟩
  have h1mem : (1 : ZMod 2) ∈ (((↑) : (ZMod 2)ˣ → ZMod 2) '' ((⊤ : Subgroup (ZMod 2)ˣ) : Set _)) :=
    ⟨1, trivial, rfl⟩
  by_cases h0 : x 0 = 0
  · exact ⟨{0}, Finset.singleton_nonempty 0, fun _ => 1, fun _ _ => h1mem, by simp [h0]⟩
  · by_cases h1 : x 1 = 0
    · exact ⟨{1}, Finset.singleton_nonempty 1, fun _ => 1, fun _ _ => h1mem, by simp [h1]⟩
    · have hx0 : x 0 = 1 := zmod2_eq_one_of_ne_zero h0
      have hx1 : x 1 = 1 := zmod2_eq_one_of_ne_zero h1
      refine ⟨Finset.univ, Finset.univ_nonempty, fun _ => 1, fun _ _ => h1mem, ?_⟩
      rw [Fin.sum_univ_two]
      simp [hx0, hx1]
      decide

end MetaMathlibExt.UnitWeightedZeroSumConstantsCompleteTest
