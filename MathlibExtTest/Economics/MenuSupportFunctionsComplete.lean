/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Economics.MenuSupportFunctionsComplete

/-!
# Tests for menu support functions

1. **Positive nonzero test**: on $Z = \mathrm{Fin}\, 2$ with singleton menus $A = \{[1, 0]\}$,
   $B = \{[0, 1]\}$, $\lambda = 1/3$, $u = [1/\sqrt{2}, -1/\sqrt{2}] \in U$, and $\varepsilon =
   1/4 \le 1/2$, `menuSupportFunctions_mixture_union_singleton_ball` yields exact nonzero support
   values for $A$, $B$, $\frac{1}{3} A + \frac{2}{3} B$, $A \cup B$, $\{p^*\}$, and the
   $\varepsilon$-ball around $p^*$.
2. **Genuine negative boundary test**: dropping only $\varepsilon \le 1 / |Z|$ (taking
   $\varepsilon = 1 > 1/2$ on the same $Z = \mathrm{Fin}\, 2$ and $u \in U$), the support value of
   the $\varepsilon$-ball is bounded above by $1 / \sqrt{2} < 1$, so the ball identity
   $\sigma_{B_\varepsilon(p^*) \cap \Delta(Z)}(u) = \varepsilon$ genuinely fails.
-/

@[expose] public section

namespace MathlibExtTest.Economics.MenuSupportFunctionsComplete

open MathlibExt.Economics.MenuSupportFunctionsWanted

/-- Normalized tangent utility vector $u = (1/\sqrt{2}, -1/\sqrt{2})$ on `Fin 2`. -/
noncomputable def u2 : Fin 2 → ℝ := ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]

private lemma u2_mem_sphere : u2 ∈ tangentSphere (Fin 2) := by
  refine ⟨?_, ?_⟩
  · simp [u2, Fin.sum_univ_two]
  · simp only [u2, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hpos]
    linarith

private lemma e0_mem_simplex : (![(1 : ℝ), 0] : Fin 2 → ℝ) ∈ lotterySimplex (Fin 2) := by
  refine ⟨fun z => by fin_cases z <;> norm_num, by simp [Fin.sum_univ_two]⟩

private lemma e1_mem_simplex : (![(0 : ℝ), 1] : Fin 2 → ℝ) ∈ lotterySimplex (Fin 2) := by
  refine ⟨fun z => by fin_cases z <;> norm_num, by simp [Fin.sum_univ_two]⟩

/-- Positive nonzero test of `menuSupportFunctions_mixture_union_singleton_ball` on `Fin 2`. -/
theorem menuSupportFunctions_fin2_positive :
    let A : Set (Fin 2 → ℝ) := {![1, 0]}
    let B : Set (Fin 2 → ℝ) := {![0, 1]}
    supportFunction (Fin 2) A u2 = 1 / Real.sqrt 2 ∧
    supportFunction (Fin 2) B u2 = -(1 / Real.sqrt 2) ∧
    supportFunction (Fin 2) (menuMixture (Fin 2) A B (1 / 3)) u2 =
      -(1 / (3 * Real.sqrt 2)) ∧
    supportFunction (Fin 2) (A ∪ B) u2 = 1 / Real.sqrt 2 ∧
    supportFunction (Fin 2) {uniformLottery (Fin 2)} u2 = 0 ∧
    supportFunction (Fin 2) {p ∈ lotterySimplex (Fin 2) |
      Real.sqrt (∑ z, (p z - uniformLottery (Fin 2) z) ^ 2) ≤ 1 / 4} u2 = 1 / 4 := by
  intro A B
  have hA_sub : A ⊆ lotterySimplex (Fin 2) := Set.singleton_subset_iff.mpr e0_mem_simplex
  have hB_sub : B ⊆ lotterySimplex (Fin 2) := Set.singleton_subset_iff.mpr e1_mem_simplex
  obtain ⟨_, _, _, _, hmix, hunion, hsing, hunif, hball⟩ :=
    menuSupportFunctions_mixture_union_singleton_ball (Fin 2) (by decide) A B
      (Set.singleton_nonempty _) isClosed_singleton hA_sub
      (Set.singleton_nonempty _) isClosed_singleton hB_sub
      (1 / 3) (by constructor <;> norm_num) u2 u2_mem_sphere
  have hA_val : supportFunction (Fin 2) A u2 = 1 / Real.sqrt 2 := by
    rw [hsing _ e0_mem_simplex]
    simp [u2, Fin.sum_univ_two]
  have hB_val : supportFunction (Fin 2) B u2 = -(1 / Real.sqrt 2) := by
    rw [hsing _ e1_mem_simplex]
    simp [u2, Fin.sum_univ_two]
  have hmix_val : supportFunction (Fin 2) (menuMixture (Fin 2) A B (1 / 3)) u2 =
      -(1 / (3 * Real.sqrt 2)) := by
    rw [hmix (convex_singleton _) (convex_singleton _), hA_val, hB_val]
    ring
  have hunion_val : supportFunction (Fin 2) (A ∪ B) u2 = 1 / Real.sqrt 2 := by
    rw [hunion, hA_val, hB_val]
    have hpos : 0 ≤ 1 / Real.sqrt 2 := by positivity
    exact max_eq_left (by linarith)
  have hball_val : supportFunction (Fin 2) {p ∈ lotterySimplex (Fin 2) |
      Real.sqrt (∑ z, (p z - uniformLottery (Fin 2) z) ^ 2) ≤ 1 / 4} u2 = 1 / 4 :=
    hball (1 / 4) (by norm_num) (by norm_num)
  exact ⟨hA_val, hB_val, hmix_val, hunion_val, hunif, hball_val⟩

/-- Genuine negative boundary test: dropping only `eps ≤ 1 / |Z|` by taking `eps = 1 > 1 / 2`
on `Fin 2` with `u2 ∈ tangentSphere (Fin 2)`, every `p ∈ lotterySimplex (Fin 2)` satisfies
`u2 · p ≤ 1 / √2 < 1`, so the ball support value is strictly less than `eps = 1`. -/
theorem menuSupportFunctions_large_eps_fails :
    supportFunction (Fin 2) {p ∈ lotterySimplex (Fin 2) |
      Real.sqrt (∑ z, (p z - uniformLottery (Fin 2) z) ^ 2) ≤ 1} u2 ≠ 1 := by
  set B : Set (Fin 2 → ℝ) := {p ∈ lotterySimplex (Fin 2) |
    Real.sqrt (∑ z, (p z - uniformLottery (Fin 2) z) ^ 2) ≤ 1}
  have hunif_mem : uniformLottery (Fin 2) ∈ B := by
    refine ⟨⟨fun _ => by norm_num [uniformLottery], ?_⟩, ?_⟩
    · simp [uniformLottery]
    · simp [uniformLottery]
  have hle : supportFunction (Fin 2) B u2 ≤ 1 / Real.sqrt 2 := by
    refine csSup_le ⟨∑ z, u2 z * uniformLottery (Fin 2) z,
      uniformLottery (Fin 2), hunif_mem, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    simp only [u2, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hp0 : 0 ≤ p 0 := hp.1.1 0
    have hp1 : 0 ≤ p 1 := hp.1.1 1
    have hsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.1.2
    have hpos : 0 ≤ 1 / Real.sqrt 2 := by positivity
    nlinarith
  have hlt : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    have h1 : (1 : ℝ) < 2 := by norm_num
    simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num) h1
  linarith

end MathlibExtTest.Economics.MenuSupportFunctionsComplete
