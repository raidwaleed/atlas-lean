/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.BoundedMatrix.StableElementary
/-!
# Bounded units over half spaces

A bounded unit over a locally finite family of points of `X × ℝ` is stably elementary if the real
coordinates of the points are bounded below or bounded above. The same holds if the unit and its
bounded inverse preserve a partition of the family into two parts, one with real coordinates bounded
below and one with real coordinates bounded above.
-/

@[expose] public section

open Set Function

namespace MathlibExt.LinearAlgebra.BoundedMatrix

open Internal

variable {X : Type*} [PseudoMetricSpace X] {R : Type*} [Ring R] {ι : Type} [DecidableEq ι]

/-- **Half spaces.** Let $X$ be a pseudometric space, $\varepsilon$ one of the signs $1$ and $-1$,
and $c$ a real number. Let $p$ be a locally finite family of points of $X\times\mathbb R$ whose
second coordinates $t$ satisfy $\varepsilon t\ge c$. Then every bounded matrix over $p$ that has a
bounded two-sided inverse is stably elementary. -/
theorem isStablyElementary_halfSpace {p : ι → X × ℝ} (hp : LocallyFiniteFamily p) {ε c : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hc : ∀ i, c ≤ ε * (p i).2) {A B : Matrix ι ι R}
    (hA : IsBoundedMatrix p p A) (hB : IsBoundedMatrix p p B) (hAB : bmul A B = 1)
    (hBA : bmul B A = 1) : IsStablyElementary p A := by
  have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  let P : ι × ℕ → X × ℝ := fun x => ((p x.1).1, (p x.1).2 + ε * x.2)
  have hdist : ∀ i k j, dist (P (i, j)) (P (k, j)) = dist (p i) (p k) := fun i k j => by
    simp only [P, Prod.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub]
  have hP : LocallyFiniteFamily P := by
    intro x r
    -- the layer is bounded
    obtain ⟨n, hn⟩ := exists_nat_ge (ε * x.2 + r - c)
    refine (((hp x (r + n)).prod (finite_Iic n))).subset ?_
    rintro ⟨i, j⟩ h
    have h1 : dist (P (i, j)) x ≤ r := h
    have h2 : |((p i).2 + ε * j) - x.2| ≤ r := by
      rw [← Real.dist_eq]
      exact (le_max_right _ _).trans h1
    have h3 : (j : ℝ) ≤ n := by
      have h4 : ε * (((p i).2 + ε * j) - x.2) ≤ r := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hε1, one_mul]
        exact h2
      have h5 : ε * (((p i).2 + ε * j) - x.2) = ε * (p i).2 + (ε * ε) * j - ε * x.2 := by ring
      rw [h5, hεε, one_mul] at h4
      linarith [hc i]
    refine ⟨?_, by exact_mod_cast h3⟩
    have h6 : dist (p i) (P (i, j)) ≤ n := by
      simp only [P, Prod.dist_eq, dist_self]
      refine max_le (Nat.cast_nonneg n) ?_
      rw [Real.dist_eq, sub_add_cancel_left, abs_neg, abs_mul, hε1, one_mul, abs_of_nonneg
        (Nat.cast_nonneg j)]
      exact h3
    change dist (p i) x ≤ r + n
    linarith [dist_triangle (p i) (P (i, j)) x]
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have h1 := isStablyElementary_of_push hP (A := A) (B := B) (d := max a b) (fun i j => by
      simp only [P, Prod.dist_eq, dist_self]
      refine max_le zero_le_one ?_
      rw [Real.dist_eq]
      have h2 : (p i).2 + ε * ((j + 1 : ℕ) : ℝ) - ((p i).2 + ε * j) = ε := by push_cast; ring
      rw [h2, hε1])
    (fun j i k hik => by
      rw [hdist]
      exact (ha i k hik).trans (le_max_left _ _))
    (fun j i k hik => by
      rw [hdist]
      exact (hb i k hik).trans (le_max_right _ _)) hAB hBA
  have h2 : (fun i => P (i, 0)) = p := by
    funext i
    simp [P]
  rwa [h2] at h1

section Split

variable {p : ι → X} {M N : Matrix ι ι R} {W : Set ι}

omit [DecidableEq ι] in
-- The restriction of a product to a subset that is respected by the left factor.
theorem Internal.bmul_restrict (hM : ∀ i ∈ W, ∀ k, M i k ≠ 0 → k ∈ W) :
    bmul (M.submatrix ((↑) : W → ι) ((↑) : W → ι)) (N.submatrix ((↑) : W → ι) ((↑) : W → ι)) =
      (bmul M N).submatrix ((↑) : W → ι) ((↑) : W → ι) := by
  ext i k
  exact (bmul_apply_of_injective (A := M) (B := N) (g := ((↑) : W → ι)) Subtype.val_injective
    (fun j hj => ⟨⟨j, hM i i.2 j hj⟩, rfl⟩) k).symm

-- A matrix that preserves a set of indices and its complement is stably elementary if both of
-- its restrictions are.
theorem Internal.isStablyElementary_of_split (hp : LocallyFiniteFamily p)
    (hM : ∀ i k, M i k ≠ 0 → (i ∈ W ↔ k ∈ W)) [DecidableEq W] [DecidableEq ↥Wᶜ]
    (h₁ : IsStablyElementary (fun i : W => p i) (M.submatrix ((↑) : W → ι) ((↑) : W → ι)))
    (h₂ : IsStablyElementary (fun i : ↥Wᶜ => p i)
      (M.submatrix ((↑) : ↥Wᶜ → ι) ((↑) : ↥Wᶜ → ι))) : IsStablyElementary p M := by
  classical
  have h3 := h₁.fromBlocks (hp.comp_injective (e := fun i : W => (i : ι)) Subtype.val_injective)
    (hp.comp_injective (e := fun i : ↥Wᶜ => (i : ι)) Subtype.val_injective) h₂
  have h4 := h3.submatrix (q := p) (Equiv.Set.sumCompl W).symm (d := 0) (fun i => by
    by_cases hi : i ∈ W
    · rw [Equiv.Set.sumCompl_symm_apply_of_mem hi]
      simp
    · rw [Equiv.Set.sumCompl_symm_apply_of_notMem hi]
      simp)
  convert h4 using 1
  ext i k
  by_cases hi : i ∈ W <;> by_cases hk : k ∈ W
  · simp [Equiv.Set.sumCompl_symm_apply_of_mem hi, Equiv.Set.sumCompl_symm_apply_of_mem hk]
  · rw [Matrix.submatrix_apply, Equiv.Set.sumCompl_symm_apply_of_mem hi,
      Equiv.Set.sumCompl_symm_apply_of_notMem hk]
    by_contra h
    exact hk ((hM i k fun h' => h (by simp [h'])).1 hi)
  · rw [Matrix.submatrix_apply, Equiv.Set.sumCompl_symm_apply_of_notMem hi,
      Equiv.Set.sumCompl_symm_apply_of_mem hk]
    by_contra h
    exact hi ((hM i k fun h' => h (by simp [h'])).2 hk)
  · simp [Equiv.Set.sumCompl_symm_apply_of_notMem hi, Equiv.Set.sumCompl_symm_apply_of_notMem hk]

-- A bounded unit is stably elementary if it and its inverse preserve a partition of the indices
-- into a part over an upper half space and a part over a lower one.
theorem Internal.isStablyElementary_of_halfSpaces {p : ι → X × ℝ} (hp : LocallyFiniteFamily p)
    {M N : Matrix ι ι R} {W : Set ι} (hMb : IsBoundedMatrix p p M) (hNb : IsBoundedMatrix p p N)
    (hMN : bmul M N = 1) (hNM : bmul N M = 1) (hM : ∀ i k, M i k ≠ 0 → (i ∈ W ↔ k ∈ W))
    (hN : ∀ i k, N i k ≠ 0 → (i ∈ W ↔ k ∈ W)) {c : ℝ} (hW : ∀ i ∈ W, c ≤ (p i).2)
    (hW' : ∀ i ∉ W, (p i).2 ≤ -c) : IsStablyElementary p M := by
  classical
  have hone : ∀ T : Set ι, (1 : Matrix ι ι R).submatrix ((↑) : T → ι) ((↑) : T → ι) = 1 :=
    fun _ => Matrix.submatrix_one _ Subtype.val_injective
  have hbd : ∀ (T : Set ι) {L : Matrix ι ι R}, IsBoundedMatrix p p L →
      IsBoundedMatrix (fun i : T => p i) (fun i : T => p i)
        (L.submatrix ((↑) : T → ι) ((↑) : T → ι)) := fun T L ⟨d, hd⟩ => ⟨d, fun i k h => hd i k h⟩
  refine isStablyElementary_of_split hp hM (W := W) ?_ ?_
  · refine isStablyElementary_halfSpace (ε := 1) (c := c)
      (hp.comp_injective (e := fun i : W => (i : ι)) Subtype.val_injective) (Or.inl rfl)
      (fun i => by rw [one_mul]; exact hW i i.2) (hbd W hMb) (hbd W hNb) ?_ ?_
    · rw [bmul_restrict fun i hi k h => (hM i k h).1 hi, hMN, hone]
    · rw [bmul_restrict fun i hi k h => (hN i k h).1 hi, hNM, hone]
  · refine isStablyElementary_halfSpace (ε := -1) (c := c)
      (hp.comp_injective (e := fun i : ↥Wᶜ => (i : ι)) Subtype.val_injective) (Or.inr rfl)
      (fun i => by
        have h1 : (p i).2 ≤ -c := hW' i i.2
        change c ≤ -1 * (p i).2
        linarith) (hbd Wᶜ hMb) (hbd Wᶜ hNb) ?_ ?_
    · rw [bmul_restrict (W := Wᶜ) fun i hi k h hk => hi ((hM i k h).2 hk), hMN, hone]
    · rw [bmul_restrict (W := Wᶜ) fun i hi k h hk => hi ((hN i k h).2 hk), hNM, hone]

end Split

end MathlibExt.LinearAlgebra.BoundedMatrix
