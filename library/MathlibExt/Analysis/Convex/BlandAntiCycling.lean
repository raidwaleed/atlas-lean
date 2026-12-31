/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Filter.Extr
public import MathlibExt.Combinatorics.SimplexDictionary
import MathlibExt.Analysis.Convex.LinearProgrammingSimplexCriteria

/-!
# Bland's anti-cycling theorem for the simplex method

For the program of maximizing `c ⬝ᵥ x` subject to `A *ᵥ x = b` and `0 ≤ x`, start with an
invertible basis matrix and nonnegative basic coordinates. The embedding of `m` basic columns into
`n` columns implies `m ≤ n`, and the invertible initial minor implies full row rank, so the proof
needs neither hypothesis separately. Bland's rule chooses the smallest nonbasic column `j` of
positive reduced cost. For the pivot column `d = A_B⁻¹ A_j`, only positions `r` with `d r > 0`
enter the ratio test; among those minimizing the ratio of the basic coordinate to `d r`, choose the
one with smallest basic column `B r`. The theorem says that this method never visits a set of basic
columns twice, has no infinite run, and reaches a basis where it stops, with an optimal basic
feasible solution or with an unboundedness certificate.

The proof uses the largest column whose basic status changes during a putative cycle. Suppose that
a run returns to a set of basic columns. The objective does not decrease in a pivot, so on this
cycle all pivots have minimum ratio `0`, and the basic solution `x` does not change. Let `q` be the
largest column that is basic at one time of the cycle and nonbasic at another. It leaves at some
basis `B`, where a column `j` enters, and it enters at some basis `B'`. Let `u` be the edge
direction of `j` at `B`. It lies in the kernel of `A`, so `c ⬝ᵥ u` is the sum of the products `r k
* u k` with the reduced costs `r` of `B'`, and it is the reduced cost of `j` at `B`, which is
positive. So `r k * u k > 0` for some column `k`. This column changes in the cycle as well, and `k
≠ q`, so `k < q`. Since `q` enters at `B'`, `r k ≤ 0`, hence `u k < 0`. So `k` is basic at `B` with
positive pivot entry, and `x k = 0` because `k` is nonbasic at `B'`. Then `k` attains the minimum
ratio `0` at `B`, and Bland's rule would not have removed `q`.

There are finitely many sets of columns, so there is no infinite run. At every feasible basis the
rule stops or a pivot to a feasible basis exists, so some run ends where the rule stops.
-/

namespace MathlibExt.Analysis.Convex.LPSimplex

open Matrix MathlibExt.Combinatorics.SimplexDictionaryWanted

section Basis

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)

/-- The basic coordinates of a basis. -/
private noncomputable def coords (B : Fin m ↪ Fin n) : Fin m → ℝ := (A.submatrix id B)⁻¹ *ᵥ b

/-- The basic solution of a basis. -/
private noncomputable def basicSol (B : Fin m ↪ Fin n) : Fin n → ℝ :=
  Function.extend B (coords A b B) 0

/-- The reduced costs of a basis. -/
private noncomputable def redCost (B : Fin m ↪ Fin n) : Fin n → ℝ :=
  c - Aᵀ *ᵥ (((A.submatrix id B)ᵀ)⁻¹ *ᵥ fun r => c (B r))

/-- The pivot column of a column `j`. -/
private noncomputable def pivotCol (B : Fin m ↪ Fin n) (j : Fin n) : Fin m → ℝ :=
  (A.submatrix id B)⁻¹ *ᵥ fun k => A k j

/-- The column `j` is the smallest nonbasic column with positive reduced cost. -/
private def Entering (B : Fin m ↪ Fin n) (j : Fin n) : Prop :=
  j ∉ Set.range B ∧ 0 < redCost A c B j ∧ ∀ k, k ∉ Set.range B → 0 < redCost A c B k → j ≤ k

/-- The position `r` holds the smallest column among the minimum-ratio leaving positions. -/
private def Leaving (B : Fin m ↪ Fin n) (j : Fin n) (r : Fin m) : Prop :=
  IsLeavingIndex (coords A b B) (pivotCol A B j) r ∧
    ∀ s, IsLeavingIndex (coords A b B) (pivotCol A B j) s → B r ≤ B s

/-- A pivot of the simplex method with Bland's rule. -/
private def Pivot (B B' : Fin m ↪ Fin n) : Prop :=
  IsUnit (A.submatrix id B).det ∧ IsFeasibleBasis (coords A b B) ∧
    ∃ j r, Entering A c B j ∧ Leaving A b B j r ∧ B' r = j ∧ ∀ s, s ≠ r → B' s = B s

variable {A b c}

private theorem mulVec_extend_zero' (B : Fin m ↪ Fin n) (g : Fin m → ℝ) :
    A *ᵥ Function.extend B g 0 = A.submatrix id B *ᵥ g := by
  funext row
  simp only [mulVec, dotProduct, submatrix_apply, id]
  refine (Fintype.sum_of_injective B B.injective _ _ (fun k hk => ?_) fun r => ?_).symm
  · rw [Function.extend_apply' _ _ _ (by simpa using hk), Pi.zero_apply, mul_zero]
  · rw [B.injective.extend_apply]

/-- The basic solution is the only solution of `A *ᵥ x = b` that vanishes on the nonbasic
columns. -/
private theorem eq_basicSol {B : Fin m ↪ Fin n} (hB : IsUnit (A.submatrix id B).det)
    {x : Fin n → ℝ} (hx : A *ᵥ x = b) (h₀ : ∀ k, k ∉ Set.range B → x k = 0) :
    x = basicSol A b B := by
  have h : x = Function.extend B (fun r => x (B r)) 0 := by
    funext k
    by_cases hk : k ∈ Set.range B
    · obtain ⟨r, rfl⟩ := hk
      rw [B.injective.extend_apply]
    · rw [Function.extend_apply' _ _ _ hk, h₀ k hk, Pi.zero_apply]
  have h' : (fun r => x (B r)) = coords A b B := by
    rw [coords, ← hx, h, mulVec_extend_zero', mulVec_mulVec, nonsing_inv_mul _ hB, one_mulVec]
    funext r
    rw [B.injective.extend_apply]
  rw [basicSol, ← h']
  exact h

private theorem mulVec_basicSol {B : Fin m ↪ Fin n} (hB : IsUnit (A.submatrix id B).det) :
    A *ᵥ basicSol A b B = b := by
  rw [basicSol, mulVec_extend_zero', coords, mulVec_mulVec, mul_nonsing_inv _ hB, one_mulVec]

private theorem basicSol_apply (B : Fin m ↪ Fin n) (r : Fin m) :
    basicSol A b B (B r) = coords A b B r :=
  B.injective.extend_apply _ _ _

private theorem basicSol_of_notMem {B : Fin m ↪ Fin n} {k : Fin n} (hk : k ∉ Set.range B) :
    basicSol A b B k = 0 := Function.extend_apply' _ _ _ hk

private theorem redCost_apply {B : Fin m ↪ Fin n} (hB : IsUnit (A.submatrix id B).det)
    (r : Fin m) : redCost A c B (B r) = 0 := by
  have h : (A.submatrix id B)ᵀ *ᵥ (((A.submatrix id B)ᵀ)⁻¹ *ᵥ fun r => c (B r)) =
      fun r => c (B r) := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_transpose _ hB), one_mulVec]
  exact sub_eq_zero.2 (congrFun h r).symm

/-- On the kernel of `A` the objective is given by the reduced costs of any basis. -/
private theorem dotProduct_eq_redCost (B : Fin m ↪ Fin n) {u : Fin n → ℝ} (hu : A *ᵥ u = 0) :
    c ⬝ᵥ u = redCost A c B ⬝ᵥ u := by
  rw [redCost, sub_dotProduct, mulVec_transpose, ← dotProduct_mulVec, hu, dotProduct_zero, sub_zero]

private theorem mem_compl_map {B : Fin m ↪ Fin n} {j : Fin n} :
    j ∈ (Finset.univ.map B)ᶜ ↔ j ∉ Set.range B := by
  simp

/-- The basis after a pivot step is invertible and feasible, and the objective grows by the minimum
ratio times the reduced cost. -/
private theorem pivot_facts {B B' : Fin m ↪ Fin n} (hB : IsUnit (A.submatrix id B).det)
    (hf : IsFeasibleBasis (coords A b B)) {j : Fin n} {r : Fin m} (hj : j ∉ Set.range B)
    (hc : 0 < redCost A c B j) (hr : IsLeavingIndex (coords A b B) (pivotCol A B j) r)
    (h₁ : B' r = j) (h₂ : ∀ s, s ≠ r → B' s = B s) :
    IsUnit (A.submatrix id B').det ∧ IsFeasibleBasis (coords A b B') ∧
      c ⬝ᵥ basicSol A b B' = c ⬝ᵥ basicSol A b B +
        coords A b B r / pivotCol A B j r * redCost A c B j := by
  obtain ⟨B'', h₁', h₂', -, hu, hf', hv, -⟩ :=
    (simplex_optimality_unboundedness_improvement_criteria A b c B hB hf).2.2 j (mem_compl_map.2 hj)
      hc r hr.1 hr.2
  obtain rfl : B' = B'' := by
    ext s
    by_cases hs : s = r
    · rw [hs, h₁, h₁']
    · rw [h₂ s hs, h₂' s hs]
  exact ⟨hu, hf', hv⟩

/-- The edge direction of the entering column `j`: it lies in the kernel of `A`, is `1` at `j`, has
the value `-d r` at the basic column at position `r`, and vanishes elsewhere. -/
private theorem exists_direction {B : Fin m ↪ Fin n} (hB : IsUnit (A.submatrix id B).det)
    {j : Fin n} (hj : j ∉ Set.range B) :
    ∃ u : Fin n → ℝ, A *ᵥ u = 0 ∧ u j = 1 ∧ (∀ r, u (B r) = -pivotCol A B j r) ∧
      ∀ k, k ≠ j → k ∉ Set.range B → u k = 0 := by
  have hjB (r : Fin m) : B r ≠ j := fun h => hj ⟨r, h⟩
  refine ⟨Function.extend B (-pivotCol A B j) 0 + Pi.single j 1, ?_, ?_, fun r => ?_,
    fun k hk hk' => ?_⟩
  · rw [mulVec_add, mulVec_extend_zero', mulVec_neg, pivotCol, mulVec_mulVec,
      mul_nonsing_inv _ hB, one_mulVec, mulVec_single_one]
    funext k
    simp
  · rw [Pi.add_apply, Function.extend_apply' _ _ _ hj, Pi.single_eq_same, Pi.zero_apply, zero_add]
  · rw [Pi.add_apply, B.injective.extend_apply, Pi.single_eq_of_ne (hjB r), add_zero, Pi.neg_apply]
  · rw [Pi.add_apply, Function.extend_apply' _ _ _ hk', Pi.single_eq_of_ne hk, Pi.zero_apply,
      add_zero]

/-- Along the edge direction the objective changes by the reduced cost of the entering column. -/
private theorem dotProduct_direction {B : Fin m ↪ Fin n} (hB : IsUnit (A.submatrix id B).det)
    {j : Fin n} {u : Fin n → ℝ} (hu : A *ᵥ u = 0) (hj : u j = 1)
    (h₀ : ∀ k, k ≠ j → k ∉ Set.range B → u k = 0) : c ⬝ᵥ u = redCost A c B j := by
  rw [dotProduct_eq_redCost B hu, dotProduct, Finset.sum_eq_single j]
  · rw [hj, mul_one]
  · intro k _ hk
    by_cases hk' : k ∈ Set.range B
    · obtain ⟨r, rfl⟩ := hk'
      rw [redCost_apply hB, zero_mul]
    · rw [h₀ k hk hk', mul_zero]
  · exact fun h => absurd (Finset.mem_univ j) h

/-- A run of Bland pivots of positive length does not return to the same set of basic columns. -/
private theorem no_cycle {Bs : ℕ → Fin m ↪ Fin n} {a e : ℕ} (hae : a < e)
    (hP : ∀ t, a ≤ t → t < e → Pivot A b c (Bs t) (Bs (t + 1)))
    (hS : Set.range (Bs a) = Set.range (Bs e)) : False := by
  -- One step: the new basis is again feasible and the objective does not decrease.
  have hstep (t : ℕ) (h₁ : a ≤ t) (h₂ : t < e) : IsUnit (A.submatrix id (Bs (t + 1))).det ∧
      c ⬝ᵥ basicSol A b (Bs t) ≤ c ⬝ᵥ basicSol A b (Bs (t + 1)) := by
    obtain ⟨hu, hf, j, r, hj, hr, hr', hs⟩ := hP t h₁ h₂
    obtain ⟨h₃, -, h₄⟩ := pivot_facts hu hf hj.1 hj.2.1 hr.1 hr' hs
    refine ⟨h₃, ?_⟩
    rw [h₄]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (hf r) hr.1.1.le) hj.2.1.le)
  have hunit (t : ℕ) (h₁ : a ≤ t) (h₂ : t ≤ e) : IsUnit (A.submatrix id (Bs t)).det := by
    rcases h₂.lt_or_eq with h | rfl
    · exact (hP t h₁ h).1
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hae
      exact (hstep (a + t) (Nat.le_add_right a t) (Nat.lt_succ_self _)).1
  have hmono (s t : ℕ) (h₁ : a ≤ s) (h₂ : s ≤ t) : t ≤ e →
      c ⬝ᵥ basicSol A b (Bs s) ≤ c ⬝ᵥ basicSol A b (Bs t) := by
    induction t, h₂ using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ t ht ih =>
      exact fun h => (ih (Nat.le_of_succ_le h)).trans (hstep t (h₁.trans ht) h).2
  -- The objective is constant, so all pivots are degenerate and the basic solution is constant.
  have hends : basicSol A b (Bs a) = basicSol A b (Bs e) :=
    eq_basicSol (hunit e hae.le le_rfl) (mulVec_basicSol (hunit a le_rfl hae.le)) fun k hk =>
      basicSol_of_notMem (hS ▸ hk)
  have hzero (t : ℕ) (h₁ : a ≤ t) (h₂ : t < e) {j : Fin n} {r : Fin m}
      (hj : Entering A c (Bs t) j) (hr : Leaving A b (Bs t) j r) (hr' : Bs (t + 1) r = j)
      (hs : ∀ s, s ≠ r → Bs (t + 1) s = Bs t s) : coords A b (Bs t) r = 0 := by
    have h₃ := (pivot_facts (c := c) (hP t h₁ h₂).1 (hP t h₁ h₂).2.1 hj.1 hj.2.1 hr.1 hr' hs).2.2
    have h₄ : c ⬝ᵥ basicSol A b (Bs (t + 1)) ≤ c ⬝ᵥ basicSol A b (Bs t) :=
      (hmono (t + 1) e (Nat.le_succ_of_le h₁) h₂ le_rfl).trans
        (hends ▸ hmono a t le_rfl h₁ h₂.le)
    have h₅ : coords A b (Bs t) r / pivotCol A (Bs t) j r * redCost A c (Bs t) j ≤ 0 := by
      linarith
    have h₆ := nonpos_of_mul_nonpos_left h₅ hj.2.1
    have h₇ : coords A b (Bs t) r ≤ 0 := by
      rwa [div_le_iff₀ hr.1.1, zero_mul] at h₆
    exact le_antisymm h₇ ((hP t h₁ h₂).2.1 r)
  have hsol (t : ℕ) (h₁ : a ≤ t) : t ≤ e → basicSol A b (Bs t) = basicSol A b (Bs a) := by
    induction t, h₁ using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ t ht ih =>
      intro h
      rw [← ih (Nat.le_of_succ_le h)]
      obtain ⟨hu, -, j, r, hj, hr, hr', hs⟩ := hP t ht h
      refine (eq_basicSol (hstep t ht h).1 (mulVec_basicSol hu) fun k hk => ?_).symm
      by_cases hk' : k ∈ Set.range (Bs t)
      · obtain ⟨s, rfl⟩ := hk'
        have hsr : s = r := by
          by_contra hsr
          exact hk ⟨s, hs s hsr⟩
        rw [hsr, basicSol_apply, hzero t ht h hj hr hr' hs]
      · exact basicSol_of_notMem hk'
  -- A column that is basic at one time and nonbasic at another both enters and leaves.
  have hdown (k : Fin n) (h : ∀ t, a ≤ t → t < e → k ∈ Set.range (Bs t) →
      k ∈ Set.range (Bs (t + 1))) (s t : ℕ) (h₁ : a ≤ s) (h₂ : s ≤ t) : t ≤ e →
        k ∈ Set.range (Bs s) → k ∈ Set.range (Bs t) := by
    induction t, h₂ using Nat.le_induction with
    | base => exact fun _ hk => hk
    | succ t ht ih => exact fun h' hk => h t (h₁.trans ht) h' (ih (Nat.le_of_succ_le h') hk)
  have hup (k : Fin n) (h : ∀ t, a ≤ t → t < e → k ∈ Set.range (Bs (t + 1)) →
      k ∈ Set.range (Bs t)) (s t : ℕ) (h₁ : a ≤ s) (h₂ : s ≤ t) : t ≤ e →
        k ∈ Set.range (Bs t) → k ∈ Set.range (Bs s) := by
    induction t, h₂ using Nat.le_induction with
    | base => exact fun _ hk => hk
    | succ t ht ih => exact fun h' hk => ih (Nat.le_of_succ_le h') (h t (h₁.trans ht) h' hk)
  let Fickle : Fin n → Prop := fun k => (∃ t, a ≤ t ∧ t ≤ e ∧ k ∈ Set.range (Bs t)) ∧
    ∃ t, a ≤ t ∧ t ≤ e ∧ k ∉ Set.range (Bs t)
  have hleaves (k : Fin n) (hk : Fickle k) :
      ∃ t, a ≤ t ∧ t < e ∧ k ∈ Set.range (Bs t) ∧ k ∉ Set.range (Bs (t + 1)) := by
    by_contra! h
    obtain ⟨⟨t₁, h₁, h₁', hk₁⟩, t₂, h₂, h₂', hk₂⟩ := hk
    have h₃ := hdown k h t₁ e h₁ h₁' le_rfl hk₁
    exact hk₂ (hdown k h a t₂ le_rfl h₂ h₂' (hS ▸ h₃))
  have henters (k : Fin n) (hk : Fickle k) :
      ∃ t, a ≤ t ∧ t < e ∧ k ∉ Set.range (Bs t) ∧ k ∈ Set.range (Bs (t + 1)) := by
    by_contra! h
    have h' : ∀ t, a ≤ t → t < e → k ∈ Set.range (Bs (t + 1)) → k ∈ Set.range (Bs t) :=
      fun t h₁ h₂ => not_imp_not.1 (h t h₁ h₂)
    obtain ⟨⟨t₁, h₁, h₁', hk₁⟩, t₂, h₂, h₂', hk₂⟩ := hk
    have h₃ := hup k h' a t₁ le_rfl h₁ h₁' hk₁
    exact hk₂ (hup k h' t₂ e h₂ h₂' le_rfl (hS ▸ h₃))
  -- The largest such column `q`, a step `t₁` at which it leaves and a step `t₂` at which it enters.
  obtain ⟨q, hq, hmax⟩ : ∃ q, Fickle q ∧ ∀ k, Fickle k → k ≤ q := by
    classical
    have hne : (Finset.univ.filter Fickle).Nonempty := by
      obtain ⟨-, -, j, r, hj, -, hr', -⟩ := hP a le_rfl hae
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, ⟨a + 1, Nat.le_succ a, hae, r, hr'⟩,
        a, le_rfl, hae.le, hj.1⟩⟩
    refine ⟨_, (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2, fun k hk => ?_⟩
    exact Finset.le_max' _ k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)
  obtain ⟨t₁, h₁, h₁', hq₁, hq₁'⟩ := hleaves q hq
  obtain ⟨t₂, h₂, h₂', hq₂, hq₂'⟩ := henters q hq
  obtain ⟨hu₁, hf₁, j, r, hj, hr, hr', hs⟩ := hP t₁ h₁ h₁'
  obtain ⟨hu₂, -, j₂, r₂, hj₂, -, hr₂', hs₂⟩ := hP t₂ h₂ h₂'
  have hqr : Bs t₁ r = q := by
    obtain ⟨s, rfl⟩ := hq₁
    have hsr : s = r := by
      by_contra hsr
      exact hq₁' ⟨s, hs s hsr⟩
    rw [hsr]
  have hqj : j₂ = q := by
    obtain ⟨s, hs'⟩ := hq₂'
    by_cases hsr : s = r₂
    · rw [← hs', hsr, hr₂']
    · exact absurd ⟨s, (hs₂ s hsr).symm.trans hs'⟩ hq₂
  subst hqj
  -- The edge direction at the first step, seen by the reduced costs at the second step.
  obtain ⟨u, hu, huj, huB, hu₀⟩ := exists_direction hu₁ hj.1
  have hpos : 0 < redCost A c (Bs t₂) ⬝ᵥ u := by
    rw [← dotProduct_eq_redCost _ hu, dotProduct_direction hu₁ hu huj hu₀]
    exact hj.2.1
  obtain ⟨k, hk⟩ : ∃ k, 0 < redCost A c (Bs t₂) k * u k := by
    by_contra! h
    exact absurd (Finset.sum_nonpos fun k _ => h k) (not_le.2 hpos)
  have hk₂ : k ∉ Set.range (Bs t₂) := by
    rintro ⟨s, rfl⟩
    rw [redCost_apply hu₂, zero_mul] at hk
    exact lt_irrefl _ hk
  have hfk : Fickle k := by
    refine ⟨?_, t₂, h₂, h₂'.le, hk₂⟩
    by_cases hkj : k = j
    · exact ⟨t₁ + 1, Nat.le_succ_of_le h₁, h₁', r, hr'.trans hkj.symm⟩
    · refine ⟨t₁, h₁, h₁'.le, ?_⟩
      by_contra hk'
      rw [hu₀ k hkj hk', mul_zero] at hk
      exact lt_irrefl _ hk
  have hkq : k < j₂ := by
    refine lt_of_le_of_ne (hmax k hfk) ?_
    rintro rfl
    rw [← hqr, huB] at hk
    have h₃ := hr.1.1
    have h₄ := hqr ▸ hj₂.2.1
    exact absurd hk (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos h₄.le (neg_nonpos.2 h₃.le)))
  have hneg : redCost A c (Bs t₂) k ≤ 0 := by
    by_contra! h
    exact absurd (hj₂.2.2 k hk₂ h) (not_le.2 hkq)
  have huk : u k < 0 := by
    by_contra! h
    exact absurd hk (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hneg h))
  obtain ⟨s, rfl⟩ : k ∈ Set.range (Bs t₁) := by
    by_contra hk'
    by_cases hkj : k = j
    · rw [hkj, huj] at huk
      exact absurd huk (by norm_num)
    · rw [hu₀ k hkj hk'] at huk
      exact lt_irrefl _ huk
  -- The position of `k` is a minimum-ratio leaving position with a smaller column than `q`.
  have hcs : coords A b (Bs t₁) s = 0 := by
    rw [← basicSol_apply, hsol t₁ h₁ h₁'.le, ← hsol t₂ h₂ h₂'.le]
    exact basicSol_of_notMem hk₂
  have hds : 0 < pivotCol A (Bs t₁) j s := by
    rw [huB] at huk
    linarith
  have hleave : IsLeavingIndex (coords A b (Bs t₁)) (pivotCol A (Bs t₁) j) s := by
    refine ⟨hds, fun i hi => ?_⟩
    rw [hcs, zero_div]
    exact div_nonneg (hf₁ i) hi.le
  exact absurd (hqr ▸ hr.2 s hleave) (not_le.2 hkq)

/-- At a feasible basis Bland's rule stops with an optimal solution or with an unboundedness
certificate, or there is a pivot to another feasible basis. -/
private theorem stop_or_pivot {B : Fin m ↪ Fin n} (hB : IsUnit (A.submatrix id B).det)
    (hf : IsFeasibleBasis (coords A b B)) :
    (((∀ j, j ∉ Set.range B → redCost A c B j ≤ 0) ∧
        basicSol A b B ∈ {x | A *ᵥ x = b ∧ 0 ≤ x} ∧
        IsMaxOn (fun x => c ⬝ᵥ x) {x | A *ᵥ x = b ∧ 0 ≤ x} (basicSol A b B)) ∨
      ∃ j, Entering A c B j ∧ pivotCol A B j ≤ 0 ∧
        ¬BddAbove ((fun x => c ⬝ᵥ x) '' {x | A *ᵥ x = b ∧ 0 ≤ x})) ∨
    ∃ B', Pivot A b c B B' ∧ IsUnit (A.submatrix id B').det ∧ IsFeasibleBasis (coords A b B') := by
  classical
  obtain ⟨hopt, hunb, himp⟩ := simplex_optimality_unboundedness_improvement_criteria A b c B hB hf
  by_cases h : ∀ j, j ∉ Set.range B → redCost A c B j ≤ 0
  · exact Or.inl (Or.inl ⟨h, (hopt fun j hj => h j (mem_compl_map.1 hj)).1⟩)
  push Not at h
  obtain ⟨j, hj⟩ : ∃ j, Entering A c B j := by
    have hne : (Finset.univ.filter fun j => j ∉ Set.range B ∧ 0 < redCost A c B j).Nonempty := by
      obtain ⟨j, hj⟩ := h
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
    have hmem := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    exact ⟨_, hmem.1, hmem.2, fun k hk hk' =>
      Finset.min'_le _ k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk, hk'⟩)⟩
  by_cases hd : pivotCol A B j ≤ 0
  · refine Or.inl (Or.inr ⟨j, hj, hd, ?_⟩)
    obtain ⟨h₁, h₂⟩ := hunb j (mem_compl_map.2 hj.1) hj.2.1 hd
    rintro ⟨M, hM⟩
    obtain ⟨t, ht, ht'⟩ := ((h₂.eventually_gt_atTop M).and (Filter.eventually_ge_atTop 0)).exists
    exact absurd (hM ⟨_, (h₁ t ht').1, rfl⟩) (not_le.2 ht)
  right
  obtain ⟨r, hr⟩ : ∃ r, Leaving A b B j r := by
    have hne : (Finset.univ.filter fun i => 0 < pivotCol A B j i).Nonempty := by
      rw [Pi.le_def] at hd
      push Not at hd
      obtain ⟨i, hi⟩ := hd
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _
      (fun i => coords A b B i / pivotCol A B j i) hne
    have hne' : (Finset.univ.filter fun i =>
        IsLeavingIndex (coords A b B) (pivotCol A B j) i).Nonempty :=
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, (Finset.mem_filter.1 hi).2, fun k hk =>
        hmin k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)⟩⟩
    obtain ⟨r, hr, hr'⟩ := Finset.exists_min_image _ (fun i => B i) hne'
    exact ⟨r, (Finset.mem_filter.1 hr).2, fun s hs =>
      hr' s (Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩)⟩
  obtain ⟨B', h₁, h₂, -, hu, hf', -⟩ := himp j (mem_compl_map.2 hj.1) hj.2.1 r hr.1.1 hr.1.2
  exact ⟨B', ⟨hB, hf, j, r, hj, hr, h₁, h₂⟩, hu, hf'⟩

/-- There is no infinite run of Bland pivots. -/
private theorem no_infinite_run (Bs : ℕ → Fin m ↪ Fin n) :
    ¬ ∀ t, Pivot A b c (Bs t) (Bs (t + 1)) := by
  intro h
  refine not_injective_infinite_finite (fun t => Set.range (Bs t)) fun s t hst => ?_
  rcases lt_trichotomy s t with h' | h' | h'
  · exact (no_cycle h' (fun t _ _ => h t) hst).elim
  · exact h'
  · exact (no_cycle h' (fun t _ _ => h t) hst.symm).elim

end Basis

/-- **Bland's anti-cycling theorem for the simplex method.** Let $A$ be a real $m\times n$
matrix of full row rank $m$ (so $m\le n$), let $b\in\mathbb{R}^m$ and $c\in\mathbb{R}^n$, and let
$P=\{x\in\mathbb{R}^n : Ax=b,\ x\ge 0\}$ be the feasible set of the program of maximizing
$c^\top x$ over $P$; inequalities between vectors are componentwise. A basis is an injective
map $B$ from the positions $0,\dots,m-1$ to the columns of $A$; its image, the set of basic
columns, is also written $B$, and the columns outside it are nonbasic. For a basis $B$ let
$A_B$ be the $m\times m$ matrix whose column $r$ is column $B(r)$ of $A$, let
$\bar b=A_B^{-1}b$ (the basic coordinates), let $x^B$ be the basic solution, with
$x^B_{B(r)}=\bar b_r$ for every position $r$ and $x^B_k=0$ for every nonbasic column $k$, let
$\bar c=c-A^\top(A_B^\top)^{-1}c_B$ be the reduced costs, where $c_B=(c_{B(r)})_r$, and for a
column $j$ let $d=A_B^{-1}A_j$ be its pivot column, where $A_j$ is column $j$ of $A$. A position
$r$ is a minimum-ratio leaving position for $j$ when $d_r>0$ and $\bar b_r/d_r\le\bar b_s/d_s$
for every position $s$ with $d_s>0$ (`IsLeavingIndex`).

A **Bland pivot** from a basis $B$ to a basis $B'$ is a step at which $A_B$ is invertible and
$\bar b\ge 0$ (`IsFeasibleBasis`), the entering column $j$ is the smallest nonbasic column with
$\bar c_j>0$, the leaving position $r$ is a minimum-ratio leaving position for $j$ whose
column $B(r)$ is the smallest among the columns of all minimum-ratio leaving positions for
$j$, and $B'$ puts $j$ at position $r$ and keeps $B'(s)=B(s)$ for every position $s\ne r$, so
that the set $B'$ is $(B\setminus\{B(r)\})\cup\{j\}$. Columns are compared by their indices.

Let $B_0$ be a basis with $A_{B_0}$ invertible and $A_{B_0}^{-1}b\ge 0$. Then:

1. (No basis is visited twice.) For every $k$ and every sequence of bases
   $B_0,B_1,\dots,B_k$ starting at $B_0$ in which each $B_{t+1}$ is obtained from $B_t$ by a
   Bland pivot, the sets $B_0,\dots,B_k$ of basic columns are pairwise distinct.
2. (No infinite run.) There is no infinite sequence of bases starting at $B_0$ in which each
   term is obtained from the previous one by a Bland pivot.
3. (Termination.) There are $k$ and a sequence of bases $B_0,\dots,B_k$ starting at $B_0$, each
   obtained from the previous one by a Bland pivot, such that $A_{B_k}$ is invertible,
   $A_{B_k}^{-1}b\ge 0$, and Bland's rule stops at $B_k$ in one of two ways:
   - (optimal) $\bar c_j\le 0$ for every nonbasic column $j$ of $B_k$, and the basic solution
     $x^{B_k}$ lies in $P$ and maximizes $c^\top x$ over $P$;
   - (unbounded) the smallest nonbasic column $j$ of $B_k$ with $\bar c_j>0$ has pivot column
     $d\le 0$, and $c^\top x$ is not bounded above on $P$.

The hypotheses $m\le n$ and $\operatorname{rank}A=m$ are included; both already follow from the
invertibility of $A_{B_0}$.

Sources: R. G. Bland, *New finite pivoting rules for the simplex method*, Mathematics of
Operations Research 2(2) (1977), 103–107 (Theorem 1.1); A. Schrijver, *Theory of Linear and
Integer Programming*, Wiley, 1986 (Ch. 11, §11.3). -/
public theorem bland_anti_cycling {m n : ℕ} (_hmn : m ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (_hfull : A.rank = m)
    (B₀ : Fin m ↪ Fin n) (hB₀ : IsUnit (A.submatrix id B₀).det)
    (hfeas₀ : IsFeasibleBasis ((A.submatrix id B₀)⁻¹ *ᵥ b)) :
    let P : Set (Fin n → ℝ) := {x | A *ᵥ x = b ∧ 0 ≤ x}
    let bbar : (Fin m ↪ Fin n) → Fin m → ℝ := fun B => (A.submatrix id B)⁻¹ *ᵥ b
    let xB : (Fin m ↪ Fin n) → Fin n → ℝ := fun B => Function.extend B (bbar B) 0
    let cbar : (Fin m ↪ Fin n) → Fin n → ℝ := fun B =>
      c - Aᵀ *ᵥ (((A.submatrix id B)ᵀ)⁻¹ *ᵥ fun r => c (B r))
    let d : (Fin m ↪ Fin n) → Fin n → Fin m → ℝ := fun B j =>
      (A.submatrix id B)⁻¹ *ᵥ fun k => A k j
    let IsBlandEntering : (Fin m ↪ Fin n) → Fin n → Prop := fun B j =>
      j ∉ Set.range B ∧ 0 < cbar B j ∧ ∀ k, k ∉ Set.range B → 0 < cbar B k → j ≤ k
    let IsBlandLeaving : (Fin m ↪ Fin n) → Fin n → Fin m → Prop := fun B j r =>
      IsLeavingIndex (bbar B) (d B j) r ∧
        ∀ s, IsLeavingIndex (bbar B) (d B j) s → B r ≤ B s
    let IsBlandPivot : (Fin m ↪ Fin n) → (Fin m ↪ Fin n) → Prop := fun B B' =>
      IsUnit (A.submatrix id B).det ∧ IsFeasibleBasis (bbar B) ∧
        ∃ j r, IsBlandEntering B j ∧ IsBlandLeaving B j r ∧ B' r = j ∧
          ∀ s, s ≠ r → B' s = B s
    (∀ (k : ℕ) (Bs : ℕ → Fin m ↪ Fin n), Bs 0 = B₀ →
        (∀ t < k, IsBlandPivot (Bs t) (Bs (t + 1))) →
        ∀ s ≤ k, ∀ t ≤ k, Set.range (Bs s) = Set.range (Bs t) → s = t) ∧
      (¬∃ Bs : ℕ → Fin m ↪ Fin n, Bs 0 = B₀ ∧ ∀ t, IsBlandPivot (Bs t) (Bs (t + 1))) ∧
      ∃ (k : ℕ) (Bs : ℕ → Fin m ↪ Fin n), Bs 0 = B₀ ∧
        (∀ t < k, IsBlandPivot (Bs t) (Bs (t + 1))) ∧
        IsUnit (A.submatrix id (Bs k)).det ∧ IsFeasibleBasis (bbar (Bs k)) ∧
        (((∀ j, j ∉ Set.range (Bs k) → cbar (Bs k) j ≤ 0) ∧
            xB (Bs k) ∈ P ∧ IsMaxOn (fun x => c ⬝ᵥ x) P (xB (Bs k))) ∨
          ∃ j, IsBlandEntering (Bs k) j ∧ d (Bs k) j ≤ 0 ∧
            ¬BddAbove ((fun x => c ⬝ᵥ x) '' P)) := by
  intro P bbar xB cbar d IsBlandEntering IsBlandLeaving IsBlandPivot
  refine ⟨fun k Bs _ hP s hs t ht hst => ?_, fun ⟨Bs, _, hP⟩ => no_infinite_run Bs hP, ?_⟩
  · rcases lt_trichotomy s t with h | h | h
    · exact (no_cycle h (fun i _ hi => hP i (hi.trans_le ht)) hst).elim
    · exact h
    · exact (no_cycle h (fun i _ hi => hP i (hi.trans_le hs)) hst.symm).elim
  -- `Q B` says that some run from `B` ends where the rule stops.
  let Stop : (Fin m ↪ Fin n) → Prop := fun B => ((∀ j, j ∉ Set.range B → cbar B j ≤ 0) ∧
    xB B ∈ P ∧ IsMaxOn (fun x => c ⬝ᵥ x) P (xB B)) ∨
      ∃ j, IsBlandEntering B j ∧ d B j ≤ 0 ∧ ¬BddAbove ((fun x => c ⬝ᵥ x) '' P)
  let Q : (Fin m ↪ Fin n) → Prop := fun B => ∃ (k : ℕ) (Bs : ℕ → Fin m ↪ Fin n), Bs 0 = B ∧
    (∀ t < k, IsBlandPivot (Bs t) (Bs (t + 1))) ∧ IsUnit (A.submatrix id (Bs k)).det ∧
      IsFeasibleBasis (bbar (Bs k)) ∧ Stop (Bs k)
  change Q B₀
  by_contra hQ
  let T := {B : Fin m ↪ Fin n // IsUnit (A.submatrix id B).det ∧ IsFeasibleBasis (bbar B) ∧ ¬ Q B}
  have hnext (B : T) : ∃ B' : T, IsBlandPivot B.1 B'.1 := by
    obtain ⟨B, hB, hf, hB'⟩ := B
    rcases stop_or_pivot (c := c) hB hf with h | ⟨B', h, hu, hf'⟩
    · exact absurd ⟨0, fun _ => B, rfl, fun t ht => absurd ht (Nat.not_lt_zero t), hB, hf, h⟩ hB'
    · refine ⟨⟨B', hu, hf', ?_⟩, h⟩
      rintro ⟨k, Bs, h₀, hP, hk⟩
      refine hB' ⟨k + 1, fun t => Nat.casesOn t B Bs, rfl, fun t ht => ?_, hk⟩
      cases t with
      | zero =>
        change Pivot A b c B (Bs 0)
        rw [h₀]
        exact h
      | succ t => exact hP t (Nat.lt_of_succ_lt_succ ht)
  choose next hnext using hnext
  let Bs : ℕ → T := fun t => Nat.rec ⟨B₀, hB₀, hfeas₀, hQ⟩ (fun _ B => next B) t
  exact no_infinite_run (A := A) (b := b) (c := c) (fun t => (Bs t).1) fun t => hnext (Bs t)

end MathlibExt.Analysis.Convex.LPSimplex
