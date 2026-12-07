/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedHofstadterOrder
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofLEqAddHofCount
public import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofLIterateBasic
public import MathlibExt.NumberTheory.GeneralizedHofstadterGaloisInsertion
public import MathlibExt.NumberTheory.GeneralizedHofstadterIterateCounts
public import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofLSuccComparison
public import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofstadterFIterateEventuallyLtOfRootPowLt
public import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofCountEqWitnesses
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise order of generalized Hofstadter functions

Statements from Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3
(arXiv:2410.00529; TeX source read for the definitions). The theorem `hofL_iterate_basic` is
proved in `MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofLIterateBasic`. The theorem
`hofL_succ_comparison` is proved in
`MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofLSuccComparison`. The theorem
`hofstadterF_iterate_eventually_lt_of_root_pow_lt` is proved in
`MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofstadterFIterateEventuallyLtOfRootPowLt`.
The theorem `hofCount_eq_witnesses` is proved in
`MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofCountEqWitnesses`.

For `k ≥ 1`, `F_k(0) = 0` and `F_k(n) = n - F_k^k(n - 1)` (`hofstadterF`; exponents are
iterates, written `f^[j]`). `F_2` is Hofstadter's `G` and `F_3` is `H`. The substitution
`τ_k` maps `k ↦ k 1` and `i ↦ i + 1` for `1 ≤ i < k` (`hofTau`), `x_k` is its fixed point,
read off the prefixes `τ_k^n(k)` (`hofWord`), `L_k(n) = |τ_k(x_k[0:n))|` (`hofL`), and
`C_k^{(P)}(n) = #{0 ≤ j < n : P(x_k[j])}` (`hofCount`). The constants `α_k` and `β_k`, the
positive zeros of `X^k + X - 1` and `X^k - X^{k-1} - 1`, enter statements as hypotheses on a
real root, so no new definition is needed. The paper's `f <_∞ g` is `∀ᶠ n in atTop, f n < g n`.
-/

open Filter Topology

namespace MetaMathlibExt

@[expose] public section

/-! ### Theorem 1: Pointwise order of `hofstadterF` -/

/-- **Pointwise order of the generalized Hofstadter functions.** For every $k \ge 1$ and every
natural number $n$, the generalized Hofstadter functions satisfy $F_k(n) \le F_{k+1}(n)$.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Theorem 1 (`jis-2026-26.3.3-thm-1`). -/
public theorem hofstadterF_le_succ {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    hofstadterF k n ≤ hofstadterF (k + 1) n := by
  simpa only [Function.iterate_one] using hofstadterF_iterate_le_succ hk 1 n

/-! ### Helpers for limits and root relations -/

section Helpers

private lemma alpha_lt_one {k : ℕ} {a : ℝ} (ha : 0 < a ∧ a ^ k + a - 1 = 0) :
    a < 1 := by
  by_contra! hge
  have h1 : 1 ≤ a ^ k := one_le_pow₀ hge
  linarith [ha.2]

private lemma alpha_mul_beta_eq_one {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    (ha : 0 < a ∧ a ^ k + a - 1 = 0) (hb : 0 < b ∧ b ^ k - b ^ (k - 1) - 1 = 0) :
    a * b = 1 := by
  have hb_inv : (1 / b) ^ k + (1 / b) - 1 = 0 := by
    have hbk : 0 < b ^ k := pow_pos hb.1 k
    have h1 : b ^ (k - 1) * b = b ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
    have hnum : 1 + b ^ (k - 1) - b ^ k = 0 := by linarith [hb.2]
    have heq : (1 / b) ^ k + 1 / b - 1 = (1 + b ^ (k - 1) - b ^ k) / b ^ k := by
      rw [one_div, inv_pow]
      field_simp [hb.1.ne', hbk.ne']
      linarith [h1]
    rw [heq, hnum, zero_div]
  have heq : a = 1 / b := by
    have hb_inv_pos : 0 < 1 / b := one_div_pos.mpr hb.1
    rcases lt_trichotomy a (1 / b) with hlt | heq | hgt
    · have hpow : a ^ k < (1 / b) ^ k := pow_lt_pow_left₀ hlt ha.1.le (by omega)
      linarith [ha.2, hb_inv]
    · exact heq
    · have hpow : (1 / b) ^ k < a ^ k := pow_lt_pow_left₀ hgt hb_inv_pos.le (by omega)
      linarith [ha.2, hb_inv]
  rw [heq, one_div_mul_cancel hb.1.ne']

private lemma alpha_pow_pred_eq_beta_sub_one {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    (ha : 0 < a ∧ a ^ k + a - 1 = 0) (hb : 0 < b ∧ b ^ k - b ^ (k - 1) - 1 = 0) :
    a ^ (k - 1) = b - 1 := by
  have hab : a * b = 1 := alpha_mul_beta_eq_one hk ha hb
  have ha_pow : a ^ (k - 1) * a = a ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have h1 : a ^ (k - 1) * (a * b) = b - 1 := by
    calc
      a ^ (k - 1) * (a * b) = a ^ k * b := by rw [← mul_assoc, ha_pow]
      _ = (1 - a) * b := by rw [show a ^ k = 1 - a by linarith [ha.2]]
      _ = b - a * b := by ring
      _ = b - 1 := by rw [hab]
  rwa [hab, mul_one] at h1

-- A sequence satisfying `w (m + k) = α * w (m + k - 1) + (1 - α) * w m` with `0 < α < 1`
-- converges to a limit inside `[min_{i < k} w i, max_{i < k} w i]`.
private lemma convex_recurrence_tendsto {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (w : ℕ → ℝ) (hrec : ∀ m, w (m + k) = α * w (m + k - 1) + (1 - α) * w m) :
    ∃ c : ℝ,
      ((Finset.range k).inf' (Finset.nonempty_range_iff.mpr (by omega)) w ≤ c ∧
        c ≤ (Finset.range k).sup' (Finset.nonempty_range_iff.mpr (by omega)) w) ∧
      Tendsto w atTop (𝓝 c) := by
  have hne : (Finset.range k).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  let M (n : ℕ) : ℝ := (Finset.range k).sup' hne (fun i => w (n + i))
  let m (n : ℕ) : ℝ := (Finset.range k).inf' hne (fun i => w (n + i))
  have hm_le : ∀ n i, i < k → m n ≤ w (n + i) := fun n i hi =>
    Finset.inf'_le (fun j => w (n + j)) (Finset.mem_range.mpr hi)
  have hle_M : ∀ n i, i < k → w (n + i) ≤ M n := fun n i hi =>
    Finset.le_sup' (fun j => w (n + j)) (Finset.mem_range.mpr hi)
  have hM_anti : Antitone M := by
    apply antitone_nat_of_succ_le
    intro n
    rw [Finset.sup'_le_iff]
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases hik : i + 1 < k
    · rw [show n + 1 + i = n + (i + 1) by omega]
      exact hle_M n (i + 1) hik
    · rw [show n + 1 + i = n + k by omega, hrec n, show n + k - 1 = n + (k - 1) by omega]
      have h1 := hle_M n (k - 1) (by omega)
      have h2 : w n ≤ M n := by simpa using hle_M n 0 (by omega)
      nlinarith
  have hm_mono : Monotone m := by
    apply monotone_nat_of_le_succ
    intro n
    rw [Finset.le_inf'_iff]
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases hik : i + 1 < k
    · rw [show n + 1 + i = n + (i + 1) by omega]
      exact hm_le n (i + 1) hik
    · rw [show n + 1 + i = n + k by omega, hrec n, show n + k - 1 = n + (k - 1) by omega]
      have h1 := hm_le n (k - 1) (by omega)
      have h2 : m n ≤ w n := by simpa using hm_le n 0 (by omega)
      nlinarith
  have hm_le_M : ∀ n, m n ≤ M n := fun n =>
    (hm_le n 0 (by omega)).trans (hle_M n 0 (by omega))
  set δ : ℝ := min α (1 - α)
  have hδ0 : 0 < δ := lt_min hα0 (by linarith)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans hα1.le
  have hspread : ∀ n, M (n + k) - m (n + k) ≤ (1 - δ ^ k / 2) * (M n - m n) := by
    intro n
    set mid : ℝ := (M n + m n) / 2
    have hdiff_nonneg : 0 ≤ M n - m n := by linarith [hm_le_M n]
    have hhalf1 : M n - mid = (M n - m n) / 2 := by simp only [mid]; ring
    have hhalf2 : mid - m n = (M n - m n) / 2 := by simp only [mid]; ring
    by_cases hlow : w n ≤ mid
    · have hup : ∀ j, j ≤ k → w (n + k + j) ≤ M n - δ ^ (j + 1) * (M n - mid) := by
        intro j
        induction j with
        | zero =>
          intro _
          rw [show n + k + 0 = n + k by omega, pow_one, hrec n,
            show n + k - 1 = n + (k - 1) by omega]
          have h1 := hle_M n (k - 1) (by omega)
          have hδ_le : δ ≤ 1 - α := min_le_right _ _
          calc
            α * w (n + (k - 1)) + (1 - α) * w n ≤ α * M n + (1 - α) * mid := by nlinarith
            _ = M n - (1 - α) * (M n - mid) := by ring
            _ ≤ M n - δ * (M n - mid) := by nlinarith
        | succ j ih =>
          intro hj
          have hprev := ih (by omega)
          rw [show n + k + (j + 1) = (n + j + 1) + k by omega, hrec (n + j + 1),
            show n + j + 1 + k - 1 = n + k + j by omega]
          have h2 : w (n + j + 1) ≤ M n := by
            by_cases hj' : j + 1 < k
            · rw [show n + j + 1 = n + (j + 1) by omega]; exact hle_M n (j + 1) hj'
            · rw [show n + j + 1 = n + k + 0 by omega]
              exact (hle_M (n + k) 0 (by omega)).trans (hM_anti (Nat.le_add_right n k))
          have hδ_le : δ ≤ α := min_le_left _ _
          have hpow : δ ^ (j + 1 + 1) = δ * δ ^ (j + 1) := pow_succ' δ (j + 1)
          have hpos : 0 ≤ δ ^ (j + 1) * (M n - mid) :=
            mul_nonneg (pow_nonneg hδ0.le _) (by linarith)
          rw [hpow]
          calc
            α * w (n + k + j) + (1 - α) * w (n + j + 1) ≤
                α * (M n - δ ^ (j + 1) * (M n - mid)) + (1 - α) * M n := by nlinarith
            _ = M n - α * (δ ^ (j + 1) * (M n - mid)) := by ring
            _ ≤ M n - δ * (δ ^ (j + 1) * (M n - mid)) := by nlinarith
            _ = M n - δ * δ ^ (j + 1) * (M n - mid) := by ring
      have hM_le : M (n + k) ≤ M n - δ ^ k * (M n - mid) := by
        rw [Finset.sup'_le_iff]
        intro i hi
        rw [Finset.mem_range] at hi
        have h1 := hup i (by omega)
        have hpow : δ ^ k ≤ δ ^ (i + 1) := pow_le_pow_of_le_one hδ0.le hδ1 (by omega)
        nlinarith
      have hm_ge : m n ≤ m (n + k) := hm_mono (Nat.le_add_right n k)
      have hkey : M n - δ ^ k * (M n - mid) - m n = (1 - δ ^ k / 2) * (M n - m n) := by
        rw [hhalf1]; ring
      linarith
    · push Not at hlow
      have hdn : ∀ j, j ≤ k → m n + δ ^ (j + 1) * (mid - m n) ≤ w (n + k + j) := by
        intro j
        induction j with
        | zero =>
          intro _
          rw [show n + k + 0 = n + k by omega, pow_one, hrec n,
            show n + k - 1 = n + (k - 1) by omega]
          have h1 := hm_le n (k - 1) (by omega)
          have hδ_le : δ ≤ 1 - α := min_le_right _ _
          calc
            m n + δ * (mid - m n) ≤ m n + (1 - α) * (mid - m n) := by nlinarith
            _ = α * m n + (1 - α) * mid := by ring
            _ ≤ α * w (n + (k - 1)) + (1 - α) * w n := by nlinarith
        | succ j ih =>
          intro hj
          have hprev := ih (by omega)
          rw [show n + k + (j + 1) = (n + j + 1) + k by omega, hrec (n + j + 1),
            show n + j + 1 + k - 1 = n + k + j by omega]
          have h2 : m n ≤ w (n + j + 1) := by
            by_cases hj' : j + 1 < k
            · rw [show n + j + 1 = n + (j + 1) by omega]; exact hm_le n (j + 1) hj'
            · rw [show n + j + 1 = n + k + 0 by omega]
              exact (hm_mono (Nat.le_add_right n k)).trans (hm_le (n + k) 0 (by omega))
          have hδ_le : δ ≤ α := min_le_left _ _
          have hpow : δ ^ (j + 1 + 1) = δ * δ ^ (j + 1) := pow_succ' δ (j + 1)
          have hpos : 0 ≤ δ ^ (j + 1) * (mid - m n) :=
            mul_nonneg (pow_nonneg hδ0.le _) (by linarith)
          rw [hpow]
          calc
            m n + δ * δ ^ (j + 1) * (mid - m n) = m n + δ * (δ ^ (j + 1) * (mid - m n)) := by ring
            _ ≤ m n + α * (δ ^ (j + 1) * (mid - m n)) := by nlinarith
            _ = α * (m n + δ ^ (j + 1) * (mid - m n)) + (1 - α) * m n := by ring
            _ ≤ α * w (n + k + j) + (1 - α) * w (n + j + 1) := by nlinarith
      have hm_ge : m n + δ ^ k * (mid - m n) ≤ m (n + k) := by
        rw [Finset.le_inf'_iff]
        intro i hi
        rw [Finset.mem_range] at hi
        have h1 := hdn i (by omega)
        have hpow : δ ^ k ≤ δ ^ (i + 1) := pow_le_pow_of_le_one hδ0.le hδ1 (by omega)
        nlinarith
      have hM_le : M (n + k) ≤ M n := hM_anti (Nat.le_add_right n k)
      have hkey : M n - (m n + δ ^ k * (mid - m n)) = (1 - δ ^ k / 2) * (M n - m n) := by
        rw [hhalf2]; ring
      linarith
  have hbdd_M : BddBelow (Set.range M) := ⟨m 0, by
    rintro _ ⟨n, rfl⟩; exact (hm_mono (Nat.zero_le n)).trans (hm_le_M n)⟩
  have hbdd_m : BddAbove (Set.range m) := ⟨M 0, by
    rintro _ ⟨n, rfl⟩; exact (hm_le_M n).trans (hM_anti (Nat.zero_le n))⟩
  have hM_tend : Tendsto M atTop (𝓝 (⨅ n, M n)) := tendsto_atTop_ciInf hM_anti hbdd_M
  have hm_tend : Tendsto m atTop (𝓝 (⨆ n, m n)) := tendsto_atTop_ciSup hm_mono hbdd_m
  have hdiff_zero : Tendsto (fun n => M n - m n) atTop (𝓝 0) := by
    have hblk : ∀ t : ℕ, M (t * k) - m (t * k) ≤ (1 - δ ^ k / 2) ^ t * (M 0 - m 0) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.succ_mul, pow_succ']
        have h1 := hspread (t * k)
        have h2 : 0 ≤ 1 - δ ^ k / 2 := by
          have : δ ^ k ≤ 1 := pow_le_one₀ hδ0.le hδ1
          linarith
        nlinarith
    have hpow_zero : Tendsto (fun t : ℕ => (1 - δ ^ k / 2) ^ t * (M 0 - m 0)) atTop (𝓝 0) := by
      have hlt1 : 1 - δ ^ k / 2 < 1 := by linarith [pow_pos hδ0 k]
      have hge0 : 0 ≤ 1 - δ ^ k / 2 := by linarith [pow_le_one₀ (n := k) hδ0.le hδ1]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hge0 hlt1).mul_const (M 0 - m 0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hpow_zero.comp (tendsto_atTop_atTop.mpr fun b => ⟨b * k, fun n hn =>
        (Nat.le_div_iff_mul_le (by omega)).mpr hn⟩)) ?_ ?_
    · exact Eventually.of_forall fun n => by linarith [hm_le_M n]
    · refine Eventually.of_forall fun n => ?_
      have hle : (n / k) * k ≤ n := Nat.div_mul_le_self n k
      have h1 : M n - m n ≤ M ((n / k) * k) - m ((n / k) * k) := by
        linarith [hM_anti hle, hm_mono hle]
      exact h1.trans (hblk (n / k))
  have heq : (⨅ n, M n) = (⨆ n, m n) := by
    have hsub := hM_tend.sub hm_tend
    have h0 := tendsto_nhds_unique hsub hdiff_zero
    linarith
  refine ⟨⨆ n, m n, ?_, ?_⟩
  · constructor
    · simpa [m] using le_ciSup hbdd_m 0
    · rw [← heq]
      simpa [M] using ciInf_le hbdd_M 0
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hm_tend (heq ▸ hM_tend)
      (Eventually.of_forall fun n => by simpa using hm_le n 0 (by omega))
      (Eventually.of_forall fun n => by simpa using hle_M n 0 (by omega))

private lemma hofL_iterate_one_ratio_tendsto {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα : 0 < α ∧ α ^ k + α - 1 = 0) (hβ : 0 < β ∧ β ^ k - β ^ (k - 1) - 1 = 0) :
    Tendsto (fun m : ℕ => ((hofL k)^[m + 1] 1 : ℝ) / ((hofL k)^[m] 1 : ℝ)) atTop (𝓝 β) := by
  have hab := alpha_mul_beta_eq_one hk hα hβ
  have hα1 := alpha_lt_one hα
  let w : ℕ → ℝ := fun m => ((hofL k)^[m] 1 : ℝ) / β ^ m
  have hrec : ∀ m, w (m + k) = α * w (m + k - 1) + (1 - α) * w m := by
    intro m
    dsimp only [w]
    have hLrec := (hofL_iterate_basic hk (m + k)).2.2.2.2.1 (Nat.le_add_left k m)
    rw [Nat.add_sub_cancel] at hLrec
    rw [hLrec, Nat.cast_add]
    have hβ_ne : β ≠ 0 := hβ.1.ne'
    have hpow1 : β ^ (m + k) = β * β ^ (m + k - 1) := by
      rw [← pow_succ', show m + k - 1 + 1 = m + k by omega]
    have hpow2 : β ^ (m + k) = β ^ k * β ^ m := by rw [pow_add, mul_comm]
    have hα_eq : α = 1 / β := eq_one_div_of_mul_eq_one_left hab
    have h1mα : 1 - α = 1 / β ^ k := by
      rw [hα_eq]
      have h1 : β ^ (k - 1) * β = β ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
      have h2 : 1 - 1 / β = (β ^ k - β ^ (k - 1)) / β ^ k := by
        field_simp [hβ_ne, (pow_pos hβ.1 k).ne']
        linarith [h1]
      rw [h2]
      congr 1
      linarith [hβ.2]
    rw [add_div, h1mα, hα_eq]
    have ht1 : ((hofL k)^[m + k - 1] 1 : ℝ) / β ^ (m + k) =
        1 / β * (((hofL k)^[m + k - 1] 1 : ℝ) / β ^ (m + k - 1)) := by
      rw [hpow1]; field_simp [hβ_ne, (pow_pos hβ.1 (m + k - 1)).ne']
    have ht2 : ((hofL k)^[m] 1 : ℝ) / β ^ (m + k) =
        1 / β ^ k * (((hofL k)^[m] 1 : ℝ) / β ^ m) := by
      rw [hpow2]; field_simp [(pow_pos hβ.1 k).ne', (pow_pos hβ.1 m).ne']
    rw [ht1, ht2]
  obtain ⟨c, hc_bounds, hw_tend⟩ := convex_recurrence_tendsto hk hα.1 hα1 w hrec
  have hc_pos : 0 < c := by
    have hne : (Finset.range k).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    have hmin_pos : 0 < (Finset.range k).inf' hne w := by
      rw [Finset.lt_inf'_iff]
      intro i _
      dsimp only [w]
      have h1 : 1 ≤ (hofL k)^[i] 1 := ((hofL_iterate_basic hk i).2.2.2.2.2.2.1 1).1
      exact div_pos (by exact_mod_cast h1) (pow_pos hβ.1 i)
    exact lt_of_lt_of_le hmin_pos hc_bounds.1
  have hratio : Tendsto (fun m : ℕ => β * (w (m + 1) / w m)) atTop (𝓝 (β * (c / c))) :=
    tendsto_const_nhds.mul ((hw_tend.comp (tendsto_add_atTop_nat 1)).div hw_tend hc_pos.ne')
  rw [div_self hc_pos.ne', mul_one] at hratio
  refine hratio.congr fun m => ?_
  dsimp only [w]
  have h1 : 1 ≤ (hofL k)^[m] 1 := ((hofL_iterate_basic hk m).2.2.2.2.2.2.1 1).1
  have hpos : (0 : ℝ) < ((hofL k)^[m] 1 : ℝ) := by exact_mod_cast h1
  rw [pow_succ']
  field_simp [hβ.1.ne', (pow_pos hβ.1 m).ne', hpos.ne']

private lemma hofL_greedy_split {k : ℕ} (hk : 1 ≤ k) {n j : ℕ}
    (hle : (hofL k)^[j] 1 ≤ n) (hlt : n < (hofL k)^[j + 1] 1) :
    hofL k n = (hofL k)^[j + 1] 1 + hofL k (n - (hofL k)^[j] 1) := by
  have hLlen (r : ℕ) : (hofL k)^[r] 1 = ((hofTauList k)^[r] [k]).length := by
    rw [(hofL_iterate_basic hk r).1 1]
    have h1 : hofPrefix k 1 = [k] := by
      simp [hofPrefix_eq_map, hofWord, hofGrow, hofGrowAux]
    rw [h1]
  by_cases hjk : j < k
  · have h1 := (hofL_iterate_basic hk j).2.2.2.1 (by omega)
    have h2 := (hofL_iterate_basic hk (j + 1)).2.2.2.1 (by omega)
    have hnj : n = (hofL k)^[j] 1 := by omega
    have hL0 : hofL k 0 = 0 := by
      simpa only [Function.iterate_one] using (hofL_iterate_basic hk 1).2.1
    rw [hnj, Nat.sub_self, hL0, Nat.add_zero]
    rw [← Function.iterate_succ_apply' (hofL k) j 1]
  · have hsplit := (hofTauList_iterate_self hk (j + 1)).2 (by omega)
    rw [show j + 1 - 1 = j by omega] at hsplit
    have hpref_n : hofPrefix k n = (hofTauList k)^[j] [k] ++ hofPrefix k (n - (hofL k)^[j] 1) := by
      have hsub1 : hofPrefix k n = ((hofTauList k)^[j + 1] [k]).take n := by
        apply List.ext_getElem
        · rw [hofCount_one_succ_le.prefix_length,
            List.length_take_of_le (by rw [← hLlen (j + 1)]; omega)]
        · intro t ht1 ht2
          have ht' : t < n := by rwa [hofCount_one_succ_le.prefix_length] at ht1
          simp only [hofPrefix_eq_map, List.getElem_map, List.getElem_range, List.getElem_take]
          exact hofWord_eq_getElem k t (j + 1) (by rw [← hLlen (j + 1)]; omega)
      have hsub2 : hofPrefix k (n - (hofL k)^[j] 1) =
          ((hofTauList k)^[j + 1 - k] [k]).take (n - (hofL k)^[j] 1) := by
        have hlen_rem : n - (hofL k)^[j] 1 ≤ ((hofTauList k)^[j + 1 - k] [k]).length := by
          have hlen := congrArg List.length hsplit
          rw [List.length_append, ← hLlen (j + 1), ← hLlen j] at hlen
          omega
        apply List.ext_getElem
        · rw [hofCount_one_succ_le.prefix_length, List.length_take_of_le hlen_rem]
        · intro t ht1 ht2
          have ht' : t < n - (hofL k)^[j] 1 := by rwa [hofCount_one_succ_le.prefix_length] at ht1
          simp only [hofPrefix_eq_map, List.getElem_map, List.getElem_range, List.getElem_take]
          exact hofWord_eq_getElem k t (j + 1 - k) (by omega)
      rw [hsub1, hsplit, List.take_append,
        List.take_of_length_le (by rw [← hLlen j]; exact hle), ← hLlen j, hsub2]
    have hL_def (m : ℕ) : hofL k m = (hofTauList k (hofPrefix k m)).length := rfl
    rw [hL_def n, hL_def (n - (hofL k)^[j] 1), hpref_n]
    have happ : hofTauList k ((hofTauList k)^[j] [k] ++ hofPrefix k (n - (hofL k)^[j] 1)) =
        hofTauList k ((hofTauList k)^[j] [k]) ++ hofTauList k (hofPrefix k (n - (hofL k)^[j] 1)) :=
      List.flatMap_append
    rw [happ, List.length_append]
    have h1 : (hofTauList k ((hofTauList k)^[j] [k])).length = (hofL k)^[j + 1] 1 := by
      rw [hLlen (j + 1), Function.iterate_succ_apply']
    exact congrArg (· + _) h1

private lemma hofL_div_tendsto {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα : 0 < α ∧ α ^ k + α - 1 = 0) (hβ : 0 < β ∧ β ^ k - β ^ (k - 1) - 1 = 0) :
    Tendsto (fun n : ℕ => (hofL k n : ℝ) / n) atTop (𝓝 β) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hrat := hofL_iterate_one_ratio_tendsto hk hα hβ
  rw [Metric.tendsto_atTop] at hrat
  obtain ⟨J, hJ⟩ := hrat (ε / 2) (by positivity)
  set U : ℕ := (hofL k)^[J] 1
  set C : ℝ := ((hofL k)^[J + 1] 1 : ℝ) + β * U
  have hbound : ∀ n : ℕ, |(hofL k n : ℝ) - β * n| ≤ C + (ε / 2) * n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n < U
      · have hLle : hofL k n ≤ (hofL k)^[J + 1] 1 := by
          have hmono := (hofL_iterate_basic hk 1).2.2.2.2.2.1.monotone
          have h1 : hofL k n ≤ hofL k ((hofL k)^[J] 1) := by
            simpa only [Function.iterate_one] using hmono hn.le
          rwa [← Function.iterate_succ_apply' (hofL k) J 1] at h1
        have h1 : (hofL k n : ℝ) ≤ ((hofL k)^[J + 1] 1 : ℝ) := by exact_mod_cast hLle
        have h2 : β * (n : ℝ) ≤ β * U :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hn.le) hβ.1.le
        have h3 : (0 : ℝ) ≤ (hofL k n : ℝ) := Nat.cast_nonneg _
        have h4 : (0 : ℝ) ≤ β * (n : ℝ) := mul_nonneg hβ.1.le (Nat.cast_nonneg _)
        have h5 : (0 : ℝ) ≤ (ε / 2) * (n : ℝ) := mul_nonneg (by positivity) (Nat.cast_nonneg _)
        rw [abs_le]
        constructor <;> linarith
      · push Not at hn
        have hstrict := (hofL_iterate_basic hk 1).2.2.2.2.2.2.2 1 le_rfl
        have hex : ∃ j, n < (hofL k)^[j] 1 :=
          ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (hstrict.id_le (n + 1))⟩
        let j1 := Nat.find hex
        have hj1_lt : n < (hofL k)^[j1] 1 := Nat.find_spec hex
        have hj1_pos : 1 ≤ j1 := by
          by_contra! h0
          have hj0 : j1 = 0 := by omega
          rw [hj0, Function.iterate_zero_apply] at hj1_lt
          have hU1 : 1 ≤ U := ((hofL_iterate_basic hk J).2.2.2.2.2.2.1 1).1
          omega
        let j := j1 - 1
        have hj_le : (hofL k)^[j] 1 ≤ n :=
          le_of_not_gt (Nat.find_min hex (by omega : j < j1))
        have hj_lt : n < (hofL k)^[j + 1] 1 := by rwa [show j + 1 = j1 by omega]
        have hjJ : J ≤ j := by
          by_contra! hlt'
          have h1 : (hofL k)^[j + 1] 1 ≤ U := hstrict.monotone hlt'
          omega
        have hsplit := hofL_greedy_split hk hj_le hj_lt
        have huj_pos : 1 ≤ (hofL k)^[j] 1 := ((hofL_iterate_basic hk j).2.2.2.2.2.2.1 1).1
        have hrem_lt : n - (hofL k)^[j] 1 < n := by omega
        have hih := ih (n - (hofL k)^[j] 1) hrem_lt
        have hstep_err : |((hofL k)^[j + 1] 1 : ℝ) - β * ((hofL k)^[j] 1 : ℝ)| ≤
            (ε / 2) * ((hofL k)^[j] 1 : ℝ) := by
          have hd := hJ j hjJ
          rw [Real.dist_eq] at hd
          have hu_pos : (0 : ℝ) < ((hofL k)^[j] 1 : ℝ) := by exact_mod_cast huj_pos
          have heq : |((hofL k)^[j + 1] 1 : ℝ) - β * ((hofL k)^[j] 1 : ℝ)| =
              |((hofL k)^[j + 1] 1 : ℝ) / ((hofL k)^[j] 1 : ℝ) - β| * ((hofL k)^[j] 1 : ℝ) := by
            rw [show ((hofL k)^[j + 1] 1 : ℝ) - β * ((hofL k)^[j] 1 : ℝ) =
                (((hofL k)^[j + 1] 1 : ℝ) / ((hofL k)^[j] 1 : ℝ) - β) * ((hofL k)^[j] 1 : ℝ) by
              field_simp [hu_pos.ne'], abs_mul, abs_of_pos hu_pos]
          rw [heq]
          exact mul_le_mul_of_nonneg_right hd.le hu_pos.le
        have hcast_sub : ((n - (hofL k)^[j] 1 : ℕ) : ℝ) = (n : ℝ) - ((hofL k)^[j] 1 : ℝ) :=
          Nat.cast_sub hj_le
        have hdecomp : (hofL k n : ℝ) - β * n =
            (((hofL k)^[j + 1] 1 : ℝ) - β * ((hofL k)^[j] 1 : ℝ)) +
            ((hofL k (n - (hofL k)^[j] 1) : ℝ) - β * ((n - (hofL k)^[j] 1 : ℕ) : ℝ)) := by
          rw [hsplit, Nat.cast_add, hcast_sub]
          ring
        rw [hdecomp]
        calc
          _ ≤ |((hofL k)^[j + 1] 1 : ℝ) - β * ((hofL k)^[j] 1 : ℝ)| +
              |(hofL k (n - (hofL k)^[j] 1) : ℝ) - β * ((n - (hofL k)^[j] 1 : ℕ) : ℝ)| :=
            abs_add_le _ _
          _ ≤ (ε / 2) * ((hofL k)^[j] 1 : ℝ) + (C + (ε / 2) * ((n - (hofL k)^[j] 1 : ℕ) : ℝ)) :=
            add_le_add hstep_err hih
          _ = C + (ε / 2) * n := by rw [hcast_sub]; ring
  refine ⟨Nat.ceil (2 * C / ε) + 1, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Real.dist_eq]
  have h1 : |(hofL k n : ℝ) / n - β| = |(hofL k n : ℝ) - β * n| / n := by
    rw [show (hofL k n : ℝ) / n - β = ((hofL k n : ℝ) - β * n) / n by field_simp [hn_pos.ne'],
      abs_div, abs_of_pos hn_pos]
  rw [h1, div_lt_iff₀ hn_pos]
  have hC_lt : C < (ε / 2) * n := by
    have hceil : 2 * C / ε < n := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hn)
    have hmul := (div_lt_iff₀ hε).mp hceil
    linarith
  linarith [hbound n]

private lemma hofstadterF_div_tendsto {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα : 0 < α ∧ α ^ k + α - 1 = 0) (hβ : 0 < β ∧ β ^ k - β ^ (k - 1) - 1 = 0) :
    Tendsto (fun n : ℕ => (hofstadterF k n : ℝ) / n) atTop (𝓝 α) := by
  have hab := alpha_mul_beta_eq_one hk hα hβ
  have hL_tend := hofL_div_tendsto hk hα hβ
  have hF_inf : Tendsto (hofstadterF k) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨hofL k b, fun n hn => ?_⟩
    have hmono := (hofstadterF_iterate_basic (j := 1) le_rfl hk).2.2.2.2.2.2.1
    have hinv := (hofstadterF_hofL_galoisInsertion hk 1).2 b
    simp only [Function.iterate_one] at hmono hinv
    exact hinv ▸ hmono hn
  have hL_comp : Tendsto (fun n : ℕ => (hofL k (hofstadterF k n) : ℝ) / (hofstadterF k n : ℝ))
      atTop (𝓝 β) := hL_tend.comp hF_inf
  have hL_pred : Tendsto (fun n : ℕ => (hofL k (hofstadterF k n - 1) : ℝ) / (hofstadterF k n : ℝ))
      atTop (𝓝 β) := by
    have h1 : Tendsto (fun m : ℕ => (hofL k (m - 1) : ℝ) / (m : ℝ)) atTop (𝓝 β) := by
      have hshift : Tendsto (fun m : ℕ => (hofL k (m - 1) : ℝ) / ((m - 1 : ℕ) : ℝ)) atTop (𝓝 β) :=
        hL_tend.comp (f := fun m : ℕ => m - 1)
          (tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun m hm => by omega⟩)
      have hrat : Tendsto (fun m : ℕ => ((m - 1 : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
        have hsub : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / (m : ℝ)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [sub_zero] at hsub
        refine hsub.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
        rw [Nat.cast_sub hm, Nat.cast_one]
        field_simp [hmpos.ne']
      have hmul := hshift.mul hrat
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with m hm
      have hm1 : ((m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m - 1 ≠ 0 by omega)
      field_simp [hm1]
    exact h1.comp hF_inf
  have hinv_tend : Tendsto (fun n : ℕ => (n : ℝ) / (hofstadterF k n : ℝ)) atTop (𝓝 β) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_pred hL_comp ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hbr := (hofstadterF_iterate_preimage_eq_Ioc hk 1).2 n hn
      simp only [Function.iterate_one] at hbr
      exact div_le_div_of_nonneg_right (by exact_mod_cast hbr.1.le) (Nat.cast_nonneg _)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hbr := (hofstadterF_iterate_preimage_eq_Ioc hk 1).2 n hn
      simp only [Function.iterate_one] at hbr
      exact div_le_div_of_nonneg_right (by exact_mod_cast hbr.2) (Nat.cast_nonneg _)
  have hrec := (tendsto_const_nhds (x := (1 : ℝ))).div hinv_tend hβ.1.ne'
  rw [show (1 : ℝ) / β = α from (eq_one_div_of_mul_eq_one_left hab).symm] at hrec
  refine hrec.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hFpos : (0 : ℝ) < (hofstadterF k n : ℝ) := by
    have := (hofstadterF_iterate_basic (j := 1) le_rfl hk).2.2.1 n hn
    simp only [Function.iterate_one] at this
    exact_mod_cast this
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp only [Pi.div_apply]
  field_simp [hFpos.ne', hnpos.ne']

private lemma iterate_div_tendsto {f : ℕ → ℕ} {r : ℝ}
    (hf : Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 r))
    (hinf : Tendsto f atTop atTop) (j : ℕ) :
    Tendsto (fun n : ℕ => (f^[j] n : ℝ) / n) atTop (𝓝 (r ^ j)) := by
  induction j with
  | zero =>
    rw [pow_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    simp [Function.iterate_zero_apply, div_self hnpos.ne']
  | succ j ih =>
    have hinf_j : Tendsto f^[j] atTop atTop := by
      clear ih
      induction j with
      | zero => exact tendsto_id
      | succ j ihj => rw [Function.iterate_succ']; exact hinf.comp ihj
    have hprod := (hf.comp hinf_j).mul ih
    rw [← pow_succ'] at hprod
    refine hprod.congr' ?_
    filter_upwards [hinf_j.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hfj hn
    have hfj_pos : (0 : ℝ) < (f^[j] n : ℝ) := by exact_mod_cast hfj
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Function.iterate_succ_apply']
    dsimp only [Function.comp_apply]
    field_simp [hfj_pos.ne', hn_pos.ne']

end Helpers

/-! ### Theorem 2: Limits of Hofstadter iterates and letter frequencies -/

/-- **Limits of Hofstadter iterates and letter frequencies.** Let $k \ge 1$ and $j \ge 0$, let
$\alpha > 0$ satisfy $\alpha^k + \alpha - 1 = 0$ and let $\beta > 0$ satisfy
$\beta^k - \beta^{k-1} - 1 = 0$. Write $f^j$ for the $j$-fold iterate of a function $f$ and let
$F_k$ be the generalized Hofstadter function. Let $\tau_k$ be the substitution on letters with
$\tau_k(k) = k\,1$ and $\tau_k(i) = i + 1$ for $1 \le i < k$, let $x_k$ be the infinite word fixed
by $\tau_k$ that is the limit of the words $\tau_k^m(k)$, write $x_k[m]$ for its letter at index
$m$ (counting from $0$) and $x_k[0:n)$ for its prefix of length $n$, let
$L_k(n) = |\tau_k(x_k[0:n))|$, and for a letter $i$ let $C_k^{(=i)}(n)$ be the number of indices
$m < n$ with $x_k[m] = i$. Then, as $n \to \infty$: $F_k^j(n)/n \to \alpha^j$;
$L_k^j(n)/n \to \beta^j$; $C_k^{(=i)}(n)/n \to \alpha^{k+i-1}$ for every $i$ with $1 \le i < k$;
and $C_k^{(=k)}(n)/n \to \alpha^{k-1}$. Moreover $\alpha^{k-1} = \beta - 1$.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Theorem 14 (`jis-2026-26.3.3-thm-14`). -/
public theorem hofstadter_limits {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {α β : ℝ}
    (hα : 0 < α ∧ α ^ k + α - 1 = 0) (hβ : 0 < β ∧ β ^ k - β ^ (k - 1) - 1 = 0) :
    Tendsto (fun n : ℕ => ((hofstadterF k)^[j] n : ℝ) / n) atTop (𝓝 (α ^ j)) ∧
      Tendsto (fun n : ℕ => ((hofL k)^[j] n : ℝ) / n) atTop (𝓝 (β ^ j)) ∧
      (∀ i, 1 ≤ i → i < k →
        Tendsto (fun n : ℕ => (hofCount k (· = i) n : ℝ) / n) atTop (𝓝 (α ^ (k + i - 1)))) ∧
      Tendsto (fun n : ℕ => (hofCount k (· = k) n : ℝ) / n) atTop (𝓝 (α ^ (k - 1))) ∧
      α ^ (k - 1) = β - 1 := by
  have hF_inf : Tendsto (hofstadterF k) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨hofL k b, fun n hn => ?_⟩
    have hmono := (hofstadterF_iterate_basic (j := 1) le_rfl hk).2.2.2.2.2.2.1
    have hinv := (hofstadterF_hofL_galoisInsertion hk 1).2 b
    simp only [Function.iterate_one] at hmono hinv
    exact hinv ▸ hmono hn
  have hL_inf : Tendsto (hofL k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn =>
      hn.trans ((hofL_iterate_basic hk 1).2.2.2.2.2.2.1 n).1⟩
  have hF_all : ∀ r, Tendsto (fun n : ℕ => ((hofstadterF k)^[r] n : ℝ) / n) atTop (𝓝 (α ^ r)) :=
    iterate_div_tendsto (hofstadterF_div_tendsto hk hα hβ) hF_inf
  have hL_all : ∀ r, Tendsto (fun n : ℕ => ((hofL k)^[r] n : ℝ) / n) atTop (𝓝 (β ^ r)) :=
    iterate_div_tendsto (hofL_div_tendsto hk hα hβ) hL_inf
  refine ⟨hF_all j, hL_all j, ?_, ?_, alpha_pow_pred_eq_beta_sub_one hk hα hβ⟩
  · intro i hi1 hik
    have hshift : Tendsto (fun n : ℕ => ((hofstadterF k)^[k + i - 1] (n - i) : ℝ) /
        ((n - i : ℕ) : ℝ)) atTop (𝓝 (α ^ (k + i - 1))) :=
      (hF_all (k + i - 1)).comp (tendsto_atTop_atTop.mpr fun b => ⟨b + i, fun n hn => by omega⟩)
    have hrat : Tendsto (fun n : ℕ => ((n - i : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - (i : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop (i + 1)] with n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      rw [Nat.cast_sub (by omega)]
      field_simp [hnpos.ne']
    have hmul := hshift.mul hrat
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (i + 1)] with n hn
    have hni_ne : ((n - i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - i ≠ 0 by omega)
    have hcnt := (hofstadterF_iterate_eq_hofCount hk (n - i)).2.2 i hi1 hik
    rw [Nat.sub_add_cancel (by omega)] at hcnt
    rw [hcnt]
    field_simp [hni_ne]
  · refine (hF_all (k - 1)).congr fun n => ?_
    rw [(hofstadterF_iterate_eq_hofCount hk n).1]

/-! ### Theorem 3: Eventual order of iterates of consecutive Hofstadter functions -/

/-- **Eventual order of iterates of consecutive Hofstadter functions.** Let $k \ge 1$, let $F_k$ be
the generalized Hofstadter function, write $F_k^i$ for its $i$-fold iterate, let $\alpha > 0$ be
a root of $X^k + X - 1$, and let $\alpha' > 0$ be a root of $X^{k+1} + X - 1$. Then for all
sufficiently large $n$, $F_k(n) < F_{k+1}(n)$, $F_{k+1}^{k+1}(n) < F_k^k(n)$ and
$F_{k+1}^{k+2}(n) < F_k^{k+1}(n)$. Moreover, for every $j \ge 0$: if $j/(j+1) \le \alpha$ or
$j^2 \le k$, then $F_{k+1}^{k+j+1}(n) < F_k^{k+j}(n)$ for all sufficiently large $n$; and if
$\alpha' \le j/(j+1)$ or $k < j$, then $F_k^{k+j}(n) < F_{k+1}^{k+j+1}(n)$ for all sufficiently
large $n$.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Corollary 17 (`jis-2026-26.3.3-cor-17`). -/
public theorem hofstadterF_iterate_eventual_order_succ {k : ℕ} (hk : 1 ≤ k) {α α' : ℝ}
    (hα : 0 < α ∧ α ^ k + α - 1 = 0) (hα' : 0 < α' ∧ α' ^ (k + 1) + α' - 1 = 0) :
    (∀ᶠ n in atTop, hofstadterF k n < hofstadterF (k + 1) n) ∧
      (∀ᶠ n in atTop, (hofstadterF (k + 1))^[k + 1] n < (hofstadterF k)^[k] n) ∧
      (∀ᶠ n in atTop, (hofstadterF (k + 1))^[k + 2] n < (hofstadterF k)^[k + 1] n) ∧
      (∀ j : ℕ, ((j : ℝ) / (j + 1) ≤ α ∨ j ^ 2 ≤ k) →
        ∀ᶠ n in atTop, (hofstadterF (k + 1))^[k + j + 1] n < (hofstadterF k)^[k + j] n) ∧
      (∀ j : ℕ, (α' ≤ (j : ℝ) / (j + 1) ∨ k < j) →
        ∀ᶠ n in atTop, (hofstadterF k)^[k + j] n < (hofstadterF (k + 1))^[k + j + 1] n) := by
  have hk1 : 1 ≤ k + 1 := by omega
  have hα_lt1 := alpha_lt_one hα
  have hlt_α : α < α' := by
    have hpow : α ^ (k + 1) < α ^ k := by rw [pow_succ]; nlinarith [pow_pos hα.1 k]
    by_contra! hge
    have hpow2 : α' ^ (k + 1) ≤ α ^ (k + 1) := pow_le_pow_left₀ hα'.1.le hge (k + 1)
    linarith [hα.2, hα'.2]
  have hαk : α ^ k = 1 - α := by linarith [hα.2]
  have hα'k1 : α' ^ (k + 1) = 1 - α' := by linarith [hα'.2]
  -- `g(t) = (1 - t) * t^j` is strictly decreasing on `[α, α']` when `j/(j+1) ≤ α`,
  -- and strictly increasing on `[α, α']` when `α' ≤ j/(j+1)`.
  have hpow_lt_of_le_α : ∀ j : ℕ, (j : ℝ) / (j + 1) ≤ α → α' ^ (k + j + 1) < α ^ (k + j) := by
    intro j hj
    rw [show k + j + 1 = (k + 1) + j by omega, pow_add α' (k + 1) j, pow_add α k j, hαk, hα'k1]
    rcases j with _ | j
    · simp only [pow_zero, mul_one]; linarith
    · set A : ℝ := ∑ r ∈ Finset.range (j + 1), α' ^ r * α ^ (j - r)
      have hgeom : A * (α' - α) = α' ^ (j + 1) - α ^ (j + 1) := by
        simpa [A] using geom_sum₂_mul α' α (j + 1)
      have hA_le : A ≤ ((j + 1 : ℕ) : ℝ) * α' ^ j := by
        calc
          A ≤ ∑ _r ∈ Finset.range (j + 1), α' ^ j := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr' : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            calc
              α' ^ r * α ^ (j - r) ≤ α' ^ r * α' ^ (j - r) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα.1.le hlt_α.le _)
                  (pow_nonneg hα'.1.le r)
              _ = α' ^ j := by rw [← pow_add, Nat.add_sub_of_le hr']
          _ = ((j + 1 : ℕ) : ℝ) * α' ^ j := by simp
      have hmul : ((j + 1 : ℕ) : ℝ) ≤ α * (((j + 1 : ℕ) : ℝ) + 1) :=
        (div_le_iff₀ (by positivity)).mp hj
      have h1sub : 0 ≤ 1 - α := by linarith [pow_pos hα.1 k]
      have hltA : (1 - α) * A < α' ^ (j + 1) := by
        have h1 : (1 - α) * A ≤ (1 - α) * (((j + 1 : ℕ) : ℝ) * α' ^ j) :=
          mul_le_mul_of_nonneg_left hA_le h1sub
        have h2 : (1 - α) * ((j + 1 : ℕ) : ℝ) ≤ α := by linarith
        have h3 : (1 - α) * (((j + 1 : ℕ) : ℝ) * α' ^ j) ≤ α * α' ^ j := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hα'.1.le j)
        have h4 : α * α' ^ j < α' ^ (j + 1) := by
          rw [pow_succ']
          exact mul_lt_mul_of_pos_right hlt_α (pow_pos hα'.1 j)
        linarith
      have hmul_lt : (1 - α) * (A * (α' - α)) < α' ^ (j + 1) * (α' - α) := by
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_right hltA (by linarith)
      rw [hgeom] at hmul_lt
      nlinarith [pow_succ α' (j + 1)]
  have hpow_gt_of_α'_le : ∀ j : ℕ, α' ≤ (j : ℝ) / (j + 1) → α ^ (k + j) < α' ^ (k + j + 1) := by
    intro j hj
    rw [show k + j + 1 = (k + 1) + j by omega, pow_add α' (k + 1) j, pow_add α k j, hαk, hα'k1]
    rcases j with _ | j
    · simp only [Nat.cast_zero, zero_div] at hj; linarith [hα'.1]
    · set A : ℝ := ∑ r ∈ Finset.range (j + 1), α' ^ r * α ^ (j - r)
      have hgeom : A * (α' - α) = α' ^ (j + 1) - α ^ (j + 1) := by
        simpa [A] using geom_sum₂_mul α' α (j + 1)
      have hA_ge : ((j + 1 : ℕ) : ℝ) * α ^ j ≤ A := by
        calc
          ((j + 1 : ℕ) : ℝ) * α ^ j = ∑ _r ∈ Finset.range (j + 1), α ^ j := by simp
          _ ≤ A := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr' : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            calc
              α ^ j = α ^ r * α ^ (j - r) := by rw [← pow_add, Nat.add_sub_of_le hr']
              _ ≤ α' ^ r * α ^ (j - r) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα.1.le hlt_α.le _)
                  (pow_nonneg hα.1.le (j - r))
      have hmul : α' * (((j + 1 : ℕ) : ℝ) + 1) ≤ ((j + 1 : ℕ) : ℝ) :=
        (le_div_iff₀ (by positivity)).mp hj
      have h1sub : 0 ≤ 1 - α' := by linarith [pow_pos hα'.1 (k + 1)]
      have hltA : α ^ (j + 1) < (1 - α') * A := by
        have h1 : (1 - α') * (((j + 1 : ℕ) : ℝ) * α ^ j) ≤ (1 - α') * A :=
          mul_le_mul_of_nonneg_left hA_ge h1sub
        have h2 : α' ≤ (1 - α') * ((j + 1 : ℕ) : ℝ) := by linarith
        have h3 : α' * α ^ j ≤ (1 - α') * (((j + 1 : ℕ) : ℝ) * α ^ j) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hα.1.le j)
        have h4 : α ^ (j + 1) < α' * α ^ j := by
          rw [pow_succ']
          exact mul_lt_mul_of_pos_right hlt_α (pow_pos hα.1 j)
        linarith
      have hmul_lt : α ^ (j + 1) * (α' - α) < (1 - α') * (A * (α' - α)) := by
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_right hltA (by linarith)
      rw [hgeom] at hmul_lt
      nlinarith [pow_succ α (j + 1)]
  -- Root bounds `1 / (1 + 1 / √m) ≤ a ≤ 1 / (1 + 1 / m)` via
  -- `hofstadter_roots_monotone_asymptotics`.
  have hroot_bounds (m : ℕ) (hm : 1 ≤ m) (a : ℝ) (ha : 0 < a ∧ a ^ m + a - 1 = 0) :
      1 / (1 + 1 / Real.sqrt m) ≤ a ∧ a ≤ 1 / (1 + 1 / (m : ℝ)) := by
    have hα_ex : ∀ r : ℕ, 1 ≤ r → ∃ x : ℝ, 0 < x ∧ x ^ r + x - 1 = 0 := by
      intro r hr
      have hcont : ContinuousOn (fun x : ℝ => x ^ r + x - 1) (Set.Icc 0 1) :=
        ((continuous_pow r).add continuous_id |>.sub continuous_const).continuousOn
      have h0 : (0 : ℝ) ^ r + 0 - 1 ≤ 0 := by rw [zero_pow (by omega)]; norm_num
      have h1 : 0 ≤ (1 : ℝ) ^ r + 1 - 1 := by norm_num
      obtain ⟨x, hxmem, hxeq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont ⟨h0, h1⟩
      refine ⟨x, ?_, hxeq⟩
      rcases eq_or_lt_of_le hxmem.1 with h0eq | hpos
      · rw [← h0eq] at hxeq
        dsimp only at hxeq
        rw [zero_pow (by omega)] at hxeq
        norm_num at hxeq
      · exact hpos
    choose αf hαf using hα_ex
    let αseq : ℕ → ℝ := fun r => if hr : 1 ≤ r then if r = m then a else αf r hr else 1
    let βseq : ℕ → ℝ := fun r => 1 / αseq r
    have hαseq : ∀ r, 1 ≤ r → 0 < αseq r ∧ αseq r ^ r + αseq r - 1 = 0 := by
      intro r hr
      simp only [αseq, dite_eq_left hr]
      split_ifs with hrm
      · subst hrm; exact ha
      · exact hαf r hr
    have hβseq : ∀ r, 1 ≤ r → 0 < βseq r ∧ βseq r ^ r - βseq r ^ (r - 1) - 1 = 0 := by
      intro r hr
      have h := hαseq r hr
      refine ⟨one_div_pos.mpr h.1, ?_⟩
      have h1 : αseq r ^ (r - 1) * αseq r = αseq r ^ r := by
        rw [← pow_succ, Nat.sub_add_cancel hr]
      have hnum : 1 - αseq r - αseq r ^ r = 0 := by linarith [h.2]
      have heq : βseq r ^ r - βseq r ^ (r - 1) - 1 = (1 - αseq r - αseq r ^ r) / αseq r ^ r := by
        simp only [βseq, one_div, inv_pow]
        field_simp [h.1.ne', (pow_pos h.1 r).ne', (pow_pos h.1 (r - 1)).ne']
        nlinarith [h1]
      rw [heq, hnum, zero_div]
    have hbd := (hofstadter_roots_monotone_asymptotics αseq βseq hαseq hβseq).2.2.1 m hm
    have hβm : βseq m = 1 / a := by simp [βseq, αseq, dite_eq_left hm]
    rw [hβm] at hbd
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    have hsqpos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmpos
    constructor
    · rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hbd.2.1 ha.1.le
      rwa [mul_one_div_cancel ha.1.ne'] at this
    · rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hbd.1 ha.1.le
      rwa [mul_one_div_cancel ha.1.ne'] at this
  have h1 : ∀ᶠ n in atTop, hofstadterF k n < hofstadterF (k + 1) n := by
    simpa only [Function.iterate_one] using
      hofstadterF_iterate_eventually_lt_of_root_pow_lt hk hk1 1 1 hα hα' (by simpa using hlt_α)
  have h4 : ∀ j : ℕ, ((j : ℝ) / (j + 1) ≤ α ∨ j ^ 2 ≤ k) →
      ∀ᶠ n in atTop, (hofstadterF (k + 1))^[k + j + 1] n < (hofstadterF k)^[k + j] n := by
    intro j hj
    have hjα : (j : ℝ) / (j + 1) ≤ α := by
      rcases hj with h | h
      · exact h
      · have hsq : (j : ℝ) ≤ Real.sqrt k := by
          rw [Real.le_sqrt (Nat.cast_nonneg j) (Nat.cast_nonneg k)]
          exact_mod_cast h
        have hlo := (hroot_bounds k hk α hα).1
        refine le_trans ?_ hlo
        have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
        have hsqpos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hkpos
        have hj1pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hdenpos : 0 < 1 + 1 / Real.sqrt k := by positivity
        rw [div_le_div_iff₀ hj1pos hdenpos]
        have : 1 + 1 / Real.sqrt k = (Real.sqrt k + 1) / Real.sqrt k := by
          field_simp [hsqpos.ne']
        rw [this, mul_div_assoc', div_le_iff₀ hsqpos]
        nlinarith
    exact hofstadterF_iterate_eventually_lt_of_root_pow_lt hk1 hk (k + j + 1) (k + j) hα' hα
      (hpow_lt_of_le_α j hjα)
  have h5 : ∀ j : ℕ, (α' ≤ (j : ℝ) / (j + 1) ∨ k < j) →
      ∀ᶠ n in atTop, (hofstadterF k)^[k + j] n < (hofstadterF (k + 1))^[k + j + 1] n := by
    intro j hj
    have hα'j : α' ≤ (j : ℝ) / (j + 1) := by
      rcases hj with h | h
      · exact h
      · have hge : (k + 1 : ℝ) ≤ j := by exact_mod_cast h
        have hhi := (hroot_bounds (k + 1) hk1 α' hα').2
        refine hhi.trans ?_
        have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hk1
        have hj1pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hdenpos : 0 < 1 + 1 / ((k + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff₀ hdenpos hj1pos]
        have : (1 : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℝ) + 1) / (k + 1 : ℝ) := by
          push_cast; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
        rw [this, mul_div_assoc', le_div_iff₀ (show (0 : ℝ) < k + 1 by positivity)]
        nlinarith
    exact hofstadterF_iterate_eventually_lt_of_root_pow_lt hk hk1 (k + j) (k + j + 1) hα hα'
      (hpow_gt_of_α'_le j hα'j)
  refine ⟨h1, ?_, ?_, h4, h5⟩
  · simpa using h4 0 (Or.inr (by omega))
  · simpa [Nat.add_assoc] using h4 1 (Or.inr (by omega))

/-! ### Theorem 4: Single-antecedent count -/

open Classical in
/-- **Values with exactly one preimage under a Hofstadter function.** Let $k \ge 1$, let
$\alpha > 0$ satisfy $\alpha^k + \alpha - 1 = 0$ and let $\beta > 0$ satisfy
$\beta^k - \beta^{k-1} - 1 = 0$. Write $f^j$ for the $j$-fold iterate of a function $f$ and let
$F_k$ be the generalized Hofstadter function. Let $\tau_k$ be the substitution on letters with
$\tau_k(k) = k\,1$ and $\tau_k(i) = i + 1$ for $1 \le i < k$, let $x_k$ be the infinite word fixed
by $\tau_k$ that is the limit of the words $\tau_k^m(k)$, write $x_k[0:n)$ for its prefix of
length $n$ and let $L_k(n) = |\tau_k(x_k[0:n))|$. Let $U_k(n)$ be the number of $j$ with
$0 \le j < n$ for which exactly one natural number $m$ satisfies $F_k(m) = j$. Then for every
$n \ge 1$, $U_k(n) = 2n - 1 - L_k(n - 1)$ and $U_k(n) = n - F_k^{k-1}(n - 1)$. Moreover
$U_k(n)/n \to 1 - \alpha^{k-1}$ as $n \to \infty$, and $1 - \alpha^{k-1} = 2 - \beta$.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Proposition 18 (`jis-2026-26.3.3-prop-18`). -/
public theorem hofstadter_single_antecedent_count {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα : 0 < α ∧ α ^ k + α - 1 = 0) (hβ : 0 < β ∧ β ^ k - β ^ (k - 1) - 1 = 0) :
    (∀ n, 0 < n →
      ((Finset.range n).filter fun j => Nat.card {m // hofstadterF k m = j} = 1).card =
          2 * n - 1 - hofL k (n - 1) ∧
        ((Finset.range n).filter fun j => Nat.card {m // hofstadterF k m = j} = 1).card =
          n - (hofstadterF k)^[k - 1] (n - 1)) ∧
      Tendsto (fun n : ℕ =>
          (((Finset.range n).filter fun j => Nat.card {m // hofstadterF k m = j} = 1).card : ℝ) /
            n) atTop (𝓝 (1 - α ^ (k - 1))) ∧
      1 - α ^ (k - 1) = 2 - β := by
  have hcard0 : Nat.card {m // hofstadterF k m = 0} = 1 := by
    have hsub : {m // hofstadterF k m = 0} ≃ ({0} : Set ℕ) :=
      { toFun := fun ⟨m, hm⟩ => ⟨m, by
          by_contra hne
          have hpos := (hofstadterF_iterate_basic (j := 1) le_rfl hk).2.2.1 m
            (Nat.pos_of_ne_zero hne)
          simp only [Function.iterate_one] at hpos
          omega⟩
        invFun := fun ⟨m, hm⟩ => ⟨m, by rw [Set.mem_singleton_iff.mp hm, hofstadterF_zero]⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Nat.card_congr hsub, Nat.card_coe_set_eq, Set.ncard_singleton]
  have hcard_pos (j : ℕ) (hj : 1 ≤ j) :
      Nat.card {m // hofstadterF k m = j} = hofL k j - hofL k (j - 1) := by
    have hpre := (hofstadterF_iterate_preimage_eq_Ioc hk 1).1 j hj
    simp only [Function.iterate_one] at hpre
    have heqv : {m // hofstadterF k m = j} ≃
        (Finset.Ioc (hofL k (j - 1)) (hofL k j) : Set ℕ) :=
      { toFun := fun ⟨m, hm⟩ => ⟨m, by
          have hmem : m ∈ hofstadterF k ⁻¹' {j} := hm
          rw [hpre] at hmem
          simpa only [Finset.coe_Ioc] using hmem⟩
        invFun := fun ⟨m, hm⟩ => ⟨m, by
          have hmem : m ∈ Set.Ioc (hofL k (j - 1)) (hofL k j) := by
            simpa only [Finset.coe_Ioc] using hm
          rw [← hpre] at hmem
          exact hmem⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Nat.card_congr heqv, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_Ioc]
  have hiff_pos (j : ℕ) (hj : 1 ≤ j) :
      Nat.card {m // hofstadterF k m = j} = 1 ↔ hofWord k (j - 1) ≠ k := by
    rw [hcard_pos j hj]
    have hstep := (hofL_iterate_basic hk 1).2.2.1 (j - 1)
    simp only [Function.iterate_one, Nat.sub_add_cancel hj] at hstep
    rw [hstep, Nat.add_sub_cancel_left]
    simp only [hofTauList, List.flatMap_cons, List.flatMap_nil, List.append_nil, hofTau]
    by_cases h : hofWord k (j - 1) = k <;> simp [h]
  have hformula : ∀ n, 0 < n →
      ((Finset.range n).filter fun j => Nat.card {m // hofstadterF k m = j} = 1).card =
          2 * n - 1 - hofL k (n - 1) ∧
        ((Finset.range n).filter fun j => Nat.card {m // hofstadterF k m = j} = 1).card =
          n - (hofstadterF k)^[k - 1] (n - 1) := by
    intro n hn
    have hcount_eq :
        ((Finset.range n).filter fun j => Nat.card {m // hofstadterF k m = j} = 1).card =
          1 + hofCount k (· ≠ k) (n - 1) := by
      have hsplit : Finset.range n = insert 0 ((Finset.range (n - 1)).image (· + 1)) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        rcases j with _ | j
        · simp [hn]
        · constructor
          · intro h; right; exact ⟨j, by omega, rfl⟩
          · rintro (h | ⟨a, ha, hEq⟩) <;> omega
      rw [hsplit, Finset.filter_insert, ite_eq_left hcard0,
        Finset.card_insert_of_notMem (by simp)]
      rw [Nat.add_comm, hofCount_eq_card]
      congr 1
      refine Finset.card_bij (fun j _ => j - 1) ?_ ?_ ?_
      · intro j hj
        obtain ⟨hjimg, hj1⟩ := Finset.mem_filter.mp hj
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hjimg
        rw [Finset.mem_filter]
        refine ⟨by simpa using ha, ?_⟩
        exact (hiff_pos (a + 1) (Nat.succ_pos a)).mp hj1
      · intro j₁ hj₁ j₂ hj₂ hEq
        obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj₁).1
        obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj₂).1
        omega
      · intro a ha
        obtain ⟨har, hne⟩ := Finset.mem_filter.mp ha
        refine ⟨a + 1, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, har, rfl⟩,
          (hiff_pos (a + 1) (Nat.succ_pos a)).mpr hne⟩, Nat.add_sub_cancel a 1⟩
    have hpart : hofCount k (· = k) (n - 1) + hofCount k (· ≠ k) (n - 1) = n - 1 := by
      rw [hofCount_eq_card, hofCount_eq_card,
        Finset.card_filter_add_card_filter_not (p := fun t => hofWord k t = k), Finset.card_range]
    have hL := (hofL_eq_add_hofCount hk (n - 1)).1
    have hF := (hofL_eq_add_hofCount hk (n - 1)).2
    rw [hcount_eq]
    constructor <;> omega
  have hrel := alpha_pow_pred_eq_beta_sub_one hk hα hβ
  refine ⟨hformula, ?_, by linarith⟩
  have hFlim := (hofstadter_limits hk (k - 1) hα hβ).1
  have hshift : Tendsto (fun n : ℕ => ((hofstadterF k)^[k - 1] (n - 1) : ℝ) / (n : ℝ))
      atTop (𝓝 (α ^ (k - 1))) := by
    have h1 := hFlim.comp (f := fun n : ℕ => n - 1)
      (tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun n hn => by omega⟩)
    have hrat : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      rw [Nat.cast_sub hn, Nat.cast_one]
      field_simp [hnpos.ne']
    have hmul := h1.mul hrat
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
    dsimp only [Function.comp_apply]
    field_simp [hn1]
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hshift
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hle : (hofstadterF k)^[k - 1] (n - 1) ≤ n := by
    have hF := (hofL_eq_add_hofCount hk (n - 1)).2
    have hC := (hofL_eq_add_hofCount hk (n - 1)).1
    have hcle : hofCount k (· = k) (n - 1) ≤ n - 1 := by
      rw [hofCount_eq_card]
      exact (Finset.card_filter_le _ _).trans (by simp)
    omega
  rw [(hformula n hn).2, Nat.cast_sub hle, sub_div,
    div_self (by exact_mod_cast (show n ≠ 0 by omega))]

/-! ### Theorem 5: Points where `L_k^j` exceeds `L_{k+1}^{j+1}` -/

/-- **Points where $L_k^j$ exceeds $L_{k+1}^{j+1}$.** Let $x_k[0]\,x_k[1] \cdots$ be the fixed
point, beginning with $k$, of the substitution $\tau_k$ that sends $k$ to $k\,1$ and every
other letter $i$ to $i + 1$, let $L_k(n)$ be the length of the word
$\tau_k(x_k[0] \cdots x_k[n-1])$, and write $L_k^j$ for the $j$-fold iterate of $L_k$. Let
$k \ge 1$. Then $L_{k+1}^{j+1}(2k + 3 - j) < L_k^j(2k + 3 - j)$ for every $j$ with
$k + 2 \le j \le 2k + 2$, and $L_{k+1}^{j+1}(1) < L_k^j(1)$ for every $j \ge 2k + 2$.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Lemma 25 (`jis-2026-26.3.3-lem-25`). -/
public theorem hofL_iterate_witness_gt {k : ℕ} (hk : 1 ≤ k) :
    (∀ j, k + 2 ≤ j → j ≤ 2 * k + 2 →
      (hofL (k + 1))^[j + 1] (2 * k + 3 - j) < (hofL k)^[j] (2 * k + 3 - j)) ∧
      (∀ j, 2 * k + 2 ≤ j → (hofL (k + 1))^[j + 1] 1 < (hofL k)^[j] 1) := by
  have hk1 : 1 ≤ k + 1 := by omega
  have hpart2 := (hofL_iterate_one_succ_sub hk).2.2.2
  refine ⟨fun j hj1 hj2 => ?_, hpart2⟩
  set m := 2 * k + 3 - j
  have hm1 : 1 ≤ m := by omega
  have hmk1 : m ≤ k + 1 := by omega
  have hpref_len (a : ℕ) (ha : 1 ≤ a) (r : ℕ) (hr1 : 1 ≤ r) (hra : r ≤ a + 1) :
      hofPrefix a r = a :: List.range' 1 (r - 1) := by
    have hw := (hofTauList_iterate_self ha a).1 le_rfl
    apply List.ext_getElem
    · rw [hofCount_one_succ_le.prefix_length, List.length_cons, List.length_range']; omega
    · intro t ht1 ht2
      have ht' : t < r := by rwa [hofCount_one_succ_le.prefix_length] at ht1
      simp only [hofPrefix_eq_map, List.getElem_map, List.getElem_range]
      have hlen : ((hofTauList a)^[a] [a]).length = a + 1 := by
        rw [hw, List.length_cons, List.length_range']
      have hget := hofWord_eq_getElem a t a (by rw [hlen]; omega)
      rw [hget]
      rcases t with _ | t
      · simp [hw]
      · simp [hw, List.getElem_range']
  have hlen_letter (a : ℕ) (ha : 1 ≤ a) (b r : ℕ) (hb1 : 1 ≤ b) (hba : b < a) (hr : a - b ≤ r) :
      ((hofTauList a)^[r] [b]).length = (hofL a)^[r - (a - b)] 1 := by
    have hstep : ∀ d, d ≤ a - b → (hofTauList a)^[d] [b] = [b + d] := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        rw [Function.iterate_succ_apply', ih (by omega)]
        have hne : b + d ≠ a := by omega
        simp [hofTauList, hofTau, hne, Nat.add_assoc]
    have hhit : (hofTauList a)^[a - b] [b] = [a] := by
      rw [hstep (a - b) le_rfl, show b + (a - b) = a by omega]
    conv_lhs => rw [show r = (r - (a - b)) + (a - b) by omega]
    rw [Function.iterate_add_apply, hhit, (hofL_iterate_basic ha _).1 1]
    have h1 : hofPrefix a 1 = [a] := by simp [hofPrefix_eq_map, hofWord, hofGrow, hofGrowAux]
    rw [h1]
  have hsum_L (a : ℕ) (ha : 1 ≤ a) (r : ℕ) (hr : a ≤ r) (t : ℕ) (ht1 : 1 ≤ t) (hta : t ≤ a + 1) :
      (hofL a)^[r] t = (hofL a)^[r] 1 + ∑ i ∈ Finset.Ico 1 t, (hofL a)^[r - (a - i)] 1 := by
    rw [(hofL_iterate_basic ha r).1 t, hpref_len a ha t ht1 hta]
    rw [show a :: List.range' 1 (t - 1) = [a] ++ List.range' 1 (t - 1) from rfl,
      hofCount_one_succ_le.iterate_append, List.length_append]
    have hfirst : ((hofTauList a)^[r] [a]).length = (hofL a)^[r] 1 := by
      rw [(hofL_iterate_basic ha r).1 1]
      have h1 : hofPrefix a 1 = [a] := by simp [hofPrefix_eq_map, hofWord, hofGrow, hofGrowAux]
      rw [h1]
    rw [hfirst]
    congr 1
    have haux : ∀ s, s ≤ a →
        ((hofTauList a)^[r] (List.range' 1 s)).length =
          ∑ i ∈ Finset.Ico 1 (s + 1), (hofL a)^[r - (a - i)] 1 := by
      intro s
      induction s with
      | zero =>
        intro _
        have hnil : (hofTauList a)^[r] [] = [] :=
          Function.iterate_fixed (show hofTauList a [] = [] from rfl) r
        simp [hnil]
      | succ s ih =>
        intro hs
        rw [List.range'_concat, hofCount_one_succ_le.iterate_append, List.length_append,
          ih (by omega), Finset.sum_Ico_succ_top (by omega : 1 ≤ s + 1)]
        congr 1
        rw [show 1 + 1 * s = s + 1 by omega]
        by_cases hsa : s + 1 < a
        · exact hlen_letter a ha (s + 1) r (Nat.succ_pos s) hsa (by omega)
        · have hseq : s + 1 = a := by omega
          rw [hseq, Nat.sub_self, Nat.sub_zero]
          exact hfirst
    simpa [Nat.sub_add_cancel ht1] using haux (t - 1) (by omega)
  rw [hsum_L (k + 1) hk1 (j + 1) (by omega) m hm1 (by omega),
    hsum_L k hk j (by omega) m hm1 hmk1]
  have hterm_le : ∀ i ∈ Finset.Ico 1 m,
      (hofL (k + 1))^[j + 1 - (k + 1 - i)] 1 ≤ (hofL k)^[j - (k - i)] 1 := by
    intro i hi
    obtain ⟨hi1, him⟩ := Finset.mem_Ico.mp hi
    rw [show j + 1 - (k + 1 - i) = j - (k - i) by omega]
    exact hofL_iterate_succ_le hk _ 1
  by_cases hj22 : j = 2 * k + 2
  · subst hj22
    have hm_eq : m = 1 := by omega
    rw [hm_eq]
    simpa using hpart2 (2 * k + 2) le_rfl
  · have hm_ge2 : 2 ≤ m := by omega
    have hlast_mem : m - 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hidx : j + 1 - (k + 1 - (m - 1)) = k + 2 ∧ j - (k - (m - 1)) = k + 2 := by omega
    have hlast_diff : (hofL (k + 1))^[k + 2] 1 + 2 ≤ (hofL k)^[k + 2] 1 := by
      have ha := (hofL_iterate_basic hk1 (k + 2)).2.2.2.2.1 (by omega)
      rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - (k + 1) = 1 by omega,
        (hofL_iterate_basic hk1 (k + 1)).2.2.2.1 le_rfl,
        (hofL_iterate_basic hk1 1).2.2.2.1 hk1] at ha
      have hb1 := (hofL_iterate_basic hk (k + 2)).2.2.2.2.1 (by omega)
      have hb2 := (hofL_iterate_basic hk (k + 1)).2.2.2.2.1 (by omega)
      rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - k = 2 by omega] at hb1
      rw [show k + 1 - 1 = k by omega, show k + 1 - k = 1 by omega,
        (hofL_iterate_basic hk k).2.2.2.1 le_rfl,
        (hofL_iterate_basic hk 1).2.2.2.1 hk] at hb2
      have hb3 : 3 ≤ (hofL k)^[2] 1 := by
        rcases eq_or_lt_of_le hk with rfl | hk2
        · have h2 := (hofL_iterate_basic le_rfl 2).2.2.2.2.1 (by omega)
          rw [show (2 : ℕ) - 1 = 1 by decide,
            (hofL_iterate_basic le_rfl 1).2.2.2.1 le_rfl] at h2
          omega
        · rw [(hofL_iterate_basic hk 2).2.2.2.1 (by omega)]
      omega
    have hsum_drop :
        ∑ i ∈ Finset.Ico 1 m, (hofL (k + 1))^[j + 1 - (k + 1 - i)] 1 + 2 ≤
          ∑ i ∈ Finset.Ico 1 m, (hofL k)^[j - (k - i)] 1 := by
      rw [← Finset.add_sum_erase _ _ hlast_mem, ← Finset.add_sum_erase _ _ hlast_mem]
      have hrest :
          ∑ i ∈ (Finset.Ico 1 m).erase (m - 1), (hofL (k + 1))^[j + 1 - (k + 1 - i)] 1 ≤
            ∑ i ∈ (Finset.Ico 1 m).erase (m - 1), (hofL k)^[j - (k - i)] 1 :=
        Finset.sum_le_sum fun i hi => hterm_le i (Finset.mem_of_mem_erase hi)
      rw [hidx.1, hidx.2]
      omega
    have hhead : (hofL (k + 1))^[j + 1] 1 ≤ (hofL k)^[j] 1 + 1 := by
      by_cases hj21 : j = 2 * k + 1
      · subst hj21
        have heq := (hofL_iterate_one_succ_sub hk).2.2.1
        rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]
        omega
      · have h1 := (hofL_iterate_one_succ_sub hk).1 j (by omega)
        omega
    omega

end

end MetaMathlibExt
