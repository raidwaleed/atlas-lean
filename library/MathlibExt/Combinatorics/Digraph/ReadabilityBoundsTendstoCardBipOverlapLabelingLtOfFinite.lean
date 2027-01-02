/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import MathlibExt.Combinatorics.Digraph.OverlapLabeling
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Short overlap labelings over a finite alphabet

For every finite alphabet, balanced bipartite graphs admitting overlap labels shorter than
`c n` form a vanishing fraction for some `c > 0`. The proof counts pairs of label families
and compares their number with the `2 ^ (n ^ 2)` relations.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 4.1 (constant-size alphabet; proof in
Section 4.1).
-/

@[expose] public section

open Filter Topology

namespace MathlibExt.Combinatorics.Digraph.OverlapReadability
private theorem card_bipOverlapLabeling_le
    (α : Type) [Fintype α] (n m k : ℕ) (hq : Fintype.card α ≤ 2 ^ k) :
    Nat.card {G : Fin n → Fin n → Prop |
      ∃ (ℓs ℓp : Fin n → List α) (r : ℕ), r ≤ m ∧ IsBipOverlapLabeling G ℓs ℓp r}
      ≤ (m + 1) * 2 ^ (k * (2 * n * m)) := by
  let Code := (r : Fin (m + 1)) ×
    ((Fin n → List.Vector α r.val) × (Fin n → List.Vector α r.val))
  let decode (z : Code) (u v : Fin n) : Prop := 0 < ov (z.2.1 u).val (z.2.2 v).val
  calc
    _ ≤ Nat.card (Set.range decode) := by
      refine Nat.card_mono (Set.toFinite _) ?_
      rintro G ⟨s, p, r, hr, hs, hp, hG⟩
      refine ⟨⟨⟨r, Nat.lt_succ_of_le hr⟩, fun u => ⟨s u, hs u⟩, fun v => ⟨p v, hp v⟩⟩, ?_⟩
      funext u v
      exact propext (hG u v).symm
    _ ≤ Nat.card Code := Finite.card_range_le decode
    _ = ∑ r : Fin (m + 1), Fintype.card α ^ (2 * n * r.val) := by
      simp [Code, Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_prod,
        card_vector, pow_mul', pow_two]
    _ ≤ ∑ _r : Fin (m + 1), 2 ^ (k * (2 * n * m)) := by
      apply Finset.sum_le_sum
      intro r _
      rw [pow_mul 2 k]
      exact pow_le_pow hq (one_le_pow₀ (by decide))
        (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ r.isLt))
    _ = (m + 1) * 2 ^ (k * (2 * n * m)) := by simp

/-- **Short labelings over a fixed alphabet are rare (bipartite graphs).**
For every finite alphabet `α` there is `c > 0` such that the fraction of relations
`G : Fin n → Fin n → Prop` having an overlap labeling over `α` of some length `r < c n` tends
to `0` as `n → ∞`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 4.1 (constant-size alphabet; proof in
Section 4.1). -/
public theorem tendsto_card_bipOverlapLabeling_lt_of_finite (α : Type) [Finite α] :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      (Nat.card {G : Fin n → Fin n → Prop // ∃ (ℓs ℓp : Fin n → List α) (r : ℕ),
        (r : ℝ) < c * n ∧ IsBipOverlapLabeling G ℓs ℓp r} : ℝ) / 2 ^ (n ^ 2)) atTop (𝓝 0) := by
  classical
  let _ := Fintype.ofFinite α
  let k := Fintype.card α + 1
  have hk : 0 < k := by dsimp [k]; omega
  have hq : Fintype.card α ≤ 2 ^ k := by
    exact le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_right (by decide) (by omega))
  let c : ℝ := 1 / (4 * k)
  have hden : (0 : ℝ) < 4 * k := by positivity
  refine ⟨c, by dsimp [c]; positivity, ?_⟩
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    have h₁ := tendsto_self_mul_const_pow_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
    have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
    simpa [add_mul] using h₁.add h₂
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ hlim
  filter_upwards [eventually_ge_atTop 2] with n hn
  let m := n / (4 * k)
  have hm : m * (4 * k) ≤ n := Nat.div_mul_le_self n (4 * k)
  have hmn : m ≤ n := Nat.div_le_self n (4 * k)
  have hexp : k * (2 * n * m) ≤ n ^ 2 - n := by
    have hprod := Nat.mul_le_mul_left n hm
    have hn₂ : 2 * n ≤ n ^ 2 := by nlinarith
    apply Nat.le_sub_of_add_le
    nlinarith
  have hshort : Nat.card {G : Fin n → Fin n → Prop |
      ∃ (ℓs ℓp : Fin n → List α) (r : ℕ),
        (r : ℝ) < c * n ∧ IsBipOverlapLabeling G ℓs ℓp r}
      ≤ (n + 1) * 2 ^ (n ^ 2 - n) := by
    calc
      _ ≤ (m + 1) * 2 ^ (k * (2 * n * m)) := by
        refine le_trans ?_ (card_bipOverlapLabeling_le α n m k hq)
        refine Nat.card_mono (Set.toFinite _) ?_
        rintro G ⟨s, p, r, hr, hG⟩
        refine ⟨s, p, r, ?_, hG⟩
        apply (Nat.le_div_iff_mul_le (by positivity)).mpr
        simp only [c, one_div_mul_eq_div, lt_div_iff₀ hden] at hr
        exact_mod_cast hr.le
      _ ≤ (n + 1) * 2 ^ (n ^ 2 - n) := by gcongr
  calc
    _ ≤ (((n + 1) * 2 ^ (n ^ 2 - n) : ℕ) : ℝ) / 2 ^ (n ^ 2) := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast hshort) (by positivity)
    _ = ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n := by
      have hnle : n ≤ n ^ 2 := by nlinarith
      push_cast
      have hsplit : (2 : ℝ) ^ (n ^ 2) = 2 ^ (n ^ 2 - n) * 2 ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hnle]
      rw [hsplit, mul_comm ((n : ℝ) + 1), mul_div_mul_left _ _ (by positivity)]
      simp only [div_eq_mul_inv, one_mul, inv_pow]
end MathlibExt.Combinatorics.Digraph.OverlapReadability
