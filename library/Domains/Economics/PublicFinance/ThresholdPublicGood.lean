/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MixedNashExistence
public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Threshold public good

Each of `n ≥ 2` players contributes or does not. A contribution costs `c` with `0 < c < 1`, and the
good, worth `1` to every player, is provided if at least `k` players contribute, where `1 ≤ k ≤ n`.
The profiles with exactly `k` contributors are Nash equilibria that maximize the sum of the
payoffs. A symmetric mixed profile, in which every player contributes with the same probability `q`
in `(0, 1)`, is an equilibrium if and only if `φ(q) = c`, where `φ(q)` is the probability that
exactly `k - 1` of the other players contribute. The number of solutions `q` of `φ(q) = c` in `(0,
1)` is determined. In every such profile the good is provided with a probability below `1`.

## Main statement

* `threshold_public_good_equilibria`

## Implementation notes

The strategy `true` is to contribute. Mixed strategies are elements of the standard simplex over
`Bool`, and mixed equilibria are those of `MixedNashExistence.IsMixedNash`.

## References

* T. R. Palfrey and H. Rosenthal, *Participation and the provision of discrete public goods: a
  strategic analysis*, Journal of Public Economics 24 (1984) (not read; unverified).
-/

@[expose] public section

namespace Domains.Economics.ThresholdPublicGood

open Finset MathlibExt.GameTheory MathlibExt.GameTheory.MixedNashExistence

variable {n : ℕ}

-- The number of players who contribute in the pure profile `a`.
def contributors (a : Fin n → Bool) : ℕ := #{j | a j = true}

-- The payoff of player `i` in the pure profile `a`.
def payoff (n k : ℕ) (c : ℝ) (i : Fin n) (a : Fin n → Bool) : ℝ :=
  (if k ≤ contributors a then 1 else 0) - if a i = true then c else 0

-- The game of `n` players with the threshold `k` and the cost `c`.
def game (n k : ℕ) (c : ℝ) : StrategicGame (Fin n) fun _ => Bool where
  payoff := payoff n k c
  strategy_nonempty _ := inferInstance

-- The number `φ(q)`: for `1 ≤ k ≤ n` and `0 ≤ q ≤ 1`, the probability that exactly `k - 1` of the
-- `n - 1` other players contribute, if each does so independently with probability `q`.
noncomputable def pivotProb (n k : ℕ) (q : ℝ) : ℝ :=
  (n - 1).choose (k - 1) * q ^ (k - 1) * (1 - q) ^ (n - k)

-- The probability that at least `k` of `n` players contribute, if all use the mixed strategy `s`
-- independently.
noncomputable def provisionProb (n k : ℕ) (s : Convexity.StdSimplex ℝ Bool) : ℝ :=
  ∑ a : Fin n → Bool, (∏ j, s.weights (a j)) * if k ≤ contributors a then 1 else 0

/-! ### Pure profiles -/

private theorem contributors_update (a : Fin n → Bool) (i : Fin n) (b : Bool) :
    contributors (Function.update a i b) + (if a i = true then 1 else 0) =
      contributors a + if b = true then 1 else 0 := by
  have h : ∀ f : Fin n → Bool, contributors f =
      (if f i = true then 1 else 0) + ∑ j ∈ univ.erase i, if f j = true then 1 else 0 :=
    fun f => by
      rw [contributors, card_filter, ← Finset.add_sum_erase _ _ (mem_univ i)]
  rw [h (Function.update a i b), h a, Function.update_self]
  have : ∑ j ∈ univ.erase i, (if Function.update a i b j = true then 1 else 0) =
      ∑ j ∈ univ.erase i, if a j = true then 1 else 0 :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this]
  omega

private theorem sum_payoff (k : ℕ) (c : ℝ) (a : Fin n → Bool) :
    ∑ i, payoff n k c i a = n * (if k ≤ contributors a then 1 else 0) - contributors a * c := by
  simp only [payoff, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

private theorem pure_part {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {a : Fin n → Bool} (ha : contributors a = k) :
    (game n k c).IsNash a ∧ (∑ i, payoff n k c i a = n - k * c) ∧ 0 < (n : ℝ) - k * c ∧
      ∀ b, ∑ i, payoff n k c i b ≤ ∑ i, payoff n k c i a := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hpos : 0 < (n : ℝ) - k * c := by nlinarith
  have hsum : ∑ i, payoff n k c i a = n - k * c := by
    rw [sum_payoff, ha, ite_eq_left le_rfl, mul_one]
  refine ⟨?_, hsum, hpos, fun b => ?_⟩
  · rw [StrategicGame.isNash_iff_update_le]
    intro i t
    have h := contributors_update a i t
    change payoff n k c i (Function.update a i t) ≤ payoff n k c i a
    simp only [payoff, Function.update_self]
    rw [ha] at h ⊢
    cases hai : a i <;> cases t <;>
      simp only [hai, Bool.false_eq_true, ite_false, ite_true, le_refl] at h ⊢
    · rw [ite_eq_left (by omega)]
    · rw [ite_eq_left (by omega)]
      linarith
    · rw [ite_eq_right (by omega)]
      linarith
    · rw [ite_eq_left (by omega)]
  · rw [hsum, sum_payoff]
    split_ifs with h
    · have h' : (k : ℝ) ≤ contributors b := by exact_mod_cast h
      nlinarith
    · have h' : (0 : ℝ) ≤ contributors b := Nat.cast_nonneg _
      nlinarith

/-! ### Independent mixing -/

private theorem contributors_insertNth {m : ℕ} (i : Fin (m + 1)) (b : Bool) (a : Fin m → Bool) :
    contributors (i.insertNth (α := fun _ => Bool) b a) =
      (if b = true then 1 else 0) + contributors a := by
  simp only [contributors, card_filter]
  rw [Fin.sum_univ_succAbove _ i]
  simp

private theorem sum_split {m : ℕ} (i : Fin (m + 1)) (f : (Fin (m + 1) → Bool) → ℝ) :
    ∑ a, f a = ∑ a : Fin m → Bool, f (i.insertNth (α := fun _ => Bool) true a) +
      ∑ a : Fin m → Bool, f (i.insertNth (α := fun _ => Bool) false a) := by
  rw [← (Fin.insertNthEquiv (fun _ => Bool) i).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  rfl

private theorem weights_true_add_false (s : Convexity.StdSimplex ℝ Bool) :
    s.weights true + s.weights false = 1 := by
  have := s.total_of_fintype
  rwa [Fintype.sum_bool] at this

private theorem sum_weights_prod {m : ℕ} (s : Convexity.StdSimplex ℝ Bool) :
    ∑ a : Fin m → Bool, ∏ j, s.weights (a j) = 1 := by
  have h := (Finset.prod_univ_sum (fun _ : Fin m => (univ : Finset Bool))
    fun _ b => s.weights b).symm
  rw [Fintype.piFinset_univ] at h
  rw [h]
  simp only [Fintype.sum_bool, weights_true_add_false, prod_const_one]

private theorem prod_weights {m : ℕ} (s : Convexity.StdSimplex ℝ Bool) (a : Fin m → Bool) :
    ∏ j, s.weights (a j) =
      s.weights true ^ contributors a * s.weights false ^ (m - contributors a) := by
  have h : ∀ j, s.weights (a j) = if a j = true then s.weights true else s.weights false :=
    fun j => by cases a j <;> rfl
  rw [prod_congr rfl fun j _ => h j, prod_ite, prod_const, prod_const]
  congr 2
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) fun j => a j = true
  rw [card_univ, Fintype.card_fin] at this
  rw [contributors]
  omega

private theorem card_contributors_eq (m r : ℕ) :
    #{a : Fin m → Bool | contributors a = r} = m.choose r := by
  rw [← Fintype.card_fin m, ← card_univ, ← card_powersetCard, card_univ, Fintype.card_fin]
  refine card_nbij' (fun a => univ.filter fun j => a j = true) (fun s j => decide (j ∈ s))
    ?_ ?_ ?_ ?_
  · intro a ha
    exact mem_coe.2 (mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 ha).2⟩)
  · intro s hs
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    simpa [contributors] using (mem_powersetCard.1 hs).2
  · intro a _
    funext j
    simp
  · intro s _
    ext j
    simp

private theorem sum_eq_pivot {m k : ℕ} (hk : 1 ≤ k) (s : Convexity.StdSimplex ℝ Bool) :
    ∑ a : Fin m → Bool, (∏ j, s.weights (a j)) * (if k ≤ 1 + contributors a then 1 else 0) -
      ∑ a : Fin m → Bool, (∏ j, s.weights (a j)) * (if k ≤ contributors a then 1 else 0) =
        pivotProb (m + 1) k (s.weights true) := by
  rw [← sum_sub_distrib]
  have h : ∀ a : Fin m → Bool, (∏ j, s.weights (a j)) * (if k ≤ 1 + contributors a then 1 else 0) -
      (∏ j, s.weights (a j)) * (if k ≤ contributors a then 1 else 0) =
        if contributors a = k - 1 then
          s.weights true ^ (k - 1) * s.weights false ^ (m - (k - 1)) else 0 := fun a => by
    rw [prod_weights]
    by_cases h : contributors a = k - 1
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h, h]
      ring
    · rw [ite_eq_right h]
      by_cases h' : k ≤ contributors a
      · rw [ite_eq_left (by omega), ite_eq_left h', sub_self]
      · rw [ite_eq_right (by omega), ite_eq_right h', sub_self]
  rw [sum_congr rfl fun a _ => h a, ← sum_filter, sum_const, card_contributors_eq, nsmul_eq_mul,
    pivotProb, ← weights_true_add_false s, add_sub_cancel_left, Nat.add_sub_cancel,
    show m - (k - 1) = m + 1 - k by omega, mul_assoc]

-- The expected payoff of player `i` among `m + 1` players at the threshold `k`, when `i` uses the
-- mixed strategy `t` and every other player uses `s`.
private theorem expectedPayoff_update {m k : ℕ} (c : ℝ) (s t : Convexity.StdSimplex ℝ Bool)
    (i : Fin (m + 1)) :
    expectedPayoff (payoff (m + 1) k c) (Function.update (fun _ => s) i t) i =
      t.weights true * (∑ a : Fin m → Bool, (∏ j, s.weights (a j)) *
        (if k ≤ 1 + contributors a then 1 else 0) - c) +
      t.weights false * ∑ a : Fin m → Bool, (∏ j, s.weights (a j)) *
        (if k ≤ contributors a then 1 else 0) := by
  have hprod : ∀ (b : Bool) (a : Fin m → Bool),
      ∏ j, (Function.update (fun _ => s) i t j).weights
        (i.insertNth (α := fun _ => Bool) b a j) = t.weights b * ∏ j, s.weights (a j) :=
    fun b a => by
      rw [Fin.prod_univ_succAbove _ i]
      simp only [Function.update_self, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
        Function.update_of_ne (Fin.succAbove_ne i _)]
  rw [expectedPayoff, sum_split i]
  simp only [hprod, payoff, contributors_insertNth, Fin.insertNth_apply_same, ite_true,
    Bool.false_eq_true, ite_false, zero_add, sub_zero]
  rw [mul_sub, mul_sum, mul_sum, ← mul_one (t.weights true * c), ← sum_weights_prod (m := m) s,
    mul_sum, ← sum_sub_distrib]
  congr 1
  · exact sum_congr rfl fun a _ => by ring
  · exact sum_congr rfl fun a _ => by ring

private theorem isMixedNash_iff {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {c : ℝ}
    (s : Convexity.StdSimplex ℝ Bool) (h0 : 0 < s.weights true) (h1 : s.weights true < 1) :
    IsMixedNash (payoff n k c) (fun _ => s) ↔ pivotProb n k (s.weights true) = c := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hself : ∀ i, expectedPayoff (payoff (m + 1) k c) (fun _ => s) i =
      expectedPayoff (payoff (m + 1) k c) (Function.update (fun _ => s) i s) i := fun i => by
    rw [Function.update_eq_self]
  have hpiv := sum_eq_pivot (m := m) hk s
  have hs := weights_true_add_false s
  simp only [IsMixedNash, hself, expectedPayoff_update]
  set A := ∑ a : Fin m → Bool, (∏ j, s.weights (a j)) * (if k ≤ 1 + contributors a then 1 else 0)
  set B := ∑ a : Fin m → Bool, (∏ j, s.weights (a j)) * (if k ≤ contributors a then 1 else 0)
  constructor
  · intro h
    have hT := h 0 (Convexity.StdSimplex.single true)
    have hF := h 0 (Convexity.StdSimplex.single false)
    simp only [Convexity.StdSimplex.weights_single, Finsupp.single_apply, ite_true, one_mul,
      reduceCtorEq, ite_false, zero_mul, add_zero, zero_add] at hT hF
    have hf : s.weights false = 1 - s.weights true := by linarith
    rw [hf] at hT hF
    rw [← hpiv]
    refine le_antisymm ?_ ?_
    · by_contra! hlt
      nlinarith
    · by_contra! hlt
      nlinarith
  · intro h i t
    have ht := weights_true_add_false t
    have e : A - c = B := by linarith
    rw [e, ← add_mul, ← add_mul, ht, hs]

/-! ### Roots of the pivot probability -/

private theorem pivot_hasDerivAt (C : ℝ) (a b : ℕ) (q : ℝ) :
    HasDerivAt (fun q : ℝ => C * q ^ (a + 1) * (1 - q) ^ (b + 1))
      (C * q ^ a * (1 - q) ^ b * ((a + 1) - (a + b + 2) * q)) q := by
  have h1 : HasDerivAt (fun q : ℝ => C * q ^ (a + 1)) (C * ((a + 1 : ℕ) * q ^ a)) q := by
    simpa using (hasDerivAt_pow (a + 1) q).const_mul C
  have h2 : HasDerivAt (fun q : ℝ => (1 - q) ^ (b + 1)) ((b + 1 : ℕ) * (1 - q) ^ b * -1) q := by
    simpa using ((hasDerivAt_id' q).const_sub 1).fun_pow (b + 1)
  refine (h1.fun_mul h2).congr_deriv ?_
  push_cast
  ring

private theorem ncard_roots {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (a b : ℕ) :
    let f := fun q : ℝ => C * q ^ (a + 1) * (1 - q) ^ (b + 1)
    let p := ((a : ℝ) + 1) / (a + b + 2)
    (c < f p → {q | 0 < q ∧ q < 1 ∧ f q = c}.ncard = 2) ∧
      (c = f p → {q | 0 < q ∧ q < 1 ∧ f q = c}.ncard = 1) ∧
        (f p < c → {q | 0 < q ∧ q < 1 ∧ f q = c} = ∅) := by
  intro f p
  have hd : (0 : ℝ) < a + b + 2 := by positivity
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := (div_lt_one hd).2 (by have : (0 : ℝ) ≤ b := b.cast_nonneg; linarith)
  have hcont : Continuous f := by fun_prop
  have hsign : ∀ q, ((a : ℝ) + 1) - (a + b + 2) * q = (a + b + 2) * (p - q) := fun q => by
    simp only [p]
    field_simp
  have hmono : StrictMonoOn f (Set.Icc 0 p) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 p) hcont.continuousOn fun q hq => ?_
    rw [interior_Icc] at hq
    rw [(pivot_hasDerivAt C a b q).deriv, hsign]
    have h1 : 0 < 1 - q := by linarith [hq.2]
    have h2 : 0 < p - q := sub_pos.2 hq.2
    have h3 := hq.1
    positivity
  have hanti : StrictAntiOn f (Set.Icc p 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc p 1) hcont.continuousOn fun q hq => ?_
    rw [interior_Icc] at hq
    rw [(pivot_hasDerivAt C a b q).deriv, hsign]
    have h1 : 0 < 1 - q := by linarith [hq.2]
    have h3 : 0 < q := hp0.trans hq.1
    exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg hd (sub_neg.2 hq.1))
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 0 := by simp [f]
  have hle : ∀ q, 0 < q → q < 1 → f q ≤ f p := fun q h0 h1 => by
    rcases le_total q p with h | h
    · exact hmono.monotoneOn ⟨h0.le, h⟩ ⟨hp0.le, le_rfl⟩ h
    · exact hanti.antitoneOn ⟨le_rfl, hp1.le⟩ ⟨h, h1.le⟩ h
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨q₁, hq₁, e₁⟩ := intermediate_value_Ioo hp0.le hcont.continuousOn
      (show c ∈ Set.Ioo (f 0) (f p) from ⟨hf0.trans_lt hc, h⟩)
    obtain ⟨q₂, hq₂, e₂⟩ := intermediate_value_Ioo' hp1.le hcont.continuousOn
      (show c ∈ Set.Ioo (f 1) (f p) from ⟨hf1.trans_lt hc, h⟩)
    rw [Set.ncard_eq_two]
    refine ⟨q₁, q₂, (hq₁.2.trans hq₂.1).ne, Set.ext fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
    · rcases le_total q p with h' | h'
      · exact Or.inl (hmono.injOn ⟨hq.1.le, h'⟩ ⟨hq₁.1.le, hq₁.2.le⟩ (hq.2.2.trans e₁.symm))
      · exact Or.inr (hanti.injOn ⟨h', hq.2.1.le⟩ ⟨hq₂.1.le, hq₂.2.le⟩ (hq.2.2.trans e₂.symm))
    · rcases hq with rfl | rfl
      · exact ⟨hq₁.1, hq₁.2.trans hp1, e₁⟩
      · exact ⟨hp0.trans hq₂.1, hq₂.2, e₂⟩
  · rw [Set.ncard_eq_one]
    refine ⟨p, Set.ext fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
    · rcases le_total q p with h' | h'
      · exact hmono.injOn ⟨hq.1.le, h'⟩ ⟨hp0.le, le_rfl⟩ (hq.2.2.trans h)
      · exact hanti.injOn ⟨h', hq.2.1.le⟩ ⟨le_rfl, hp1.le⟩ (hq.2.2.trans h)
    · rw [Set.mem_singleton_iff.1 hq]
      exact ⟨hp0, hp1, h.symm⟩
  · refine Set.eq_empty_of_forall_notMem fun q hq => ?_
    exact (hle q hq.1 hq.2.1).not_gt (hq.2.2 ▸ h)

private theorem existsUnique_pow {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {m : ℕ} (hm : m ≠ 0) :
    ∃! q : ℝ, (0 < q ∧ q < 1) ∧ q ^ m = c := by
  obtain ⟨q, hq, e⟩ := intermediate_value_Ioo zero_le_one (f := fun q : ℝ => q ^ m)
    (by fun_prop) (show c ∈ Set.Ioo ((0 : ℝ) ^ m) (1 ^ m) by simp [hm, hc0, hc1])
  refine ⟨q, ⟨hq, e⟩, fun r hr => ?_⟩
  exact (pow_left_inj₀ hr.1.1.le hq.1.le hm).1 (hr.2.trans e.symm)

private theorem provisionProb_lt_one {k : ℕ} (hk : 1 ≤ k) (s : Convexity.StdSimplex ℝ Bool)
    (h1 : s.weights true < 1) : provisionProb n k s < 1 := by
  have hf : 0 < s.weights false := by linarith [weights_true_add_false s]
  rw [provisionProb]
  refine lt_of_lt_of_eq ?_ (sum_weights_prod (m := n) s)
  refine sum_lt_sum (fun a _ => ?_) ⟨fun _ => false, mem_univ _, ?_⟩
  · refine mul_le_of_le_one_right (prod_nonneg fun j _ => s.weights_nonneg _) ?_
    split_ifs <;> norm_num
  · have h0 : contributors (fun _ : Fin n => false) = 0 := by simp [contributors]
    rw [h0, ite_eq_right (by omega), mul_zero]
    exact prod_pos fun j _ => hf

/-- **Threshold public good equilibria.** Players $1, \dots, n$, $n \ge 2$, simultaneously choose to
contribute or not. A contribution costs $c \in (0, 1)$ and is not refunded. The good, worth $1$ to
every player, is provided if and only if at least $k$ players contribute, where $1 \le k \le n$. For
$q \in [0, 1]$ let

$$\phi(q) = \binom{n - 1}{k - 1} q^{k - 1} (1 - q)^{n - k},$$

the probability that exactly $k - 1$ of the other players contribute if each does so independently
with probability $q$ (`pivotProb`).

1. Every profile in which exactly $k$ players contribute is a Nash equilibrium. The sum of its
   payoffs is $n - k c > 0$, the largest sum over all profiles.
2. The symmetric mixed profile in which every player contributes with probability $q \in (0, 1)$ is
   a Nash equilibrium if and only if $\phi(q) = c$. If $k = 1$ or $k = n$, exactly one $q \in (0,
   1)$ satisfies $\phi(q) = c$. If $2 \le k \le n - 1$, then exactly two do if $c <
   \phi\bigl(\frac{k - 1}{n - 1}\bigr)$, exactly one if $c = \phi\bigl(\frac{k - 1}{n - 1}\bigr)$,
   and none if $c > \phi\bigl(\frac{k - 1}{n - 1}\bigr)$.
3. If every player contributes independently with the same probability $q \in (0, 1)$, in particular
   in every equilibrium of item 2, the good is provided with a probability strictly less than $1$.

Source: [T. R. Palfrey and H. Rosenthal, *Participation and the provision of discrete public goods:
a strategic analysis*](https://doi.org/10.1016/0047-2727(84)90023-9) (not read; unverified). -/
theorem threshold_public_good_equilibria {k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) :
    (∀ a : Fin n → Bool, contributors a = k →
      (game n k c).IsNash a ∧ ∑ i, payoff n k c i a = n - k * c ∧ 0 < (n : ℝ) - k * c ∧
        ∀ b, ∑ i, payoff n k c i b ≤ ∑ i, payoff n k c i a) ∧
    (∀ s : Convexity.StdSimplex ℝ Bool, 0 < s.weights true → s.weights true < 1 →
      (IsMixedNash (payoff n k c) (fun _ => s) ↔ pivotProb n k (s.weights true) = c)) ∧
    (k = 1 ∨ k = n → ∃! q : ℝ, (0 < q ∧ q < 1) ∧ pivotProb n k q = c) ∧
    (2 ≤ k → k ≤ n - 1 →
      let p : ℝ := ((k : ℝ) - 1) / (n - 1)
      (c < pivotProb n k p → {q | 0 < q ∧ q < 1 ∧ pivotProb n k q = c}.ncard = 2) ∧
        (c = pivotProb n k p → {q | 0 < q ∧ q < 1 ∧ pivotProb n k q = c}.ncard = 1) ∧
        (pivotProb n k p < c → {q | 0 < q ∧ q < 1 ∧ pivotProb n k q = c} = ∅)) ∧
    ∀ s : Convexity.StdSimplex ℝ Bool, 0 < s.weights true → s.weights true < 1 →
      provisionProb n k s < 1 := by
  refine ⟨fun a ha => pure_part hk hkn hc0 hc1 ha, fun s h0 h1 => isMixedNash_iff hk (by omega) s
    h0 h1, ?_, fun h2 h3 => ?_, fun s _ h1 => provisionProb_lt_one hk s h1⟩
  · rintro (rfl | rfl)
    · obtain ⟨q, ⟨hq, e⟩, huniq⟩ := existsUnique_pow hc0 hc1 (m := n - 1) (by omega)
      refine ⟨1 - q, ⟨⟨by linarith [hq.2], by linarith [hq.1]⟩, ?_⟩, fun r hr => ?_⟩
      · simpa [pivotProb] using e
      · have := huniq (1 - r) ⟨⟨by linarith [hr.1.2], by linarith [hr.1.1]⟩, by
          simpa [pivotProb] using hr.2⟩
        linarith
    · have e : ∀ q, pivotProb k k q = q ^ (k - 1) := fun q => by simp [pivotProb]
      simpa only [e] using existsUnique_pow hc0 hc1 (m := k - 1) (by omega)
  · obtain ⟨a, rfl⟩ : ∃ a, k = a + 2 := ⟨k - 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, n = a + 2 + (b + 1) := ⟨n - (a + 2) - 1, by omega⟩
    have hC : (0 : ℝ) < (a + 2 + (b + 1) - 1).choose (a + 2 - 1) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have e : ∀ q, pivotProb (a + 2 + (b + 1)) (a + 2) q =
        (a + 2 + (b + 1) - 1).choose (a + 2 - 1) * q ^ (a + 1) * (1 - q) ^ (b + 1) := fun q => by
      rw [pivotProb, show a + 2 + (b + 1) - (a + 2) = b + 1 by omega]
      rfl
    have h := ncard_roots hC hc0 a b
    have hp : (((a + 2 : ℕ) : ℝ) - 1) / (((a + 2 + (b + 1) : ℕ) : ℝ) - 1) =
        ((a : ℝ) + 1) / (a + b + 2) := by
      push_cast
      congr 1 <;> ring
    simp only [e, hp]
    exact h

end Domains.Economics.ThresholdPublicGood
