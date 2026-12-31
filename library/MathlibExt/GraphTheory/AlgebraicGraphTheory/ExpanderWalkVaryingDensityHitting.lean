/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMapExpansion
public import MathlibExt.Combinatorics.RotationMapWalk
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expander walks with varying target densities

A regular multigraph is given by a rotation map `G` on `V` with labels `L`, and its spectral
expansion is `G.walkLambda`. A walk starts at a uniform vertex `v₀` and follows `t` independent
uniform labels. Its vertex at time `i` is `G.walkEnd v₀` applied to the first `i` labels. For
vertex sets `B₀, …, B_t` with densities `βᵢ = |Bᵢ| / |V|`, the walk visits every `Bᵢ` at time `i`
with probability at most `√β₀ · ∏_{i=1}^t √(βᵢ + λ²)`. For a single set `B` of density `β` and any
`λ' ≥ λ`, it stays in `B` with probability at most `(β + λ'²) ^ ((t + 1) / 2)`.

The proof follows the page's sketch. The probability is the mean of the backward vector
`h₀ = 1_{B₀} · W (1_{B₁} · W (⋯ W 1_{B_t}))`. For `g` supported on `Bᵢ`, the mean square of `W g`
splits into the squared mean of `g`, which is at most `βᵢ` times the mean square of `g`, and the
mean square of `W` applied to the mean-zero part, which is at most `λ²` times the mean square of
`g`. Cauchy–Schwarz against `1_{B₀}` then gives the factor `√β₀`.
-/

namespace MathlibExt.Combinatorics.RotationMap

open Finset
open scoped BigOperators

variable {V L : Type*}

/-- The `0`/`1` indicator of a vertex set. -/
private noncomputable def ind [DecidableEq V] (B : Finset V) (v : V) : ℝ :=
  if v ∈ B then 1 else 0

/-- The backward vector `1_{B₀} · W (1_{B₁} · W (⋯ W 1_{B_t}))`. -/
private noncomputable def stay [Fintype L] [DecidableEq V] (G : RotationMap V L) :
    (t : ℕ) → (Fin (t + 1) → Finset V) → V → ℝ
  | 0, B => ind (B 0)
  | t + 1, B => fun v => ind (B 0) v * G.normalizedWalk (stay G t (Fin.tail B)) v

private lemma stay_eq_zero [Fintype L] [DecidableEq V] (G : RotationMap V L) (t : ℕ)
    (B : Fin (t + 1) → Finset V) (v : V) (hv : v ∉ B 0) : G.stay t B v = 0 := by
  cases t <;> simp [stay, ind, hv]

/-- Counting label sequences that keep the walk from `v` in the sets `Bᵢ`. -/
private lemma count_eq [Fintype L] [DecidableEq V] (G : RotationMap V L) :
    ∀ (t : ℕ) (B : Fin (t + 1) → Finset V) (v : V),
      (∑ ℓ : Fin t → L, if ∀ i : Fin (t + 1), G.walkEnd v ((List.ofFn ℓ).take i) ∈ B i
        then (1 : ℝ) else 0) = (Fintype.card L : ℝ) ^ t * G.stay t B v := by
  intro t
  induction t with
  | zero =>
    intro B v
    simp [stay, ind, Fin.forall_fin_one]
  | succ t ih =>
    intro B v
    rw [← (Fin.consEquiv fun _ : Fin (t + 1) => L).sum_comp, Fintype.sum_prod_type]
    have key : ∀ (a : L) (ℓ : Fin t → L),
        (∀ i : Fin (t + 2), G.walkEnd v
          ((List.ofFn ((Fin.consEquiv fun _ : Fin (t + 1) => L) (a, ℓ))).take i) ∈ B i) ↔
        v ∈ B 0 ∧ ∀ j : Fin (t + 1),
          G.walkEnd (G.rot (v, a)).1 ((List.ofFn ℓ).take j) ∈ Fin.tail B j := by
      intro a ℓ
      rw [Fin.forall_fin_succ]
      simp [Fin.consEquiv_apply, Fin.tail]
    simp only [key]
    by_cases hv : v ∈ B 0
    · simp only [hv, true_and]
      simp only [ih, stay, ind, hv, ite_true, one_mul, normalizedWalk]
      rw [← Finset.mul_sum]
      rcases eq_or_ne (Fintype.card L : ℝ) 0 with h | h
      · have : IsEmpty L := Fintype.card_eq_zero_iff.mp (by exact_mod_cast h)
        simp
      · rw [pow_succ]
        field_simp
    · simp [hv, stay, ind]

private lemma prob_eq [Fintype V] [Fintype L] [DecidableEq V] (G : RotationMap V L) (t : ℕ)
    (B : Fin (t + 1) → Finset V) (hc : (Fintype.card (V × (Fin t → L)) : ℝ) ≠ 0) :
    ((Finset.univ.filter fun p : V × (Fin t → L) =>
        ∀ i : Fin (t + 1), G.walkEnd p.1 ((List.ofFn p.2).take i) ∈ B i).card : ℝ) /
        Fintype.card (V × (Fin t → L)) = 𝔼 v, G.stay t B v := by
  rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp only [count_eq, ← Finset.mul_sum, Fintype.expect_eq_sum_div_card]
  have hc' := hc
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow] at hc' ⊢
  have hL : (Fintype.card L : ℝ) ^ t ≠ 0 := right_ne_zero_of_mul hc'
  have hV : (Fintype.card V : ℝ) ≠ 0 := left_ne_zero_of_mul hc'
  field_simp

private lemma expect_ind_sq [Fintype V] [DecidableEq V] (B : Finset V) :
    𝔼 v, ind B v ^ 2 = (B.card : ℝ) / Fintype.card V := by
  have h : ∀ v, ind B v ^ 2 = ind B v := fun v => by unfold ind; split_ifs <;> norm_num
  simp only [h, Fintype.expect_eq_sum_div_card]
  simp [ind]

/-- Cauchy–Schwarz for a function supported on `B`. -/
private lemma sq_expect_le [Fintype V] (B : Finset V) (h : V → ℝ)
    (hh : ∀ v, v ∉ B → h v = 0) :
    (𝔼 v, h v) ^ 2 ≤ (B.card : ℝ) / Fintype.card V * 𝔼 v, h v ^ 2 := by
  classical
  have e : ∀ v, h v = ind B v * h v := fun v => by
    unfold ind; by_cases hv : v ∈ B <;> simp [hv, hh]
  calc (𝔼 v, h v) ^ 2 = (𝔼 v, ind B v * h v) ^ 2 := by simp only [← e]
    _ ≤ (𝔼 v, ind B v ^ 2) * 𝔼 v, h v ^ 2 := Finset.expect_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [expect_ind_sq]

/-- One walk step from a function supported on `B` multiplies the mean square by at most
`β + λ²`. -/
private lemma walk_sq_le [Fintype V] [Nonempty V] [Fintype L]
    (G : RotationMap V L) (B : Finset V) (h : V → ℝ) (hh : ∀ v, v ∉ B → h v = 0) :
    𝔼 v, G.normalizedWalk h v ^ 2 ≤
      ((B.card : ℝ) / Fintype.card V + G.walkLambda ^ 2) * 𝔼 v, h v ^ 2 := by
  have hh2 : 0 ≤ 𝔼 v, h v ^ 2 := Finset.expect_nonneg fun _ _ => sq_nonneg _
  rcases isEmpty_or_nonempty L with hL | hL
  · have h0 : ∀ v, G.normalizedWalk h v = 0 := fun v => by simp [normalizedWalk]
    simp only [h0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.expect_const_zero]
    positivity
  · set m := 𝔼 v, h v with hm
    set g : V → ℝ := fun v => h v - m with hg
    have hg0 : 𝔼 v, g v = 0 := by
      simp only [hg, Finset.expect_sub_distrib, Fintype.expect_const, ← hm, sub_self]
    have hW : ∀ v, G.normalizedWalk h v = m + G.normalizedWalk g v := by
      intro v
      have hL0 : (Fintype.card L : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp only [normalizedWalk, hg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      field_simp
      ring
    have hWg : 𝔼 v, G.normalizedWalk g v = 0 := by rw [G.expect_normalizedWalk]; exact hg0
    have hb := G.walkLambda_isLeast.1.2 g hg0
    have e1 : 𝔼 v, G.normalizedWalk h v ^ 2 = m ^ 2 + 𝔼 v, G.normalizedWalk g v ^ 2 := by
      simp only [hW, add_sq, Finset.expect_add_distrib, Fintype.expect_const, mul_assoc,
        ← Finset.mul_expect, hWg, mul_zero, add_zero]
    have e2 : 𝔼 v, g v ^ 2 = 𝔼 v, h v ^ 2 - m ^ 2 := by
      simp only [hg, sub_sq, Finset.expect_add_distrib, Finset.expect_sub_distrib,
        Fintype.expect_const, mul_assoc, ← Finset.mul_expect, ← Finset.expect_mul, ← hm]
      ring
    have hm2 := sq_expect_le B h hh
    rw [← hm] at hm2
    rw [e1]
    rw [e2] at hb
    nlinarith [sq_nonneg G.walkLambda, sq_nonneg m, mul_nonneg (sq_nonneg G.walkLambda)
      (sq_nonneg m)]

private lemma stay_sq_le [Fintype V] [Nonempty V] [Fintype L] [DecidableEq V]
    (G : RotationMap V L) : ∀ (t : ℕ) (B : Fin (t + 1) → Finset V),
      𝔼 v, G.stay t B v ^ 2 ≤
        ∏ i : Fin t, (((B i.succ).card : ℝ) / Fintype.card V + G.walkLambda ^ 2) := by
  intro t
  induction t with
  | zero =>
    intro B
    simp only [stay, expect_ind_sq, Finset.univ_eq_empty, Finset.prod_empty]
    have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    rw [div_le_one hN]
    exact_mod_cast Finset.card_le_univ _
  | succ t ih =>
    intro B
    have hs := walk_sq_le G (Fin.tail B 0) (G.stay t (Fin.tail B))
      (stay_eq_zero G t (Fin.tail B))
    have hle : 𝔼 v, G.stay (t + 1) B v ^ 2 ≤ 𝔼 v, G.normalizedWalk (G.stay t (Fin.tail B)) v ^ 2 :=
      Finset.expect_le_expect fun v _ => by
        simp only [stay, ind]
        split_ifs <;> simp [sq_nonneg]
    rw [Fin.prod_univ_succ]
    refine hle.trans (hs.trans ?_)
    exact mul_le_mul_of_nonneg_left (ih (Fin.tail B)) (by positivity)

/-- **Expander walks with varying target densities: the product hitting bound.** Let `G` be a
rotation map, that is a regular multigraph on finite nonempty vertex and label sets `V` and `L`,
and let `λ = G.walkLambda` be its spectral expansion. A walk starts at a uniform vertex `v₀`
and follows `t` independent uniform labels `ℓ₀, …, ℓ_{t-1}`. Its vertex at time `i ≤ t` is
`vᵢ = G.walkEnd v₀ [ℓ₀, …, ℓ_{i-1}]`, and the probability of an event is the fraction of pairs
`(v₀, ℓ)` satisfying it. Then:

* for all vertex sets `B₀, …, B_t` with densities `βᵢ = |Bᵢ| / |V|`,
  `Pr[∀ i ≤ t, vᵢ ∈ Bᵢ] ≤ √β₀ · ∏_{i=1}^t √(βᵢ + λ²)`;
* for a single set `B` of density `β` and any `λ' ≥ λ`,
  `Pr[∀ i ≤ t, vᵢ ∈ B] ≤ (β + λ'²) ^ ((t + 1) / 2)`.

The page cites O. Goldreich, *Computational Complexity: A Conceptual Perspective* (2007),
Chapters 7–8, and S. P. Vadhan, *Pseudorandomness* (2012). -/
public theorem walkEnd_forall_mem_prob_le [Fintype V] [Nonempty V] [Fintype L] [Nonempty L]
    [DecidableEq V] (G : RotationMap V L) (t : ℕ) :
    (∀ B : Fin (t + 1) → Finset V,
      ((Finset.univ.filter fun p : V × (Fin t → L) =>
          ∀ i : Fin (t + 1), G.walkEnd p.1 ((List.ofFn p.2).take i) ∈ B i).card : ℝ) /
          Fintype.card (V × (Fin t → L)) ≤
        √(((B 0).card : ℝ) / Fintype.card V) *
          ∏ i : Fin t, √(((B i.succ).card : ℝ) / Fintype.card V + G.walkLambda ^ 2)) ∧
    ∀ (B : Finset V) (lam' : ℝ), G.walkLambda ≤ lam' →
      ((Finset.univ.filter fun p : V × (Fin t → L) =>
          ∀ i : Fin (t + 1), G.walkEnd p.1 ((List.ofFn p.2).take i) ∈ B).card : ℝ) /
          Fintype.card (V × (Fin t → L)) ≤
        ((B.card : ℝ) / Fintype.card V + lam' ^ 2) ^ (((t : ℝ) + 1) / 2) := by
  have main : ∀ B : Fin (t + 1) → Finset V,
      ((Finset.univ.filter fun p : V × (Fin t → L) =>
          ∀ i : Fin (t + 1), G.walkEnd p.1 ((List.ofFn p.2).take i) ∈ B i).card : ℝ) /
          Fintype.card (V × (Fin t → L)) ≤
        √(((B 0).card : ℝ) / Fintype.card V) *
          ∏ i : Fin t, √(((B i.succ).card : ℝ) / Fintype.card V + G.walkLambda ^ 2) := by
    intro B
    rw [prob_eq G t B (by exact_mod_cast Fintype.card_ne_zero)]
    have h1 := sq_expect_le (B 0) (G.stay t B) (stay_eq_zero G t B)
    have h2 := stay_sq_le G t B
    have hβ : (0 : ℝ) ≤ ((B 0).card : ℝ) / Fintype.card V := by positivity
    have h3 : (𝔼 v, G.stay t B v) ^ 2 ≤ ((B 0).card : ℝ) / Fintype.card V *
        ∏ i : Fin t, (((B i.succ).card : ℝ) / Fintype.card V + G.walkLambda ^ 2) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hβ)
    refine (le_abs_self _).trans ((Real.abs_le_sqrt h3).trans_eq ?_)
    rw [Real.sqrt_mul hβ, Real.sqrt_prod _ fun _ _ => by positivity]
  refine ⟨main, fun B lam' hlam => ?_⟩
  have hl0 : 0 ≤ G.walkLambda := G.walkLambda_mem_unitInterval.1
  have hsq : G.walkLambda ^ 2 ≤ lam' ^ 2 := pow_le_pow_left₀ hl0 hlam 2
  set β : ℝ := (B.card : ℝ) / Fintype.card V with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hx : 0 ≤ β + lam' ^ 2 := by positivity
  refine (main fun _ => B).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hβ]
  calc √β * √(β + G.walkLambda ^ 2) ^ t
      ≤ √(β + lam' ^ 2) * √(β + lam' ^ 2) ^ t := by
        apply mul_le_mul (Real.sqrt_le_sqrt (by nlinarith))
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith)) t)
          (by positivity) (Real.sqrt_nonneg _)
    _ = (β + lam' ^ 2) ^ (((t : ℝ) + 1) / 2) := by
        rw [← pow_succ', Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
        congr 1
        push_cast
        ring

end MathlibExt.Combinatorics.RotationMap
