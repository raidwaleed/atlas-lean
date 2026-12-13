/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.ListDecodingSingletonComplete
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for `MathlibExt.Combinatorics.Coding.ListDecoding.generalizedSingletonBounds`
-/

open Cslib.CodingTheory Filter
open MathlibExt.Combinatorics.Coding.ListDecoding

namespace CSLibExtTest.Coding.ListDecodingSingleton

/-- The length-$n$ binary repetition code $\{0^n, 1^n\}$. -/
private def repCode (n : ℕ) : Finset (Fin n → ZMod 2) :=
  {fun _ ↦ 0, fun _ ↦ 1}

private lemma repCode_card {n : ℕ} (hn : 0 < n) : (repCode n).card = 2 := by
  rw [repCode, Finset.card_pair]
  intro h
  have := congr_fun h ⟨0, hn⟩
  norm_num at this

private lemma repCode_isListDecodable {n e : ℕ} (h2e : 2 * e < n) :
    IsListDecodable (repCode n) e 1 := by
  intro y
  by_contra hgt
  push Not at hgt
  have hsub : (repCode n).filter (fun c ↦ hammingDist y c ≤ e) = repCode n := by
    refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
    have hcard : (repCode n).card = 2 := repCode_card (by omega)
    omega
  have h0 : hammingDist y (fun _ ↦ 0) ≤ e := by
    have hmem : (fun _ : Fin n ↦ (0 : ZMod 2)) ∈ (repCode n).filter (fun c ↦ hammingDist y c ≤ e) :=
      hsub.symm ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_filter.mp hmem).2
  have h1 : hammingDist y (fun _ ↦ 1) ≤ e := by
    have hmem : (fun _ : Fin n ↦ (1 : ZMod 2)) ∈ (repCode n).filter (fun c ↦ hammingDist y c ≤ e) :=
      hsub.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (Finset.mem_filter.mp hmem).2
  have htri : hammingDist (fun _ : Fin n ↦ (0 : ZMod 2)) (fun _ ↦ 1) ≤
      hammingDist (fun _ ↦ 0) y + hammingDist y (fun _ ↦ 1) := hammingDist_triangle _ _ _
  have h01 : hammingDist (fun _ : Fin n ↦ (0 : ZMod 2)) (fun _ ↦ 1) = n := by
    simp [hammingDist]
  rw [h01, hammingDist_comm] at htri
  omega

/-- Positive nonzero test (all 3 conjuncts):
* Finite bound (tight): the binary repetition code of length $3$ is $(1, 1)$-list-decodable
  and satisfies $|C| = 2 \le 1 \cdot 2^{3 - 2} = 2$.
* Linear bound (tight): the ternary repetition code of length $3$ over $\mathbb{F}_3$
  ($q = 3 > L = 1$) has dimension $1 \le 3 - 2 = 1$.
* Asymptotic bound: for the binary repetition code family at $\rho = 1/3$, $L = 1$,
  $\delta = 1/10$, eventually $1/3 \le (1/2)(1 - \log_2 |C_n| / n) + 1/10$. -/
example :
    (repCode 3).card ≤ 1 * Fintype.card (ZMod 2) ^ (3 - (1 + 1) * 1 / 1) ∧
    (∃ C : LinearCode (ZMod 3) (Fin 3),
      Module.finrank (ZMod 3) C = 1 ∧ Module.finrank (ZMod 3) C ≤ 3 - (1 + 1) * 1 / 1) ∧
    (∀ᶠ n in atTop,
      (1 / 3 : ℝ) ≤ (1 : ℝ) / (1 + 1) *
        (1 - Real.logb (Fintype.card (ZMod 2)) (repCode n).card / n) + 1 / 10) := by
  obtain ⟨hfin, hlin, hasymp⟩ := generalizedSingletonBounds 1 (by omega)
  refine ⟨hfin (ZMod 2) 3 1 (repCode 3) (repCode_isListDecodable (by omega)) (by omega), ?_, ?_⟩
  · classical
    let v : Fin 3 → ZMod 3 := fun _ ↦ 1
    let C : LinearCode (ZMod 3) (Fin 3) := Submodule.span (ZMod 3) {v}
    have hv : v ≠ 0 := fun h ↦ by
      have := congr_fun h 0
      norm_num [v] at this
    have hdim : Module.finrank (ZMod 3) C = 1 := finrank_span_singleton hv
    have hld : IsListDecodable (Finset.univ.filter (· ∈ C)) 1 1 := by
      intro y
      by_contra hgt
      push Not at hgt
      obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp hgt
      have h1mem : c₁ ∈ C := (Finset.mem_filter.mp (Finset.mem_filter.mp hc₁).1).2
      have h2mem : c₂ ∈ C := (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1).2
      have hd1 : hammingDist y c₁ ≤ 1 := (Finset.mem_filter.mp hc₁).2
      have hd2 : hammingDist y c₂ ≤ 1 := (Finset.mem_filter.mp hc₂).2
      obtain ⟨a₁, rfl⟩ := Submodule.mem_span_singleton.mp h1mem
      obtain ⟨a₂, rfl⟩ := Submodule.mem_span_singleton.mp h2mem
      have ha : a₁ ≠ a₂ := fun h ↦ hne (by simp [h])
      have hd12 : hammingDist (a₁ • v) (a₂ • v) = 3 := by
        simp [hammingDist, v, ha]
      have htri := hammingDist_triangle (a₁ • v) y (a₂ • v)
      rw [hd12, hammingDist_comm (a₁ • v) y] at htri
      omega
    exact ⟨C, hdim, hlin (ZMod 3) 3 1 C (by decide) hld (by omega)⟩
  · have h := hasymp (ZMod 2) (1 / 3) repCode (by decide) (by norm_num) (by norm_num) (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hfloor : ⌊(1 / 3 : ℝ) * (n : ℝ)⌋₊ ≤ n / 3 := by
        refine Nat.le_of_lt_succ ((Nat.floor_lt (by positivity)).mpr ?_)
        have h3 : (n : ℝ) < ((n / 3 + 1 : ℕ) : ℝ) * 3 := by
          have : n < (n / 3 + 1) * 3 := by omega
          exact_mod_cast this
        linarith
      refine ⟨⟨fun _ ↦ 0, Finset.mem_insert_self _ _⟩,
        repCode_isListDecodable (by omega), by omega⟩) (1 / 10) (by norm_num)
    simpa using h

/-- Genuine negative boundary test: at $q = L = 2$ and $n = e = 1$, the full binary linear code
is $(1, 2)$-list-decodable and satisfies $\lfloor (L + 1) e / L \rfloor = 1 \le n$, yet its
dimension $1$ exceeds $n - \lfloor (L + 1) e / L \rfloor = 0$. Thus $L < |F|$ cannot be dropped. -/
example :
    IsListDecodable (Finset.univ : Finset (Fin 1 → ZMod 2)) 1 2 ∧
    (2 + 1) * 1 / 2 ≤ 1 ∧
    ¬ Module.finrank (ZMod 2) (⊤ : LinearCode (ZMod 2) (Fin 1)) ≤ 1 - (2 + 1) * 1 / 2 := by
  refine ⟨?_, by omega, ?_⟩
  · intro y
    calc
      _ ≤ (Finset.univ : Finset (Fin 1 → ZMod 2)).card := Finset.card_filter_le ..
      _ = 2 := by decide
  · simp [finrank_top]

end CSLibExtTest.Coding.ListDecodingSingleton
