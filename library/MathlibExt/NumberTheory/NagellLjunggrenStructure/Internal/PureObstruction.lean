/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PureNorm
public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PureTails
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PureHeightBounds
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PureNormBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

variable {ι K : Type*} [Field K] [NumberField K] [Fintype ι]

-- First apply the norm to the value, then to the first nonzero coefficient.
public theorem series_obstruction {p d l X W s J M : ℕ} (hl : 3 ≤ l) (hX : l ^ (3 * p ^ 2) < X)
    (hx : 4 ≤ X) (hW : W ^ l ≤ X ^ d) (hw : 0 < W) (hs : 4 ≤ s)
    (hd : 28 ≤ d) (hd' : d ≤ 2 * s ^ 2) (hc : Fintype.card ι = d)
    (σ : ι ≃ (K →+* ℂ)) (S : Finset ι) (hS : 2 * s ≤ S.card) (hM : 2 * d ≤ M)
    (hMs : 8 * s * M ≤ 3 * p ^ 2)
    (hgap : 60 * d * (l * J + l / 2 * d) + l * d ^ 2 ≤ 60 * l * S.card * M)
    (f : ℕ → K) (Z : K) (hzero : ∀ n < M, f n = 0) (hne : ∃ n < 2 * M, f n ≠ 0)
    (hfi : ∀ n, IsIntegral ℤ ((l : K) ^ (n + n / 2) * f n))
    (hfb : ∀ (τ : K →+* ℂ) n, ‖τ (f n)‖ ≤ (↑(2 * M * (d * l ^ (3 * M)) : ℕ) : ℝ) * 2 ^ (n + d))
    (hzi : IsIntegral ℤ ((↑(W ^ (l / 2) * X ^ J : ℕ) : K) * Z))
    (hzb : ∀ τ : K →+* ℂ, ‖τ Z‖ ≤ (↑(2 * M * (d * l ^ (3 * M)) : ℕ) : ℝ))
    (hzs : ∀ k ∈ S, HasSum (fun n ↦ σ k (f n) * (X : ℂ)⁻¹ ^ n) (σ k Z)) : False := by
  classical
  let T := 2 * M * (d * l ^ (3 * M))
  let B := (T : ℝ) * 2 ^ d
  let H := l ^ (5 * M)
  have hb : 0 ≤ B := by unfold B; positivity
  have hfn (k : ι) (n : ℕ) : ‖σ k (f n)‖ ≤ B * 2 ^ n := by
    refine (hfb (σ k) n).trans_eq ?_
    unfold B
    rw [add_comm n d, pow_add, mul_assoc (T : ℝ)]
  have hroom (v : ℕ) (hv : v ≤ 2 * M) : 2 * B * 2 ^ v ≤ (H : ℝ) := by
    calc
      _ = 2 * (T : ℝ) * 2 ^ (v + d) := by unfold B; rw [pow_add]; ring
      _ ≤ 4 * (T : ℝ) * 2 ^ (2 * M + d) := by gcongr <;> norm_num
      _ ≤ _ := by exact_mod_cast tail_room hd hM hl
  have hZ : Z = 0 := by
    apply vanish_scaled (n := M) (B := H) σ S (by positivity) hzi
    · intro k
      refine (hzb (σ k)).trans ?_
      change (T : ℝ) ≤ H
      have hTH : T ≤ H := by
        calc
          T ≤ 4 * T := by omega
          _ ≤ 4 * T * 2 ^ (2 * M + d) := Nat.le_mul_of_pos_right _ (by positivity)
          _ ≤ _ := tail_room hd hM hl
      exact_mod_cast hTH
    · intro k hk
      exact (sum_bound hx hb (hfn k) (hzs k hk)
        (fun i hi ↦ by rw [hzero i hi, map_zero])).trans (hroom M (by omega))
    · rw [hc]
      exact first_norm_bound hd hs hl hX hW hMs hgap
  let n := Nat.find hne
  obtain ⟨hn, hn0⟩ := (show n < 2 * M ∧ f n ≠ 0 from Nat.find_spec hne)
  have hbefore (i : ℕ) (hi : i < n) : f i = 0 := by
    by_contra h
    exact Nat.find_min hne hi ⟨hi.trans hn, h⟩
  apply hn0
  apply vanish_scaled (C := l ^ (n + n / 2)) (n := 1) (B := H) σ S (by positivity)
    (by rw [Nat.cast_pow]; exact hfi n)
  · intro k
    exact (hfn k n).trans ((by nlinarith [show 0 ≤ B * 2 ^ n by positivity] :
      B * 2 ^ n ≤ 2 * B * 2 ^ n).trans (hroom n hn.le))
  · intro k hk
    have hsum := hzs k hk
    rw [hZ, map_zero] at hsum
    rw [pow_one]
    exact (first_bound hx hb (hfn k) hsum
      (fun i hi ↦ by rw [hbefore i hi, map_zero])).trans (hroom (n + 1) hn)
  · rw [hc]
    exact second_norm_bound hd' hs hl hX hS hMs hn

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
