/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.RidgePoisson

open RidgePoisson Set Filter
open scoped Topology

variable {n m : ℕ}

-- No bins, with a fixed penalty that need not vanish identically.
example (D : E n →L[ℝ] E m) :
    IsMinOn (ridge (0 : E n →L[ℝ] E 0) D 0 0 1) (cone n) 0 :=
  (strongConvex_and_unique_minimum 0 D 0 0 1 (fun _ _ _ => le_rfl)
    (fun i => Fin.elim0 i) (fun _ => le_rfl) one_pos).2.2.1 rfl

-- A singleton feasible set, one bin of mean one, and a nontrivial factorial constant.
example : -Real.log (Real.exp (-1) / 2) = 1 + Real.log 2 := by
  let b : E 1 := WithLp.toLp 2 fun _ => 1
  let N : E 1 := WithLp.toLp 2 fun _ => 2
  have h := strongConvex_and_unique_minimum (0 : E 0 →L[ℝ] E 1) (0 : E 0 →L[ℝ] E 0) b N 1
    (fun _ _ _ => le_rfl) (fun _ => one_pos) (fun _ => zero_le_two) one_pos
  have hz := h.2.2.2.1 rfl
  have ht := h.2.2.2.2 (fun _ => 2) (fun _ => by simp [N]) 0 (by rw [hz]; exact rfl)
  norm_num [b, N, Nat.factorial] at ht
  exact ht

-- A unit response, offset two, and ridge parameter two give the factor 1/4.
example (N N' x y : E 1) (hN : N ∈ cone 1) (hN' : N' ∈ cone 1) (hx : x ∈ cone 1)
    (hy : y ∈ cone 1) (b : E 1) (hb : ∀ i, b i = 2)
    (hmin : IsMinOn (ridge (ContinuousLinearMap.id ℝ _) (0 : E 1 →L[ℝ] E 0) b N 2) (cone 1) x)
    (hmin' : IsMinOn (ridge (ContinuousLinearMap.id ℝ _) (0 : E 1 →L[ℝ] E 0) b N' 2) (cone 1) y) :
    ‖x - y‖ ≤ 1 / 4 * ‖N - N'‖ := by
  have h := sensitivity_and_least_norm_limit (ContinuousLinearMap.id ℝ _) (0 : E 1 →L[ℝ] E 0)
    b (fun _ h => h) (fun i => by rw [hb]; exact zero_lt_two)
  have hxy := h.1 N N' 2 x y hN hN' zero_lt_two hx hy hmin hmin'
  simpa [hb, ContinuousLinearMap.norm_id, show (2 : ℝ) * 2 = 4 by norm_num] using hxy

-- With zero response and zero fixed penalty every feasible point minimizes the cost.
example (b : E 1) (hb : ∀ i, 0 < b i) (f : ℝ → E n)
    (hf : ∀ l > 0, f l ∈ cone n ∧
      IsMinOn (ridge 0 (0 : E n →L[ℝ] E 0) b 0 l) (cone n) (f l)) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  have h := sensitivity_and_least_norm_limit 0 (0 : E n →L[ℝ] E 0) b (fun _ _ _ => le_rfl) hb
  have hz : (0 : E n) ∈ cone n ∧ IsMinOn (cost 0 (0 : E n →L[ℝ] E 0) b 0) (cone n) 0 :=
    ⟨fun _ => le_rfl, isMinOn_iff.mpr fun _ _ => by simp [cost]⟩
  obtain ⟨u, _, hleast, _, hlim⟩ := h.2 0 (fun _ => le_rfl) ⟨0, hz⟩
  have hu : u = 0 := by simpa using hleast 0 hz
  exact hu ▸ hlim f hf
