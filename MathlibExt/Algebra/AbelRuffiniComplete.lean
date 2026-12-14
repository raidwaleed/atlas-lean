/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
the `abel_ruffini` statement below is taken verbatim from
leanprover/lean-eval at commit 38361be884302c7edce1908c4aef8296eb2cb27e,
module `LeanEval.Algebra.AbelRuffini` (manifest
`manifests/problems/abel_ruffini.toml`, statement revision 1, submitter
Kim Morrison), which is distributed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.AbelRuffini
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Abel–Ruffini theorem

This module proves `abel_ruffini`: for $n \ge 1$, every complex root of every degree-$n$
polynomial over $\mathbb{Q}$ belongs to `solvableByRad ℚ ℂ` if and only if $n \le 4$.

- For $n \le 4$, we prove closure under roots of degree-$1$, $2$, $3$, and $4$ polynomials over
  `solvableByRad ℚ ℂ` directly via linear, quadratic, Cardano (cubic), and Ferrari (quartic)
  reductions using algebraic closure of $\mathbb{C}$.
- For $n \ge 5$, we exhibit the Eisenstein-irreducible quintic
  $q(X) = X^5 - 4X + 2 \in \mathbb{Q}[X]$,
  show it has at least $2$ and at most $4$ real roots (IVT on $[-2, 0], [0, 1]$ and Newton's
  sum-of-squares identity $\sum r_i^2 = 0$), deduce $\operatorname{Gal}(q) \cong S_5$ via
  `Polynomial.Gal.galActionHom_bijective_of_prime_degree'`, obtain a complex root
  $x \notin \mathrm{solvableByRad}\,\mathbb{Q}\,\mathbb{C}$ via `isSolvable_gal_of_irreducible`,
  and pad to degree $n$ with $q(X) \cdot X^{n - 5}$.

Source: P. Ruffini (1799), N. H. Abel (1824), É. Galois (1832); Wiedijk #16.
-/

@[expose] public section

namespace MathlibExt.Algebra.AbelRuffiniWanted

open Polynomial

/-! ### Part 1: Solvability by radicals for degrees `1` through `4` -/

private lemma rad_mem_of_sq {x : ℂ} (hx : x ^ 2 ∈ solvableByRad ℚ ℂ) :
    x ∈ solvableByRad ℚ ℂ :=
  solvableByRad.rad_mem (by decide) hx

private lemma rad_mem_of_cube {x : ℂ} (hx : x ^ 3 ∈ solvableByRad ℚ ℂ) :
    x ∈ solvableByRad ℚ ℂ :=
  solvableByRad.rad_mem (by decide) hx

private lemma rat_cast_mem (q : ℚ) : (q : ℂ) ∈ solvableByRad ℚ ℂ :=
  algebraMap_mem (solvableByRad ℚ ℂ) q

private lemma nat_cast_mem (n : ℕ) : (n : ℂ) ∈ solvableByRad ℚ ℂ := by
  exact_mod_cast rat_cast_mem n

private lemma mem_solvableByRad_of_deg1 {a b x : ℂ}
    (ha : a ∈ solvableByRad ℚ ℂ) (hb : b ∈ solvableByRad ℚ ℂ) (ha0 : a ≠ 0)
    (h : a * x + b = 0) : x ∈ solvableByRad ℚ ℂ := by
  have hx : x = -b / a := by
    rw [eq_div_iff ha0]
    linear_combination h
  rw [hx]
  exact div_mem (neg_mem hb) ha

private lemma mem_solvableByRad_of_deg2 {a b c x : ℂ}
    (ha : a ∈ solvableByRad ℚ ℂ) (hb : b ∈ solvableByRad ℚ ℂ) (hc : c ∈ solvableByRad ℚ ℂ)
    (ha0 : a ≠ 0) (h : a * x ^ 2 + b * x + c = 0) : x ∈ solvableByRad ℚ ℂ := by
  have h2a0 : (2 : ℂ) * a ≠ 0 := mul_ne_zero (by norm_num) ha0
  have hsq : (x + b / (2 * a)) ^ 2 = (b ^ 2 - 4 * a * c) / (4 * a ^ 2) := by
    have h1 : (x + b / (2 * a)) ^ 2 * (4 * a ^ 2) = b ^ 2 - 4 * a * c := by
      have hba : b / (2 * a) * (2 * a) = b := div_mul_cancel₀ b h2a0
      calc
        (x + b / (2 * a)) ^ 2 * (4 * a ^ 2)
            = (2 * a * x + b / (2 * a) * (2 * a)) ^ 2 := by ring
        _ = (2 * a * x + b) ^ 2 := by rw [hba]
        _ = 4 * a * (a * x ^ 2 + b * x + c) + (b ^ 2 - 4 * a * c) := by ring
        _ = b ^ 2 - 4 * a * c := by rw [h]; ring
    rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha0))]
    exact h1
  have hsq_mem : (x + b / (2 * a)) ^ 2 ∈ solvableByRad ℚ ℂ := by
    rw [hsq]
    exact div_mem
      (sub_mem (pow_mem hb 2) (mul_mem (mul_mem (nat_cast_mem 4) ha) hc))
      (mul_mem (nat_cast_mem 4) (pow_mem ha 2))
  have hsum_mem : x + b / (2 * a) ∈ solvableByRad ℚ ℂ := rad_mem_of_sq hsq_mem
  have hshift_mem : b / (2 * a) ∈ solvableByRad ℚ ℂ :=
    div_mem hb (mul_mem (nat_cast_mem 2) ha)
  simpa using sub_mem hsum_mem hshift_mem

private lemma exists_complex_quad_root (b c : ℂ) : ∃ u : ℂ, u ^ 2 + b * u + c = 0 := by
  let f : ℂ[X] := X ^ 2 + C b * X + C c
  have hdeg : f.degree ≠ 0 := by
    have hnat : f.natDegree = 2 := by
      have h1 : (C b * X + C c : ℂ[X]).natDegree < (X ^ 2 : ℂ[X]).natDegree := by
        rw [natDegree_X_pow]
        calc (C b * X + C c).natDegree
            ≤ max (C b * X).natDegree (C c).natDegree := natDegree_add_le _ _
          _ ≤ max 1 0 := max_le_max ((natDegree_C_mul_le b _).trans (by simp)) (by simp)
          _ < 2 := by decide
      have h2 : f = X ^ 2 + (C b * X + C c) := by simp only [f, add_assoc]
      rw [h2, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]
    intro h0
    have := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root f hdeg
  refine ⟨u, ?_⟩
  simpa [f, eval_add, eval_mul, eval_pow, eval_X, eval_C] using hu

private lemma exists_complex_cubic_root (a b c d : ℂ) (ha : a ≠ 0) :
    ∃ u : ℂ, a * u ^ 3 + b * u ^ 2 + c * u + d = 0 := by
  let f : ℂ[X] := C a * X ^ 3 + C b * X ^ 2 + C c * X + C d
  have hnat : f.natDegree = 3 := by
    have hlead : (C a * X ^ 3 : ℂ[X]).natDegree = 3 := by
      rw [natDegree_C_mul ha, natDegree_X_pow]
    have hlt : (C b * X ^ 2 + C c * X + C d : ℂ[X]).natDegree < (C a * X ^ 3 : ℂ[X]).natDegree := by
      rw [hlead]
      calc (C b * X ^ 2 + C c * X + C d).natDegree
          ≤ max (C b * X ^ 2 + C c * X).natDegree (C d).natDegree := natDegree_add_le _ _
        _ ≤ max (max (C b * X ^ 2).natDegree (C c * X).natDegree) 0 :=
            max_le_max (natDegree_add_le _ _) (by simp)
        _ ≤ max (max 2 1) 0 := by
            gcongr
            · exact (natDegree_C_mul_le b _).trans (by simp)
            · exact (natDegree_C_mul_le c _).trans (by simp)
        _ < 3 := by decide
    have hsplit : f = C a * X ^ 3 + (C b * X ^ 2 + C c * X + C d) := by
      simp only [f, add_assoc]
    rw [hsplit, natDegree_add_eq_left_of_natDegree_lt hlt, hlead]
  have hdeg : f.degree ≠ 0 := by
    intro h0
    have := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root f hdeg
  refine ⟨u, ?_⟩
  simpa [f, eval_add, eval_mul, eval_pow, eval_X, eval_C] using hu

private lemma mem_solvableByRad_of_depressed_deg3 {p q y : ℂ}
    (hp : p ∈ solvableByRad ℚ ℂ) (hq : q ∈ solvableByRad ℚ ℂ)
    (h : y ^ 3 + p * y + q = 0) : y ∈ solvableByRad ℚ ℂ := by
  by_cases hp0 : p = 0
  · subst hp0
    have hy3 : y ^ 3 = -q := by linear_combination h
    exact rad_mem_of_cube (hy3 ▸ neg_mem hq)
  · obtain ⟨u, hu⟩ := exists_complex_quad_root (-y) (-p / 3)
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0] at hu
      have : p = 0 := by
        have : -p / 3 = 0 := by simpa using hu
        exact neg_eq_zero.mp ((div_eq_zero_iff.mp this).resolve_right (by norm_num))
      exact hp0 this
    have hyu : y = u - p / (3 * u) := by
      have h3u : (3 : ℂ) * u ≠ 0 := mul_ne_zero (by norm_num) hu0
      have hmul : y * (3 * u) = (u - p / (3 * u)) * (3 * u) := by
        rw [sub_mul, div_mul_cancel₀ _ h3u]
        linear_combination -3 * hu
      exact mul_right_cancel₀ h3u hmul
    have hquad : (1 : ℂ) * (u ^ 3) ^ 2 + q * (u ^ 3) + (-p ^ 3 / 27) = 0 := by
      have h3u : (3 : ℂ) * u ≠ 0 := mul_ne_zero (by norm_num) hu0
      have hmul : 27 * u ^ 3 * (y ^ 3 + p * y + q) = 0 := by rw [h, mul_zero]
      rw [hyu] at hmul
      have hdiv : p / (3 * u) * (3 * u) = p := div_mul_cancel₀ p h3u
      have halg : 27 * u ^ 3 * ((u - p / (3 * u)) ^ 3 + p * (u - p / (3 * u)) + q) =
          27 * ((u ^ 3) ^ 2 + q * u ^ 3 - p ^ 3 / 27) := by
        have h1 : 3 * u * (u - p / (3 * u)) = 3 * u ^ 2 - p := by
          calc 3 * u * (u - p / (3 * u))
              = 3 * u ^ 2 - p / (3 * u) * (3 * u) := by ring
            _ = 3 * u ^ 2 - p := by rw [hdiv]
        calc
          27 * u ^ 3 * ((u - p / (3 * u)) ^ 3 + p * (u - p / (3 * u)) + q)
              = (3 * u * (u - p / (3 * u))) ^ 3 +
                  9 * u ^ 2 * p * (3 * u * (u - p / (3 * u))) + 27 * u ^ 3 * q := by ring
          _ = (3 * u ^ 2 - p) ^ 3 + 9 * u ^ 2 * p * (3 * u ^ 2 - p) + 27 * u ^ 3 * q := by
              rw [h1]
          _ = 27 * ((u ^ 3) ^ 2 + q * u ^ 3 - p ^ 3 / 27) := by ring
      rw [halg] at hmul
      linear_combination (1 / 27 : ℂ) * hmul
    have hu3_mem : u ^ 3 ∈ solvableByRad ℚ ℂ :=
      mem_solvableByRad_of_deg2 (one_mem _) hq
        (div_mem (neg_mem (pow_mem hp 3)) (nat_cast_mem 27)) one_ne_zero hquad
    have hu_mem : u ∈ solvableByRad ℚ ℂ := rad_mem_of_cube hu3_mem
    rw [hyu]
    exact sub_mem hu_mem (div_mem hp (mul_mem (nat_cast_mem 3) hu_mem))

private lemma mem_solvableByRad_of_deg3 {a b c d x : ℂ}
    (ha : a ∈ solvableByRad ℚ ℂ) (hb : b ∈ solvableByRad ℚ ℂ)
    (hc : c ∈ solvableByRad ℚ ℂ) (hd : d ∈ solvableByRad ℚ ℂ) (ha0 : a ≠ 0)
    (h : a * x ^ 3 + b * x ^ 2 + c * x + d = 0) : x ∈ solvableByRad ℚ ℂ := by
  let s : ℂ := b / (3 * a)
  let y : ℂ := x + s
  let p : ℂ := (3 * a * c - b ^ 2) / (3 * a ^ 2)
  let q : ℂ := (2 * b ^ 3 - 9 * a * b * c + 27 * a ^ 2 * d) / (27 * a ^ 3)
  have hdep : y ^ 3 + p * y + q = 0 := by
    have h3a : (3 : ℂ) * a ≠ 0 := mul_ne_zero (by norm_num) ha0
    have h27a3 : (27 : ℂ) * a ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 ha0)
    have hs : 3 * a * s = b := by
      dsimp only [s]; rw [mul_comm, div_mul_cancel₀ _ h3a]
    have hmul : 27 * a ^ 3 * (y ^ 3 + p * y + q) = 0 := by
      have hp' : 27 * a ^ 3 * p = 9 * a * (3 * a * c - b ^ 2) := by
        dsimp only [p]
        have h3a2 : (3 : ℂ) * a ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 ha0)
        calc 27 * a ^ 3 * ((3 * a * c - b ^ 2) / (3 * a ^ 2))
            = 9 * a * ((3 * a * c - b ^ 2) / (3 * a ^ 2) * (3 * a ^ 2)) := by ring
          _ = 9 * a * (3 * a * c - b ^ 2) := by rw [div_mul_cancel₀ _ h3a2]
      have hq' : 27 * a ^ 3 * q = 2 * b ^ 3 - 9 * a * b * c + 27 * a ^ 2 * d := by
        dsimp only [q]; rw [mul_comm, div_mul_cancel₀ _ h27a3]
      calc
        27 * a ^ 3 * (y ^ 3 + p * y + q)
            = (3 * a * x + 3 * a * s) ^ 3 +
                (27 * a ^ 3 * p) * y + 27 * a ^ 3 * q := by dsimp only [y]; ring
        _ = (3 * a * x + b) ^ 3 +
              (3 * a * c - b ^ 2) * (3 * (3 * a * x + 3 * a * s)) +
              (2 * b ^ 3 - 9 * a * b * c + 27 * a ^ 2 * d) := by
            rw [hs, hp', hq']; dsimp only [y]; linear_combination (3 * a * c - b ^ 2) * (3 * hs)
        _ = (3 * a * x + b) ^ 3 + (3 * a * c - b ^ 2) * (3 * (3 * a * x + b)) +
              (2 * b ^ 3 - 9 * a * b * c + 27 * a ^ 2 * d) := by rw [hs]
        _ = 27 * a ^ 2 * (a * x ^ 3 + b * x ^ 2 + c * x + d) := by ring
        _ = 0 := by rw [h, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left h27a3
  have hp_mem : p ∈ solvableByRad ℚ ℂ :=
    div_mem (sub_mem (mul_mem (mul_mem (nat_cast_mem 3) ha) hc) (pow_mem hb 2))
      (mul_mem (nat_cast_mem 3) (pow_mem ha 2))
  have hq_mem : q ∈ solvableByRad ℚ ℂ :=
    div_mem
      (add_mem
        (sub_mem (mul_mem (nat_cast_mem 2) (pow_mem hb 3))
          (mul_mem (mul_mem (mul_mem (nat_cast_mem 9) ha) hb) hc))
        (mul_mem (mul_mem (nat_cast_mem 27) (pow_mem ha 2)) hd))
      (mul_mem (nat_cast_mem 27) (pow_mem ha 3))
  have hy_mem : y ∈ solvableByRad ℚ ℂ := mem_solvableByRad_of_depressed_deg3 hp_mem hq_mem hdep
  have hs_mem : s ∈ solvableByRad ℚ ℂ := div_mem hb (mul_mem (nat_cast_mem 3) ha)
  simpa [y] using sub_mem hy_mem hs_mem

private lemma mem_solvableByRad_of_depressed_deg4 {p q r y : ℂ}
    (hp : p ∈ solvableByRad ℚ ℂ) (hq : q ∈ solvableByRad ℚ ℂ) (hr : r ∈ solvableByRad ℚ ℂ)
    (h : y ^ 4 + p * y ^ 2 + q * y + r = 0) : y ∈ solvableByRad ℚ ℂ := by
  obtain ⟨m, hm⟩ := exists_complex_cubic_root 8 (8 * p) (2 * p ^ 2 - 8 * r) (-(q ^ 2))
    (by norm_num)
  have hm_mem : m ∈ solvableByRad ℚ ℂ :=
    mem_solvableByRad_of_deg3 (nat_cast_mem 8) (mul_mem (nat_cast_mem 8) hp)
      (sub_mem (mul_mem (nat_cast_mem 2) (pow_mem hp 2)) (mul_mem (nat_cast_mem 8) hr))
      (neg_mem (pow_mem hq 2)) (by norm_num) hm
  by_cases hm0 : m = 0
  · subst hm0
    have hq0 : q = 0 := by
      have : -(q ^ 2) = 0 := by simpa using hm
      exact sq_eq_zero_iff.mp (neg_eq_zero.mp this)
    subst hq0
    have hquad : (1 : ℂ) * (y ^ 2) ^ 2 + p * (y ^ 2) + r = 0 := by linear_combination h
    exact rad_mem_of_sq (mem_solvableByRad_of_deg2 (one_mem _) hp hr one_ne_zero hquad)
  · obtain ⟨α, hα_eq⟩ := exists_complex_quad_root 0 (-(2 * m))
    have hα2 : α ^ 2 = 2 * m := by linear_combination hα_eq
    have hα_mem : α ∈ solvableByRad ℚ ℂ :=
      rad_mem_of_sq (hα2 ▸ mul_mem (nat_cast_mem 2) hm_mem)
    have hα0 : α ≠ 0 := by
      intro h0
      rw [h0] at hα2
      exact hm0 (by linear_combination -hα2 / 2)
    have hsq_eq : (y ^ 2 + p / 2 + m) ^ 2 = (α * y - q / (2 * α)) ^ 2 := by
      have h2α : (2 : ℂ) * α ≠ 0 := mul_ne_zero (by norm_num) hα0
      have hq2α : (q / (2 * α)) ^ 2 = q ^ 2 / (8 * m) := by
        rw [div_pow, show (2 * α) ^ 2 = 4 * α ^ 2 by ring, hα2]
        ring
      have h8m : (8 : ℂ) * m ≠ 0 := mul_ne_zero (by norm_num) hm0
      have hq2_eq : q ^ 2 / (8 * m) = m ^ 2 + p * m + p ^ 2 / 4 - r := by
        rw [div_eq_iff h8m]
        linear_combination -hm
      calc
        (y ^ 2 + p / 2 + m) ^ 2
            = (y ^ 4 + p * y ^ 2 + q * y + r) +
                (2 * m * y ^ 2 - q * y + (m ^ 2 + p * m + p ^ 2 / 4 - r)) := by ring
        _ = 2 * m * y ^ 2 - q * y + (m ^ 2 + p * m + p ^ 2 / 4 - r) := by rw [h, zero_add]
        _ = α ^ 2 * y ^ 2 - 2 * α * y * (q / (2 * α)) + (q / (2 * α)) ^ 2 := by
            rw [← hα2, hq2α, hq2_eq]
            have hcancel : 2 * α * y * (q / (2 * α)) = q * y := by
              calc 2 * α * y * (q / (2 * α))
                  = y * (q / (2 * α) * (2 * α)) := by ring
                _ = q * y := by rw [div_mul_cancel₀ _ h2α]; ring
            rw [hcancel]
        _ = (α * y - q / (2 * α)) ^ 2 := by ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
    · have hq1 : (1 : ℂ) * y ^ 2 + (-α) * y + (p / 2 + m + q / (2 * α)) = 0 := by
        linear_combination hpos
      exact mem_solvableByRad_of_deg2 (one_mem _) (neg_mem hα_mem)
        (add_mem (add_mem (div_mem hp (nat_cast_mem 2)) hm_mem)
          (div_mem hq (mul_mem (nat_cast_mem 2) hα_mem)))
        one_ne_zero hq1
    · have hq2 : (1 : ℂ) * y ^ 2 + α * y + (p / 2 + m - q / (2 * α)) = 0 := by
        linear_combination hneg
      exact mem_solvableByRad_of_deg2 (one_mem _) hα_mem
        (sub_mem (add_mem (div_mem hp (nat_cast_mem 2)) hm_mem)
          (div_mem hq (mul_mem (nat_cast_mem 2) hα_mem)))
        one_ne_zero hq2

private lemma mem_solvableByRad_of_deg4 {a b c d e x : ℂ}
    (ha : a ∈ solvableByRad ℚ ℂ) (hb : b ∈ solvableByRad ℚ ℂ)
    (hc : c ∈ solvableByRad ℚ ℂ) (hd : d ∈ solvableByRad ℚ ℂ) (he : e ∈ solvableByRad ℚ ℂ)
    (ha0 : a ≠ 0) (h : a * x ^ 4 + b * x ^ 3 + c * x ^ 2 + d * x + e = 0) :
    x ∈ solvableByRad ℚ ℂ := by
  let s : ℂ := b / (4 * a)
  let y : ℂ := x + s
  let p : ℂ := (8 * a * c - 3 * b ^ 2) / (8 * a ^ 2)
  let q : ℂ := (b ^ 3 - 4 * a * b * c + 8 * a ^ 2 * d) / (8 * a ^ 3)
  let r : ℂ := (-3 * b ^ 4 + 16 * a * b ^ 2 * c - 64 * a ^ 2 * b * d + 256 * a ^ 3 * e) /
    (256 * a ^ 4)
  have hdep : y ^ 4 + p * y ^ 2 + q * y + r = 0 := by
    have h4a : (4 : ℂ) * a ≠ 0 := mul_ne_zero (by norm_num) ha0
    have h8a2 : (8 : ℂ) * a ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 ha0)
    have h8a3 : (8 : ℂ) * a ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 ha0)
    have h256a4 : (256 : ℂ) * a ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 ha0)
    have hs : 4 * a * s = b := by dsimp only [s]; rw [mul_comm, div_mul_cancel₀ _ h4a]
    have hp' : 8 * a ^ 2 * p = 8 * a * c - 3 * b ^ 2 := by
      dsimp only [p]; rw [mul_comm, div_mul_cancel₀ _ h8a2]
    have hq' : 8 * a ^ 3 * q = b ^ 3 - 4 * a * b * c + 8 * a ^ 2 * d := by
      dsimp only [q]; rw [mul_comm, div_mul_cancel₀ _ h8a3]
    have hr' : 256 * a ^ 4 * r =
        -3 * b ^ 4 + 16 * a * b ^ 2 * c - 64 * a ^ 2 * b * d + 256 * a ^ 3 * e := by
      dsimp only [r]; rw [mul_comm, div_mul_cancel₀ _ h256a4]
    have hmul : 256 * a ^ 4 * (y ^ 4 + p * y ^ 2 + q * y + r) = 0 := by
      calc
        256 * a ^ 4 * (y ^ 4 + p * y ^ 2 + q * y + r)
            = (4 * a * x + 4 * a * s) ^ 4 + 2 * (8 * a ^ 2 * p) * (4 * a * x + 4 * a * s) ^ 2 +
                8 * (8 * a ^ 3 * q) * (4 * a * x + 4 * a * s) + 256 * a ^ 4 * r := by
              dsimp only [y]; ring
        _ = (4 * a * x + b) ^ 4 + 2 * (8 * a * c - 3 * b ^ 2) * (4 * a * x + b) ^ 2 +
              8 * (b ^ 3 - 4 * a * b * c + 8 * a ^ 2 * d) * (4 * a * x + b) +
              (-3 * b ^ 4 + 16 * a * b ^ 2 * c - 64 * a ^ 2 * b * d + 256 * a ^ 3 * e) := by
              rw [hs, hp', hq', hr']
        _ = 256 * a ^ 3 * (a * x ^ 4 + b * x ^ 3 + c * x ^ 2 + d * x + e) := by ring
        _ = 0 := by rw [h, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left h256a4
  have hp_mem : p ∈ solvableByRad ℚ ℂ :=
    div_mem (sub_mem (mul_mem (mul_mem (nat_cast_mem 8) ha) hc)
        (mul_mem (nat_cast_mem 3) (pow_mem hb 2)))
      (mul_mem (nat_cast_mem 8) (pow_mem ha 2))
  have hq_mem : q ∈ solvableByRad ℚ ℂ :=
    div_mem
      (add_mem
        (sub_mem (pow_mem hb 3) (mul_mem (mul_mem (mul_mem (nat_cast_mem 4) ha) hb) hc))
        (mul_mem (mul_mem (nat_cast_mem 8) (pow_mem ha 2)) hd))
      (mul_mem (nat_cast_mem 8) (pow_mem ha 3))
  have hr_mem : r ∈ solvableByRad ℚ ℂ :=
    div_mem
      (add_mem
        (sub_mem
          (add_mem (mul_mem (neg_mem (nat_cast_mem 3)) (pow_mem hb 4))
            (mul_mem (mul_mem (mul_mem (nat_cast_mem 16) ha) (pow_mem hb 2)) hc))
          (mul_mem (mul_mem (mul_mem (nat_cast_mem 64) (pow_mem ha 2)) hb) hd))
        (mul_mem (mul_mem (nat_cast_mem 256) (pow_mem ha 3)) he))
      (mul_mem (nat_cast_mem 256) (pow_mem ha 4))
  have hy_mem : y ∈ solvableByRad ℚ ℂ :=
    mem_solvableByRad_of_depressed_deg4 hp_mem hq_mem hr_mem hdep
  have hs_mem : s ∈ solvableByRad ℚ ℂ := div_mem hb (mul_mem (nat_cast_mem 4) ha)
  simpa [y] using sub_mem hy_mem hs_mem

private lemma aeval_rat_eq_sum_range (p : ℚ[X]) (x : ℂ) :
    aeval x p = ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : ℂ) * x ^ i := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def]
  rfl

private lemma solvableByRad_of_natDegree_le_four {p : ℚ[X]} (hp1 : 1 ≤ p.natDegree)
    (hp4 : p.natDegree ≤ 4) {x : ℂ} (hx : aeval x p = 0) : x ∈ solvableByRad ℚ ℂ := by
  have hlead_ne : (p.coeff p.natDegree : ℂ) ≠ 0 := by
    have h0 : p ≠ 0 := fun h => by simp [h] at hp1
    exact_mod_cast leadingCoeff_ne_zero.mpr h0
  rw [aeval_rat_eq_sum_range] at hx
  interval_cases hdeg : p.natDegree
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, mul_one, pow_one] at hx
    exact mem_solvableByRad_of_deg1 (rat_cast_mem (p.coeff 1)) (rat_cast_mem (p.coeff 0))
      hlead_ne (by linear_combination hx)
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, mul_one, pow_one] at hx
    exact mem_solvableByRad_of_deg2 (rat_cast_mem (p.coeff 2)) (rat_cast_mem (p.coeff 1))
      (rat_cast_mem (p.coeff 0)) hlead_ne (by linear_combination hx)
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, mul_one, pow_one] at hx
    exact mem_solvableByRad_of_deg3 (rat_cast_mem (p.coeff 3)) (rat_cast_mem (p.coeff 2))
      (rat_cast_mem (p.coeff 1)) (rat_cast_mem (p.coeff 0)) hlead_ne (by linear_combination hx)
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, mul_one, pow_one] at hx
    exact mem_solvableByRad_of_deg4 (rat_cast_mem (p.coeff 4)) (rat_cast_mem (p.coeff 3))
      (rat_cast_mem (p.coeff 2)) (rat_cast_mem (p.coeff 1)) (rat_cast_mem (p.coeff 0))
      hlead_ne (by linear_combination hx)

/-! ### Part 2: Insolvability of the quintic `X^5 - 4 * X + 2` and degrees `n ≥ 5` -/

private noncomputable def quinticZ : ℤ[X] := X ^ 5 - C 4 * X + C 2
private noncomputable def quinticQ : ℚ[X] := X ^ 5 - C 4 * X + C 2

private lemma quinticQ_eq_map : quinticQ = quinticZ.map (Int.castRingHom ℚ) := by
  simp only [quinticQ, quinticZ, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  norm_num

private lemma quinticZ_natDegree : quinticZ.natDegree = 5 := by
  have h1 : (-C (4 : ℤ) * X + C 2).natDegree < (X ^ 5 : ℤ[X]).natDegree := by
    rw [natDegree_X_pow]
    calc (-C (4 : ℤ) * X + C 2).natDegree
        ≤ max (-C (4 : ℤ) * X).natDegree (C (2 : ℤ)).natDegree := natDegree_add_le _ _
      _ ≤ max 1 0 := by
          gcongr
          · rw [← C_neg]; exact (natDegree_C_mul_le (-4) _).trans (by simp)
          · simp
      _ < 5 := by decide
  have h2 : quinticZ = X ^ 5 + (-C 4 * X + C 2) := by
    simp only [quinticZ]; ring
  rw [h2, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]

private lemma quinticZ_monic : quinticZ.Monic := by
  have h1 : (-C (4 : ℤ) * X + C 2).natDegree < (X ^ 5 : ℤ[X]).natDegree := by
    rw [natDegree_X_pow]
    calc (-C (4 : ℤ) * X + C 2).natDegree
        ≤ max (-C (4 : ℤ) * X).natDegree (C (2 : ℤ)).natDegree := natDegree_add_le _ _
      _ ≤ max 1 0 := by
          gcongr
          · rw [← C_neg]; exact (natDegree_C_mul_le (-4) _).trans (by simp)
          · simp
      _ < 5 := by decide
  have h2 : quinticZ = X ^ 5 + (-C 4 * X + C 2) := by
    simp only [quinticZ]; ring
  rw [h2]
  exact (monic_X_pow 5).add_of_left (degree_lt_degree h1)

private lemma quinticQ_natDegree : quinticQ.natDegree = 5 := by
  rw [quinticQ_eq_map, quinticZ_monic.natDegree_map, quinticZ_natDegree]

private lemma quinticQ_monic : quinticQ.Monic := by
  rw [quinticQ_eq_map]
  exact quinticZ_monic.map _

private lemma quinticQ_irreducible : Irreducible quinticQ := by
  have hirrZ : Irreducible quinticZ := by
    refine Polynomial.irreducible_of_eisenstein_criterion (P := Ideal.span {(2 : ℤ)})
      ?_ ?_ ?_ ?_ ?_ quinticZ_monic.isPrimitive
    · rw [Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)]
      refine ⟨by norm_num, fun h => by rcases Int.isUnit_iff.mp h with h | h <;> omega,
        fun a b hab => ?_⟩
      by_cases ha : (2 : ℤ) ∣ a
      · exact Or.inl ha
      · right
        have ha1 : a % 2 = 1 := by omega
        have hab0 : (a * b) % 2 = 0 := Int.emod_eq_zero_of_dvd hab
        rw [Int.mul_emod, ha1] at hab0
        exact Int.dvd_of_emod_eq_zero (by omega)
    · intro hmem
      rw [quinticZ_monic.leadingCoeff] at hmem
      have h2 : (2 : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp hmem
      omega
    · intro k hk
      have hlt : k < 5 := by
        rw [degree_eq_natDegree quinticZ_monic.ne_zero, quinticZ_natDegree] at hk
        exact_mod_cast hk
      rw [Ideal.mem_span_singleton]
      interval_cases k <;>
        simp [quinticZ, coeff_X_pow, coeff_X]
    · rw [degree_eq_natDegree quinticZ_monic.ne_zero, quinticZ_natDegree]
      decide
    · intro hmem
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
      have hc0 : quinticZ.coeff 0 = 2 := by
        simp [quinticZ, coeff_X_pow]
      rw [hc0] at hmem
      omega
  rw [quinticQ_eq_map]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    quinticZ_monic.isPrimitive).mp hirrZ

private lemma quinticQ_eval_real (x : ℝ) :
    aeval x quinticQ = x ^ 5 - 4 * x + 2 := by
  simp [quinticQ]

private lemma quinticQ_two_real_roots : 2 ≤ Fintype.card (quinticQ.rootSet ℝ) := by
  let f : ℝ → ℝ := fun x => x ^ 5 - 4 * x + 2
  have hf : Continuous f := by fun_prop
  have hr1 : ∃ r₁ ∈ Set.Icc (-2 : ℝ) 0, f r₁ = 0 := by
    have h1 : f (-2) ≤ 0 := by dsimp only [f]; norm_num
    have h2 : 0 ≤ f 0 := by dsimp only [f]; norm_num
    exact intermediate_value_Icc (by norm_num) hf.continuousOn ⟨h1, h2⟩
  have hr2 : ∃ r₂ ∈ Set.Icc (0 : ℝ) 1, f r₂ = 0 := by
    have h1 : f 1 ≤ 0 := by dsimp only [f]; norm_num
    have h2 : 0 ≤ f 0 := by dsimp only [f]; norm_num
    exact intermediate_value_Icc' (by norm_num) hf.continuousOn ⟨h1, h2⟩
  obtain ⟨r₁, hr₁_mem, hr₁_zero⟩ := hr1
  obtain ⟨r₂, hr₂_mem, hr₂_zero⟩ := hr2
  have hne0 : r₁ ≠ 0 := by
    intro h0; rw [h0] at hr₁_zero; dsimp only [f] at hr₁_zero; norm_num at hr₁_zero
  have hne : r₁ ≠ r₂ := by
    intro h; rw [h] at hr₁_mem
    have : r₂ = 0 := le_antisymm hr₁_mem.2 hr₂_mem.1
    exact hne0 (h.trans this)
  have hq0 : quinticQ ≠ 0 := quinticQ_irreducible.ne_zero
  have hmem1 : r₁ ∈ quinticQ.rootSet ℝ := by
    rw [mem_rootSet_of_ne hq0, quinticQ_eval_real]
    exact hr₁_zero
  have hmem2 : r₂ ∈ quinticQ.rootSet ℝ := by
    rw [mem_rootSet_of_ne hq0, quinticQ_eval_real]
    exact hr₂_zero
  have hpair : ({⟨r₁, hmem1⟩, ⟨r₂, hmem2⟩} : Finset (quinticQ.rootSet ℝ)).card = 2 :=
    Finset.card_pair (fun h => hne (congrArg Subtype.val h))
  exact hpair ▸ Finset.card_le_univ _

private lemma quinticQ_card_complex_roots : Fintype.card (quinticQ.rootSet ℂ) = 5 := by
  simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
  rw [Multiset.toFinset_card_of_nodup, ← Splits.natDegree_eq_card_roots, natDegree_map,
    quinticQ_natDegree]
  · exact IsAlgClosed.splits _
  · exact nodup_roots ((separable_map (algebraMap ℚ ℂ)).mpr quinticQ_irreducible.separable)

private lemma quinticQ_real_roots_lt_five : Fintype.card (quinticQ.rootSet ℝ) < 5 := by
  have hle : Fintype.card (quinticQ.rootSet ℝ) ≤ 5 := by
    simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
    calc (quinticQ.map (algebraMap ℚ ℝ)).roots.toFinset.card
        ≤ (quinticQ.map (algebraMap ℚ ℝ)).roots.card := Multiset.toFinset_card_le _
      _ ≤ (quinticQ.map (algebraMap ℚ ℝ)).natDegree := card_roots' _
      _ = 5 := by rw [quinticQ_monic.natDegree_map, quinticQ_natDegree]
  refine lt_of_le_of_ne hle fun hcard5 => ?_
  let qR : ℝ[X] := quinticQ.map (algebraMap ℚ ℝ)
  have hqR_monic : qR.Monic := quinticQ_monic.map _
  have hqR_deg : qR.natDegree = 5 := by rw [quinticQ_monic.natDegree_map, quinticQ_natDegree]
  have hnodup : qR.roots.Nodup :=
    nodup_roots ((separable_map (algebraMap ℚ ℝ)).mpr quinticQ_irreducible.separable)
  have hroots_card : qR.roots.card = qR.natDegree := by
    rw [hqR_deg, ← Multiset.toFinset_card_of_nodup hnodup]
    simpa [qR, rootSet_def] using hcard5
  have hprod : (qR.roots.map fun a => X - C a).prod = qR :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hqR_monic hroots_card
  have hfin : Fintype.card (Fin 5) = Fintype.card (quinticQ.rootSet ℝ) := by
    rw [Fintype.card_fin, hcard5]
  let e : Fin 5 ≃ quinticQ.rootSet ℝ := Fintype.equivOfCardEq hfin
  let r : Fin 5 → ℝ := fun i => (e i).1
  have htoFinset : qR.roots.toFinset = Finset.univ.image r := by
    ext a
    simp only [Multiset.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ha
      have ha' : a ∈ quinticQ.rootSet ℝ := by
        rw [rootSet_def]; exact Multiset.mem_toFinset.mpr ha
      exact ⟨e.symm ⟨a, ha'⟩, by simp [r]⟩
    · rintro ⟨i, rfl⟩
      have hi : r i ∈ quinticQ.rootSet ℝ := (e i).2
      rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset] at hi
      exact hi
  have hr_inj : Function.Injective r := fun i j hij => e.injective (Subtype.ext hij)
  have hqR_factor : qR = (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) *
      (X - C (r 3)) * (X - C (r 4)) := by
    have hprod_finset : ∏ a ∈ qR.roots.toFinset, (X - C a) = qR := by
      have hval : qR.roots.toFinset.val = qR.roots := Multiset.dedup_eq_self.mpr hnodup
      rw [Finset.prod_eq_multiset_prod, hval]
      exact hprod
    rw [← hprod_finset, htoFinset, Finset.prod_image (fun _ _ _ _ hij => hr_inj hij),
      Fin.prod_univ_five]
  let s₁ : ℝ := r 0 + r 1 + r 2 + r 3 + r 4
  let s₂ : ℝ := r 0 * r 1 + r 0 * r 2 + r 0 * r 3 + r 0 * r 4 +
    r 1 * r 2 + r 1 * r 3 + r 1 * r 4 + r 2 * r 3 + r 2 * r 4 + r 3 * r 4
  let s₃ : ℝ := r 0 * r 1 * r 2 + r 0 * r 1 * r 3 + r 0 * r 1 * r 4 + r 0 * r 2 * r 3 +
    r 0 * r 2 * r 4 + r 0 * r 3 * r 4 + r 1 * r 2 * r 3 + r 1 * r 2 * r 4 +
    r 1 * r 3 * r 4 + r 2 * r 3 * r 4
  let s₄ : ℝ := r 0 * r 1 * r 2 * r 3 + r 0 * r 1 * r 2 * r 4 + r 0 * r 1 * r 3 * r 4 +
    r 0 * r 2 * r 3 * r 4 + r 1 * r 2 * r 3 * r 4
  let s₅ : ℝ := r 0 * r 1 * r 2 * r 3 * r 4
  have hexpand : qR = X ^ 5 - C s₁ * X ^ 4 + C s₂ * X ^ 3 - C s₃ * X ^ 2 + C s₄ * X - C s₅ := by
    rw [hqR_factor]
    dsimp only [s₁, s₂, s₃, s₄, s₅]
    simp only [map_add, map_mul]
    ring
  have hc4 : qR.coeff 4 = 0 := by
    simp [qR, quinticQ, coeff_X_pow]
  have hc3 : qR.coeff 3 = 0 := by
    simp [qR, quinticQ, coeff_X_pow]
  have hsum1 : s₁ = 0 := by
    rw [hexpand] at hc4
    simpa [coeff_X_pow] using hc4
  have hsum2 : s₂ = 0 := by
    rw [hexpand] at hc3
    simpa [coeff_X_pow] using hc3
  have hr0 : r 0 = 0 := by
    dsimp only [s₁, s₂] at hsum1 hsum2
    have hsq : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2 + r 4 ^ 2 = 0 := by
      nlinarith [hsum1, hsum2]
    nlinarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2),
      sq_nonneg (r 3), sq_nonneg (r 4)]
  have hroot0 : aeval (r 0) quinticQ = 0 := by
    have := (e 0).2
    rw [mem_rootSet_of_ne quinticQ_irreducible.ne_zero] at this
    exact this
  rw [quinticQ_eval_real, hr0] at hroot0
  norm_num at hroot0

private lemma quinticQ_not_solvable_gal : ¬ Group.IsSolvable quinticQ.Gal := by
  have : Fact (quinticQ.map (algebraMap ℚ ℂ)).Splits := ⟨IsAlgClosed.splits _⟩
  have hbij : Function.Bijective (Polynomial.Gal.galActionHom quinticQ ℂ) :=
    Polynomial.Gal.galActionHom_bijective_of_prime_degree' quinticQ_irreducible
      (by rw [quinticQ_natDegree]; decide)
      (by rw [quinticQ_card_complex_roots]; have := quinticQ_real_roots_lt_five; omega)
      (by rw [quinticQ_card_complex_roots]; have := quinticQ_two_real_roots; omega)
  let e1 : quinticQ.Gal ≃* Equiv.Perm (quinticQ.rootSet ℂ) :=
    MulEquiv.ofBijective (Polynomial.Gal.galActionHom quinticQ ℂ) hbij
  let eqv : quinticQ.rootSet ℂ ≃ Fin 5 :=
    Fintype.equivOfCardEq (show Fintype.card (quinticQ.rootSet ℂ) = Fintype.card (Fin 5) by
      rw [quinticQ_card_complex_roots, Fintype.card_fin])
  let e2 : Equiv.Perm (quinticQ.rootSet ℂ) ≃* Equiv.Perm (Fin 5) :=
    { toEquiv := eqv.permCongr
      map_mul' := fun σ τ => by ext i; simp [Equiv.permCongr_apply] }
  intro hsolv
  have hsolv5 : Group.IsSolvable (Equiv.Perm (Fin 5)) :=
    Group.isSolvable_of_surjective (f := (e1.trans e2).toMonoidHom) (e1.trans e2).surjective
  exact Equiv.Perm.not_isSolvable_fin_5 hsolv5

private lemma exists_quintic_root_not_solvable :
    ∃ x : ℂ, aeval x quinticQ = 0 ∧ x ∉ solvableByRad ℚ ℂ := by
  have hdeg : (quinticQ.map (algebraMap ℚ ℂ)).degree ≠ 0 := by
    rw [degree_eq_natDegree (quinticQ_monic.map (algebraMap ℚ ℂ)).ne_zero,
      quinticQ_monic.natDegree_map, quinticQ_natDegree]
    decide
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (quinticQ.map (algebraMap ℚ ℂ)) hdeg
  have haev : aeval x quinticQ = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact hx
  refine ⟨x, haev, fun hrad => ?_⟩
  exact quinticQ_not_solvable_gal (isSolvable_gal_of_irreducible hrad quinticQ_irreducible haev)

/--
**Abel–Ruffini theorem.** Let $n \ge 1$ be a natural number. Every complex root of every
polynomial with rational coefficients of degree exactly $n$ is expressible by radicals over
$\mathbb{Q}$ if and only if $n \le 4$. Here a complex number is expressible by radicals over
$\mathbb{Q}$ when it lies in the smallest subfield $S$ of $\mathbb{C}$ such that $z \in S$
whenever $z \in \mathbb{C}$ and $z^k \in S$ for some integer $k \ge 1$.

The direction from radical solvability to $n \le 4$ is the classical insolvability of the
general quintic, extended to higher degrees; the converse follows from the explicit formulas
of Cardano and Ferrari for degrees at most four.

Source: P. Ruffini (1799), N. H. Abel (1824), É. Galois (1832). Listed as §57
in O. Knill, *Some Fundamental Theorems in Mathematics*
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf);
the general-quintic insolvability is #16 on Freek Wiedijk's *Formalizing 100
Theorems* list (https://www.cs.ru.nl/~freek/100/). Taken verbatim, with no
Lean variant, from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, manifest
`manifests/problems/abel_ruffini.toml` (statement revision 1), module
`LeanEval.Algebra.AbelRuffini`, hole `abel_ruffini`.
-/
public theorem abel_ruffini (n : ℕ) (_hn : 1 ≤ n) :
    (∀ p : ℚ[X], p.natDegree = n → ∀ x : ℂ, aeval x p = 0 →
        x ∈ solvableByRad ℚ ℂ) ↔ n ≤ 4 := by
  constructor
  · intro h
    by_contra hn5
    have hge5 : 5 ≤ n := by omega
    obtain ⟨x, hx_root, hx_not_rad⟩ := exists_quintic_root_not_solvable
    let p : ℚ[X] := quinticQ * X ^ (n - 5)
    have hp_deg : p.natDegree = n := by
      rw [natDegree_mul quinticQ_irreducible.ne_zero (pow_ne_zero _ X_ne_zero),
        quinticQ_natDegree, natDegree_X_pow]
      omega
    have hx_p : aeval x p = 0 := by
      simp [p, hx_root]
    exact hx_not_rad (h p hp_deg x hx_p)
  · intro hn4 p hp x hx
    exact solvableByRad_of_natDegree_le_four (hp.symm ▸ _hn) (hp.symm ▸ hn4) hx

end MathlibExt.Algebra.AbelRuffiniWanted
