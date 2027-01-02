/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.SquarefreeBlock
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting squarefree products by their largest prime

Requiring every prime factor of a cofactor to be strictly less than the chosen prime
makes the product squarefree and makes the factorization into prime and cofactor unique.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset

private theorem new_max_prime {p m : ℕ} {x z Z : ℝ} (hx : 0 ≤ x) (hp : p.Prime)
    (hm : m ∈ smoothSquarefreeBlock (x / p) z) (hz : z < p) (hZ : (p : ℝ) ≤ Z) :
    (p * m).maxPrimeFac = p ∧ p * m ∈ smoothSquarefreeBlock x Z := by
  have hp₀ : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  obtain ⟨⟨hl, hu⟩, hs, hmax⟩ := (mem_smoothSquarefreeBlock (div_nonneg hx hp₀.le)).mp hm
  have hm₀ := hs.ne_zero
  have hlt : m.maxPrimeFac < p := by exact_mod_cast hmax.trans_lt hz
  have hcop := hp.coprime_iff_not_dvd.mpr fun hd ↦ hlt.not_ge (Nat.le_maxPrimeFac hm₀ hp hd)
  have he : (p * m).maxPrimeFac = p := by
    rw [Nat.maxPrimeFac_mul hp.ne_zero hm₀, hp.maxPrimeFac_eq_self, max_eq_left hlt.le]
  refine ⟨he, (mem_smoothSquarefreeBlock hx).mpr ⟨⟨?_, ?_⟩,
    (Nat.squarefree_mul hcop).mpr ⟨hp.prime.squarefree, hs⟩, by rw [he]; exact hZ⟩⟩
  · push_cast
    calc
      x / 2 = x / p / 2 * p := by field_simp
      _ < (m : ℝ) * p := mul_lt_mul_of_pos_right hl hp₀
      _ = _ := mul_comm _ _
  · simpa [Nat.cast_mul, mul_comm] using (le_div_iff₀ hp₀).mp hu

/-- For a finite set `P` of primes at most `Z`, choose cofactor cutoffs `z p < p`.
The sum of the cardinalities of the squarefree blocks at scale `x/p` and cutoff `z p`
is at most the cardinality of the block at scale `x ≥ 0` and cutoff `Z`. -/
public theorem sum_cofactor_card_le_block {x Z : ℝ} (hx : 0 ≤ x) (P : Finset ℕ) (z : ℕ → ℝ)
    (hP : ∀ p ∈ P, p.Prime ∧ z p < p ∧ (p : ℝ) ≤ Z) :
    ∑ p ∈ P, (smoothSquarefreeBlock (x / p) (z p)).card ≤ (smoothSquarefreeBlock x Z).card := by
  let M := fun p : ℕ ↦ smoothSquarefreeBlock (x / p) (z p)
  have good {w : Σ _ : ℕ, ℕ} (hw : w ∈ P.sigma M) :=
    new_max_prime hx (hP w.1 (mem_sigma.mp hw).1).1 (mem_sigma.mp hw).2
      (hP w.1 (mem_sigma.mp hw).1).2.1 (hP w.1 (mem_sigma.mp hw).1).2.2
  rw [← card_sigma P M]
  apply card_le_card_of_injOn (fun w : Σ _ : ℕ, ℕ ↦ w.1 * w.2) (fun w hw ↦ (good hw).2)
  rintro ⟨p, m⟩ h₁ ⟨q, n⟩ h₂ he
  change p * m = q * n at he
  have hpq : p = q := (good h₁).1.symm.trans ((congrArg Nat.maxPrimeFac he).trans (good h₂).1)
  subst q
  have hmn := Nat.mul_left_cancel (hP p (mem_sigma.mp h₁).1).1.pos he
  subst n
  rfl

end MathlibExt.NumberTheory.DenseEgyptian
