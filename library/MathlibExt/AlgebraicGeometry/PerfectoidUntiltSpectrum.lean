/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidUntiltApproximation
import Mathlib.LinearAlgebra.SModEq.Pow

/-!
# Valuations on the integral model of a tilt

Composing a valuation of the untilt with sharp gives a valuation. These valuations
recover comparisons of elements of the untilt at arbitrary rank.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel.Internal.PerfectModel

open WittVector MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.RingTheory.CompleteHuberPairModels.Internal
open MathlibExt.RingTheory.Perfectoid.WittUntilt.Internal

variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [CommRing A] [CharP A p] [PerfectRing A p]
  (M : PerfectModel p A)

private theorem add_pow_error (a b : A) (n : ℕ) :
    ∃ z : WittVector p A,
      (M.sh (rt p a n) + M.sh (rt p b n)) ^ p ^ n - M.sh (a + b) =
        (p : M.untilt.ring) ^ (n + 1) * M.evalWitt z := by
  let J := Ideal.span {(p : WittVector p A)}
  have hpJ : (p : WittVector p A) ∈ J := Ideal.subset_span (Set.mem_singleton _)
  have he : teichmuller p (rt p a n) + teichmuller p (rt p b n) ≡
      teichmuller p (rt p (a + b) n) [SMOD J] := by
    rw [SModEq.sub_mem, mem_span_p_iff_coeff_zero_eq_zero]
    change constantCoeff (p := p) (teichmuller p (rt p a n) + teichmuller p (rt p b n) -
      teichmuller p (rt p (a + b) n)) = (0 : A)
    rw [map_sub, map_add, constantCoeff_apply, constantCoeff_apply, constantCoeff_apply,
      teichmuller_coeff_zero, teichmuller_coeff_zero, teichmuller_coeff_zero, rt_add, sub_self]
  have h := he.pow_pow_add_one hpJ n
  rw [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← map_pow, rt_pow] at h
  obtain ⟨z, hz⟩ := h
  refine ⟨z, ?_⟩
  have hh := congrArg M.evalWitt hz
  rw [map_sub, map_pow, map_add, map_mul, map_pow, map_natCast] at hh
  exact hh

/-- The composite of sharp with any point valuation satisfies the ultrametric inequality. -/
theorem val_sh_add (v : M.untilt.Space) (a b : A) :
    M.val v (M.sh (a + b)) ≤ max (M.val v (M.sh a)) (M.val v (M.sh b)) := by
  by_cases he : M.val v (M.sh (a + b)) = 0
  · rw [he]; exact zero_le
  have hn : {x | M.val v x < M.val v (M.sh (a + b))} ∈ nhds (0 : M.untilt.ring) := by
    let := v.1.relation
    have ho : IsOpen {x | M.val v x < M.val v (M.sh (a + b))} := by
      simpa only [← (M.val v).vlt_iff_lt] using v.2.1 (M.sh (a + b))
    refine ho.mem_nhds ?_
    change M.val v 0 < _
    rw [map_zero]
    exact zero_lt_iff.mpr he
  obtain ⟨n, hn⟩ := HuberPair.exists_pow_mul_subset M.p_nilpotent hn
  obtain ⟨z, hz⟩ := M.add_pow_error a b n
  have heq : M.val v ((M.sh (rt p a n) + M.sh (rt p b n)) ^ p ^ n) =
      M.val v (M.sh (a + b)) := by
    apply (M.val v).map_eq_of_sub_lt
    rw [hz, pow_succ, mul_assoc]
    apply hn
    rw [← map_natCast M.evalWitt, ← map_mul]
    exact M.inc_mem _
  rw [← heq, map_pow]
  refine (pow_le_pow_left₀ zero_le (map_add_le_max (M.val v) _ _) _).trans ?_
  have hpow (c : A) : M.val v (M.sh (rt p c n)) ^ p ^ n = M.val v (M.sh c) := by
    rw [← map_pow, ← M.sh_pow, rt_pow]
  rcases le_total (M.val v (M.sh (rt p a n))) (M.val v (M.sh (rt p b n))) with h | h
  · rw [max_eq_right h, hpow]; exact le_max_right _ _
  · rw [max_eq_left h, hpow]; exact le_max_left _ _

/-- Restrict an arbitrary-rank point of the untilt to the sharp representatives. -/
def sharpValuation (v : M.untilt.Space) :
    Valuation A (@ValuativeRel.ValueGroupWithZero M.untilt.ring _ v.1.relation) where
  toFun a := M.val v (M.sh a)
  map_one' := by rw [M.sh_one, map_one]
  map_zero' := by rw [M.sh_zero, map_zero]
  map_mul' a b := by rw [M.sh_mul, map_mul]
  map_add_le_max' := M.val_sh_add v

/-- For a Witt vector with image $d$ in the untilt and a natural number $l$, there is a
sharp representative whose value at each point equals that of $πd$, or both values are
at most the value of $π^l$, where $π$ is the sharp of the parameter. -/
theorem exists_uniform_approximation (d : WittVector p A) (l : ℕ) :
    ∃ a : A, ∀ v : M.untilt.Space,
      let x := M.sh M.ϖ * M.evalWitt d
      M.val v (M.sh a) = M.val v x ∨
        (M.val v x ≤ M.val v (M.sh M.ϖ) ^ l ∧
          M.val v (M.sh a) ≤ M.val v (M.sh M.ϖ) ^ l) := by
  obtain ⟨a, ha⟩ := M.exists_uniform_sharp d l
  exact ⟨a, fun v ↦ ha v (M.sharpValuation v) fun _ ↦ rfl⟩

end MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel.Internal.PerfectModel
