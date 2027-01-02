/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidUntiltApproximation
public import MathlibExt.AlgebraicGeometry.PerfectoidIntegralTilt

/-!
# The perfectoid structure on a distinguished Witt quotient

For a perfect model the generic fibre is perfectoid. When the prime is zero or a unit
in the generic fibre the chosen roots of its parameter give the integral input for tilting.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel.Internal.PerfectModel

open WittVector MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.RingTheory.CompleteHuberPairModels.Internal
open MathlibExt.RingTheory.Perfectoid.WittUntilt.Internal
open IntegralTiltModels

variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [CommRing A] [CharP A p] [PerfectRing A p]
  (M : PerfectModel p A)

/-- The power-bounded subring of the generic fibre, identified with the Witt quotient. -/
def incEquiv : Untilt M.ξ ≃+* M.untilt.powerbounded :=
  RingEquiv.ofBijective _ M.inc_bijective

/-- Sharp with values in the power-bounded subring. -/
def integralSharp : A →* M.untilt.powerbounded where
  toFun a := M.incEquiv (Untilt.mk M.ξ (teichmuller p a))
  map_one' := by rw [map_one, map_one, map_one]
  map_mul' a b := by rw [map_mul, map_mul, map_mul]

/-- Coercing the integral sharp to the Tate ring gives the original sharp representative. -/
@[simp] theorem coe_integralSharp (a : A) : (M.integralSharp a : M.untilt.ring) = M.sh a := rfl

/-- Divisibility of sharp representatives by the uniformizer is tested in the perfect ring. -/
theorem integralSharp_dvd (a : A) : M.integralSharp M.ϖ ∣ M.integralSharp a ↔ M.ϖ ∣ a := by
  change M.incEquiv (Untilt.mk M.ξ (teichmuller p M.ϖ)) ∣
    M.incEquiv (Untilt.mk M.ξ (teichmuller p a)) ↔ _
  obtain ⟨z, hz⟩ := exists_eq_add_teichmuller_rt M.ξ_eq 0
  rw [rt_zero_right] at hz
  rw [map_dvd_iff M.incEquiv, mk_teichmuller_dvd_mk_iff hz, teichmuller_coeff_zero]

/-- The distinguished relation makes p a multiple of the parameter in the integral ring. -/
theorem integralSharp_dvd_p : M.integralSharp M.ϖ ∣ (p : M.untilt.powerbounded) := by
  obtain ⟨z, hz⟩ := exists_eq_add_teichmuller_rt M.ξ_eq 0
  rw [rt_zero_right] at hz
  have h : Untilt.mk M.ξ (teichmuller p M.ϖ) ∣ Untilt.mk M.ξ (p : WittVector p A) := by
    rw [mk_teichmuller_dvd_mk_iff hz]
    change M.ϖ ∣ constantCoeff (p : WittVector p A)
    rw [map_natCast, CharP.cast_eq_zero]
    exact dvd_zero _
  have hh := map_dvd M.incEquiv h
  rw [map_natCast, map_natCast] at hh
  exact hh

/-- For each power-bounded element $x$ of the Witt untilt of $A$, there exist $a \in A$
and a power-bounded element $b$ of the untilt with $x = a^\sharp + p b$, where $a^\sharp$
is the integral sharp of $a$. -/
theorem exists_integralSharp_add (x : M.untilt.powerbounded) :
    ∃ (a : A) (b : M.untilt.powerbounded), x = M.integralSharp a + p * b := by
  obtain ⟨b, rfl⟩ := M.incEquiv.surjective x
  obtain ⟨w, rfl⟩ := Untilt.mk_surjective M.ξ b
  obtain ⟨z, hz⟩ := exists_eq_teichmuller_add w
  refine ⟨w.coeff 0, M.incEquiv (Untilt.mk M.ξ z), ?_⟩
  nth_rewrite 1 [hz]
  rw [map_add, map_mul, map_natCast, map_add, map_mul, map_natCast]
  rfl

/-- Frobenius on the residue ring modulo p of the untilt is surjective. -/
theorem frob_surjective :
    Function.Surjective (fun a : PerfectoidResidue p M.untilt ↦ a ^ p) := by
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a, b, rfl⟩ := M.exists_integralSharp_add x
  refine ⟨Ideal.Quotient.mk _ (M.integralSharp (rt p a 1)), ?_⟩
  dsimp only
  rw [← map_pow, ← map_pow, rt_succ_pow, rt_zero_right, Ideal.Quotient.eq,
    sub_add_cancel_left, Ideal.mem_span_singleton]
  exact dvd_neg.mpr (dvd_mul_right _ _)

/-- The Tate pair of the Witt model is perfectoid, with the first p-th root as parameter. -/
def perfectoid : PerfectoidPair p where
  toHuberPair := M.untilt
  p_nilpotent := M.p_nilpotent
  pseudoUniformizer := (M.isUnit_inc_root 1).unit
  pseudoUniformizer_bound := M.inc_mem _
  pseudoUniformizer_nilpotent := by
    apply HuberPair.isTopologicallyNilpotent_of_pow (C := M.untilt) hp.out.pos
    change IsTopologicallyNilpotent (M.sh (rt p M.ϖ 1) ^ p)
    rw [← M.sh_pow, rt_succ_pow, rt_zero_right]
    exact M.isTopologicallyNilpotent_inc_root_zero
  pseudoUniformizer_divides := by
    change M.integralSharp (rt p M.ϖ 1) ^ p ∣ (p : M.untilt.powerbounded)
    rw [← map_pow, rt_succ_pow, rt_zero_right]
    exact M.integralSharp_dvd_p
  frobenius_surjective := M.frob_surjective

/-- The prime is not a unit among the power-bounded elements of the untilt. -/
theorem not_isUnit_p : ¬ IsUnit (p : M.untilt.powerbounded) := by
  have hne : (1 : M.untilt.ring) ≠ 0 := by
    intro h
    have he : (1 : A) = 0 := M.eq_of_forall_sh_rt_eq fun _ ↦ by
      exact (subsingleton_of_zero_eq_one h.symm).elim _ _
    have := CharP.nontrivial_of_char_ne_one (R := A) hp.out.ne_one
    exact one_ne_zero he
  intro hu
  have hU : ({1}ᶜ : Set M.untilt.ring) ∈ nhds (0 : M.untilt.ring) :=
    isOpen_compl_singleton.mem_nhds hne.symm
  obtain ⟨n, hn⟩ := HuberPair.exists_pow_mul_subset M.p_nilpotent hU
  obtain ⟨b, hb⟩ := (isUnit_iff_dvd_one.mp (hu.pow n))
  exact hn _ b.2 (congrArg Subtype.val hb.symm)

/-- Integral input for the Witt model when p vanishes or is invertible in its Tate ring. -/
@[instance_reducible] def input (h : (p : M.untilt.ring) = 0 ∨ IsUnit (p : M.untilt.ring)) :
    IntegralInput p M.perfectoid where
  not_unit := ⟨M.not_isUnit_p⟩
  complete := by
    change IsAdicComplete (Ideal.span {(p : M.untilt.powerbounded)}) M.untilt.powerbounded
    rcases h with h | h
    · have hz : (p : M.untilt.powerbounded) = 0 := Subtype.ext h
      rw [hz, Ideal.span_singleton_eq_bot.mpr rfl]
      infer_instance
    · exact HuberPair.isAdicComplete_powerbounded _ h M.p_nilpotent
  roots n := M.integralSharp (rt p M.ϖ n)
  compatible n := by
    change M.integralSharp (rt p M.ϖ (n + 1)) ^ p = M.integralSharp (rt p M.ϖ n)
    rw [← map_pow, rt_succ_pow]
  root_zero_unit := M.isUnit_inc_root 0
  root_zero_nilpotent := M.isTopologicallyNilpotent_inc_root_zero

end MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel.Internal.PerfectModel
