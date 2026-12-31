/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Algebra.Group.Subgroup.Basic
import MathlibExt.RepresentationTheory.PGroupFixedVector
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic

/-!
# Modules over a finite `p`-group with no invariants

Let `G` be a finite `p`-group acting on an abelian group `A` by additive maps.

* If every element of `A` has `p`-power order and `A` has no nonzero `G`-invariant element, then
  `A = 0` (`IsPGroup.eq_zero_of_forall_smul_eq_self_imp_eq_zero`).
* If `pⁿ A = 0` for some `n` and the coinvariants vanish, that is, the elements `g • a - a` generate
  `A`, then `A = 0` (`IsPGroup.eq_zero_of_closure_smul_sub_eq_top`).

The first assertion reduces to the `p`-torsion subgroup `A[p]`, a vector space over `ZMod p`, where
a nonzero vector has a nonzero invariant
(`Representation.exists_ne_zero_forall_apply_eq_of_isPGroup`).
The second applies the first to `Hom(A, ZMod p)`, whose invariants vanish, and gives `A = pA`, hence
`A = pⁿ A = 0`. The exponent bound is needed: `{±1}` acting on `ℚ₂/ℤ₂` by `a ↦ -a` has vanishing
coinvariants.

## Main results

* `IsPGroup.eq_zero_of_forall_smul_eq_self_imp_eq_zero`
* `IsPGroup.eq_zero_of_closure_smul_sub_eq_top`
* `IsPGroup.eq_zero_of_invariants_or_coinvariants`: both assertions together, for a `p`-primary
  `A`.
-/

@[expose] public section

namespace IsPGroup

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G]
variable {A : Type*} [AddCommGroup A] [DistribMulAction G A]

/-- **A `p`-primary module over a finite `p`-group with no invariants is zero.** Let `G` be a
finite `p`-group acting on an abelian group `A` by additive maps, every element of which has
`p`-power order. If `0` is the only `G`-invariant element of `A`, then `A = 0`. -/
theorem eq_zero_of_forall_smul_eq_self_imp_eq_zero (hG : IsPGroup p G)
    (hprim : ∀ a : A, ∃ n : ℕ, p ^ n • a = 0)
    (hfix : ∀ a : A, (∀ g : G, g • a = a) → a = 0) (a : A) : a = 0 := by
  obtain ⟨n, hn⟩ := hprim a
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    refine ih (by_contra fun hb => ?_)
    -- `p ^ n • a ≠ 0` lies in the `p`-torsion subgroup, a representation of `G` over `ZMod p`
    let S := AddSubgroup.torsionBy A p
    let _ : Module (ZMod p) S := AddSubgroup.torsionBy.zmodModule
    let ρ : Representation (ZMod p) G S :=
      { toFun g := (((DistribSMul.toAddMonoidHom A g).comp S.subtype).codRestrict S fun x =>
          AddSubgroup.torsionBy.nsmul_iff.mpr <| by
            change p • g • (x : A) = 0
            rw [smul_comm, AddSubgroup.torsionBy.nsmul_iff.mp x.2, smul_zero]).toZModLinearMap p
        map_one' := by ext x; exact one_smul G (x : A)
        map_mul' g h := by ext x; exact mul_smul g h (x : A) }
    obtain ⟨w, hw0, hw⟩ := ρ.exists_ne_zero_forall_apply_eq_of_isPGroup hG
      (v := ⟨p ^ n • a, AddSubgroup.torsionBy.nsmul_iff.mpr (by rw [← hn, pow_succ', mul_smul])⟩)
      (fun h => hb (congrArg Subtype.val h))
    exact hw0 (Subtype.ext (hfix w fun g => congrArg Subtype.val (hw g)))

-- An abelian group `A` with `Hom(A, ZMod p) = 0` satisfies `A = pA`.
omit [Finite G] in
private lemma exists_nsmul_eq_of_hom_eq_zero (h : ∀ φ : A →+ ZMod p, φ = 0) (a : A) :
    ∃ b : A, p • b = a := by
  let S : AddSubgroup A := (nsmulAddMonoidHom p : A →+ A).range
  have : Module (ZMod p) (A ⧸ S) := QuotientAddGroup.zmodModule fun y => ⟨y, rfl⟩
  exact (QuotientAddGroup.eq_zero_iff (N := S) a).mp
    ((Module.forall_dual_apply_eq_zero_iff (ZMod p) (a : A ⧸ S)).mp fun φ =>
      DFunLike.congr_fun (h (φ.toAddMonoidHom.comp (QuotientAddGroup.mk' S))) a)

/-- **A module of bounded `p`-power exponent over a finite `p`-group with no coinvariants is
zero.** Let `G` be a finite `p`-group acting on an abelian group `A` by additive maps, with
`pⁿ A = 0` for some `n`. If the elements `g • a - a` generate `A`, that is, the coinvariants
`A / I_G A` vanish, then `A = 0`. -/
theorem eq_zero_of_closure_smul_sub_eq_top (hG : IsPGroup p G) {n : ℕ}
    (hexp : ∀ a : A, p ^ n • a = 0)
    (hcoinv : AddSubgroup.closure {x : A | ∃ (g : G) (a : A), x = g • a - a} = ⊤) (a : A) :
    a = 0 := by
  -- every homomorphism `φ : A → ZMod p` vanishes, by the first assertion for the action of
  -- `Gᵈᵐᵃ` on these homomorphisms, in which `g` sends `φ` to `a ↦ φ (g • a)`
  have hhom : ∀ φ : A →+ ZMod p, φ = 0 := by
    have : Finite Gᵈᵐᵃ := .of_equiv G DomMulAct.mk
    refine eq_zero_of_forall_smul_eq_self_imp_eq_zero (G := Gᵈᵐᵃ) (hG.of_equiv (MulEquiv.inv' G))
      (fun φ => ⟨1, by ext; simp⟩) fun φ hφ => ?_
    have hker : (⊤ : AddSubgroup A) ≤ φ.ker := by
      rw [← hcoinv, AddSubgroup.closure_le]
      rintro _ ⟨g, b, rfl⟩
      have hg : φ (g • b) = φ b := DFunLike.congr_fun (hφ (DomMulAct.mk g)) b
      simp [hg]
    exact AddMonoidHom.ext fun x => hker (AddSubgroup.mem_top x)
  -- hence `A = p A`, so `A = pⁿ A = 0`
  have hdiv : Function.Surjective fun x : A => p • x := exists_nsmul_eq_of_hom_eq_zero hhom
  obtain ⟨y, rfl⟩ := hdiv.iterate n a
  rw [smul_iterate_apply, hexp]

/-- **Modules over a finite `p`-group with no invariants or no coinvariants are zero.** Let `p` be
a prime, `G` a finite `p`-group and `A` an abelian group on which `G` acts by additive maps, every
element of which has `p`-power order. If `0` is the only `G`-invariant element of `A`, then
`A = 0`. If moreover `pⁿ A = 0` for some `n` and the elements `g • a - a` generate `A`, that is, the
coinvariants `A / I_G A` vanish, then `A = 0`.

Source: J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic
edition, version 2.3 (May 2020), Chapter I, §6, Proposition (1.6.12) and its proof, p. 70, which
states both assertions for every `p`-primary `A`. The bounded exponent in the second assertion is
added here, as that assertion fails without it: `{±1}` acting on `ℚ₂/ℤ₂` by `a ↦ -a` has vanishing
coinvariants. -/
theorem eq_zero_of_invariants_or_coinvariants (hG : IsPGroup p G)
    (hprim : ∀ a : A, ∃ n : ℕ, p ^ n • a = 0) :
    ((∀ a : A, (∀ g : G, g • a = a) → a = 0) → ∀ a : A, a = 0) ∧
      ∀ n : ℕ, (∀ a : A, p ^ n • a = 0) →
        AddSubgroup.closure {x : A | ∃ (g : G) (a : A), x = g • a - a} = ⊤ → ∀ a : A, a = 0 :=
  ⟨fun hfix => eq_zero_of_forall_smul_eq_self_imp_eq_zero hG hprim hfix,
    fun _ hexp hcoinv => eq_zero_of_closure_smul_sub_eq_top hG hexp hcoinv⟩

end IsPGroup
