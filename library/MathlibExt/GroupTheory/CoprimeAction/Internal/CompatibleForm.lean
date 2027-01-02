/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CoprimeAction.Internal.CompatibleCenter

/-!
# Commutators of an element and its image

Let `U` be a nonabelian subgroup of odd prime-power order in a finite group, and suppose
`MinimalMoved U b z` holds with `b` of odd order. Then some `x ∈ U` inverted by `z` does not
commute with `b x`. Otherwise polarization makes `b` self-adjoint for the commutator pairing,
so that its square acts trivially modulo the centre of `U`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CoprimeAction.Internal.MinimalMoved

open Subgroup
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G] {U : Subgroup G} {b z : MulAut G}
  {q : ℕ} [Fact q.Prime]

private lemma preserve_center {a : MulAut G} (ha : ∀ x ∈ U, a x ∈ U) :
    ∀ x ∈ U ⊓ centralizer (U : Set G), a x ∈ U ⊓ centralizer (U : Set G) := by
  rintro x ⟨hx, hc⟩
  refine ⟨ha x hx, mem_centralizer_iff.mpr fun y hy => ?_⟩
  obtain ⟨v, hv, rfl⟩ := surjOn ha hy
  rw [← map_mul, ← map_mul, mem_centralizer_iff.mp hc _ hv]

private lemma center_fixed (h : MinimalMoved U b z)
    (hna : ¬ ∀ x ∈ U, ∀ y ∈ U, x * y = y * x) {x : G} (hx : x ∈ U)
    (hc : ∀ y ∈ U, y * x = x * y) : b x = x := by
  have hlt : U ⊓ centralizer (U : Set G) < U := by
    refine lt_of_le_not_ge inf_le_left fun he => hna fun a ha c hc' => ?_
    exact mem_centralizer_iff.mp (he hc').2 a ha
  exact h.minimal _ hlt (preserve_center h.left) (preserve_center h.right) x
    ⟨hx, mem_centralizer_iff.mpr hc⟩

omit [Finite G] in
-- If `MinimalMoved U b z` holds and `U` is abelian, `z` inverts every element of `U`.
lemma inverts_of_abelian (h : MinimalMoved U b z)
    (hab : ∀ x ∈ U, ∀ y ∈ U, x * y = y * x) : ∀ x ∈ U, z x = x⁻¹ := by
  have hl : closure {x | x ∈ U ∧ z x = x⁻¹} ≤ U := (closure_le _).mpr fun _ hx => hx.1
  intro x hx
  have hh := h.inverted_generate hx
  clear hx
  induction hh using Subgroup.closure_induction with
  | mem _ ha => exact ha.2
  | one => rw [map_one, inv_one]
  | mul a c ha hc ia ic => rw [map_mul, ia, ic, hab _ (hl ha) _ (hl hc), mul_inv_rev]
  | inv _ _ ia => rw [map_inv, ia]

omit [Finite G] in
-- Under `MinimalMoved U b z`, if `z` inverts `x ∈ G`, it also inverts `b x`.
lemma inverted_image (h : MinimalMoved U b z) {x : G} (hi : z x = x⁻¹) : z (b x) = (b x)⁻¹ := by
  rw [← h.comm_apply, hi, map_inv]

private lemma polarize (h : MinimalMoved U b z) (hU : IsPGroup q U) (ho : Odd (Nat.card U))
    (hzero : ∀ x ∈ U, z x = x⁻¹ → ⁅b x, x⁆ = 1)
    {x y : G} (hx : x ∈ U) (hy : y ∈ U) (ix : z x = x⁻¹) (iy : z y = y⁻¹) :
    ⁅b x, y⁆ = ⁅x, b y⁆ := by
  have hbx := h.left _ hx
  have hby := h.left _ hy
  have hxy := U.mul_mem hx hy
  have hbxy := U.mul_mem hbx hby
  have hs := hzero (x * y * x) (U.mul_mem hxy hx) (by
    rw [map_mul, map_mul, ix, iy, mul_inv_rev, mul_inv_rev, mul_assoc])
  rw [map_mul, map_mul, h.comm_mul_left hU hbxy hbx (U.mul_mem hxy hx),
    h.comm_mul_left hU hbx hby (U.mul_mem hxy hx), h.comm_mul_right hU hbx hxy hx,
    h.comm_mul_right hU hby hxy hx, h.comm_mul_right hU hbx hx hy,
    h.comm_mul_right hU hby hx hy, hzero x hx ix, hzero y hy iy] at hs
  simp only [one_mul, mul_one] at hs
  let c := ⁅b x, y⁆ * ⁅b y, x⁆
  have hsq : c ^ 2 = 1 := by
    have h2 : c = ⁅b y, x⁆ * ⁅b x, y⁆ := (h.comm_central hU hbx hy (comm_mem hby hx)).eq.symm
    rw [pow_two]
    exact (congrArg (c * ·) h2).trans (by simpa only [c, mul_assoc] using hs)
  have hm := U.mul_mem (comm_mem hbx hy) (comm_mem hby hx)
  have he : c = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (Nat.coprime_two_left.mpr ho) (orderOf_dvd_of_pow_eq_one hsq) (U.orderOf_dvd_natCard hm))
  exact (eq_inv_of_mul_eq_one_left he).trans (commutatorElement_inv _ _)

-- Under the hypotheses of the overview, some `x ∈ U` inverted by `z` has `⁅b x, x⁆ ≠ 1`.
lemma exists_noncommuting_image (h : MinimalMoved U b z) (hU : IsPGroup q U)
    (ho : Odd (Nat.card U)) (hb : Odd (orderOf b))
    (hna : ¬ ∀ x ∈ U, ∀ y ∈ U, x * y = y * x) : ∃ x ∈ U, z x = x⁻¹ ∧ ⁅b x, x⁆ ≠ 1 := by
  by_contra! hzero
  have hperiod (y : G) (hy : y ∈ U) (iy : z y = y⁻¹) (n : ℕ) :
      ∀ x ∈ U, z x = x⁻¹ → ⁅((b ^ 2) ^ n) x, y⁆ = ⁅x, y⁆ := by
    induction n with
    | zero => intro x _ _; rw [pow_zero, MulAut.one_apply]
    | succ n ih =>
      intro x hx ix
      have hbx := h.left _ hx
      have ibx := h.inverted_image ix
      rw [pow_succ, MulAut.mul_apply, show (b ^ 2) x = b (b x) by rw [pow_two, MulAut.mul_apply],
        ih _ (h.left _ hbx) (h.inverted_image ibx), h.polarize hU ho hzero hbx hy ibx iy,
        ← map_commutatorElement, h.commutator_fixed hU _ (commutator_mem_commutator hx hy)]
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime (x := b) (Nat.coprime_two_left.mpr hb)
  have hf : U ≤ b.toMonoidHom.eqLocus (MonoidHom.id G) := by
    refine h.inverted_generate.trans ((closure_le _).mpr ?_)
    rintro x ⟨hx, ix⟩
    apply h.fixed_of_fixed_diff hx
    refine h.center_fixed hna (U.mul_mem (U.inv_mem hx) (h.left _ hx)) ?_
    have hle : U ≤ centralizer {x⁻¹ * b x} := by
      refine h.inverted_generate.trans ((closure_le _).mpr ?_)
      rintro y ⟨hy, iy⟩
      have h1 := hperiod y hy iy k x hx ix
      rw [hk] at h1
      apply mem_centralizer_singleton_iff.mpr
      symm
      rw [← commutatorElement_eq_one_iff_commute,
        h.comm_mul_left hU (U.inv_mem hx) (h.left _ hx) hy,
        h.comm_inv_left hU hx hy, h1, ← commutatorElement_inv, inv_mul_cancel]
    exact fun y hy => mem_centralizer_singleton_iff.mp (hle hy)
  obtain ⟨x, hx, hm⟩ := h.moved
  exact hm (hf hx)

end MathlibExt.GroupTheory.CoprimeAction.Internal.MinimalMoved
