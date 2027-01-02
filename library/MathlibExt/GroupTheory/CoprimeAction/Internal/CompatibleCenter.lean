/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CoprimeAction.Internal.CompatibleMinimal

/-!
# Commutators and powers in a minimal moved subgroup

Let `U` be a subgroup of a finite group with `MinimalMoved U b z`. For a prime `q`, if `U` is
a `q`-group, then all commutators of elements of `U` are central in `U`. If `q` is odd, taking
`q`-th powers is multiplicative on `U` and kills every displacement `x⁻¹ * b x` with `x ∈ U`.
Since these displacements generate `U`, its exponent divides `q`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CoprimeAction.Internal.MinimalMoved

open Subgroup
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G] {U : Subgroup G} {b z : MulAut G}
  {q : ℕ} [Fact q.Prime]

omit [Finite G] in
-- The commutator of two elements of `U` belongs to `U`.
lemma comm_mem {x y : G} (hx : x ∈ U) (hy : y ∈ U) : ⁅x, y⁆ ∈ U :=
  U.commutator_le_self (commutator_mem_commutator hx hy)

-- In a minimal moved `q`-subgroup `U` of a finite group, all commutators in `U` are central in `U`.
lemma comm_central (h : MinimalMoved U b z) (hU : IsPGroup q U) {x y w : G}
    (hx : x ∈ U) (hy : y ∈ U) (hw : w ∈ U) : Commute w ⁅x, y⁆ :=
  h.central_of_fixed hU (comm_mem hx hy)
    (h.commutator_fixed hU _ (commutator_mem_commutator hx hy)) _ hw

-- In a minimal moved `q`-subgroup of finite `G`, `⁅x * y, w⁆ = ⁅x, w⁆ * ⁅y, w⁆`.
lemma comm_mul_left (h : MinimalMoved U b z) (hU : IsPGroup q U) {x y w : G}
    (hx : x ∈ U) (hy : y ∈ U) (hw : w ∈ U) : ⁅x * y, w⁆ = ⁅x, w⁆ * ⁅y, w⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, (h.comm_central hU hy hw hx).eq,
    mul_inv_cancel_right, (h.comm_central hU hx hw (comm_mem hy hw)).eq]

-- In a minimal moved `q`-subgroup of finite `G`, `⁅x, y * w⁆ = ⁅x, y⁆ * ⁅x, w⁆`.
lemma comm_mul_right (h : MinimalMoved U b z) (hU : IsPGroup q U) {x y w : G}
    (hx : x ∈ U) (hy : y ∈ U) (hw : w ∈ U) : ⁅x, y * w⁆ = ⁅x, y⁆ * ⁅x, w⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅x, y⁆ y,
    (h.comm_central hU hx hw hy).eq, mul_assoc, mul_inv_cancel_right]

-- For a `q`-subgroup `U` of finite `G` with `MinimalMoved U b z`, `⁅x⁻¹, y⁆ = ⁅y, x⁆` on `U`.
lemma comm_inv_left (h : MinimalMoved U b z) (hU : IsPGroup q U) {x y : G}
    (hx : x ∈ U) (hy : y ∈ U) : ⁅x⁻¹, y⁆ = ⁅y, x⁆ := by
  rw [commutatorElement_inv_left, (h.comm_central hU hy hx (U.inv_mem hx)).eq,
    inv_mul_cancel_right]

-- In the minimal moved `q`-group above, `z` fixes `⁅x, y⁆` if it inverts both `x` and `y` in `U`.
lemma comm_fixed_of_inverted (h : MinimalMoved U b z) (hU : IsPGroup q U) {x y : G}
    (hx : x ∈ U) (hy : y ∈ U) (hix : z x = x⁻¹) (hiy : z y = y⁻¹) :
    z ⁅x, y⁆ = ⁅x, y⁆ := by
  rw [map_commutatorElement, hix, hiy, h.comm_inv_left hU hx (U.inv_mem hy),
    h.comm_inv_left hU hy hx]

private lemma pow_fixed (h : MinimalMoved U b z) (hU : IsPGroup q U) {x : G} (hx : x ∈ U) :
    b (x ^ q) = x ^ q := by
  let s := {y : G | ∃ u ∈ U, y = u ^ q}
  have hle : closure s ≤ U := by
    rw [closure_le]
    rintro _ ⟨u, hu, rfl⟩
    exact U.pow_mem hu q
  have : Nontrivial U := (nontrivial_iff_ne_bot U).mpr h.ne_bot
  have := hU.isNilpotent
  obtain ⟨M, hM⟩ := IsCoatomic.exists_coatom (α := Subgroup U)
  have hi := hU.isCoatom_iff_index_eq_prime.mp hM
  have hMn : M.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hM
  have hlt : closure s < U := by
    refine lt_of_le_not_ge hle fun hge => hM.1 (top_le_iff.mp ?_)
    have hm : closure s ≤ M.map U.subtype := by
      rw [closure_le]
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨(⟨u, hu⟩ : U) ^ q, ?_, rfl⟩
      rw [← hi]
      exact M.pow_index_mem _
    intro u _
    obtain ⟨v, hv, hvu⟩ := hm (hge u.2)
    exact (Subtype.ext hvu : v = u) ▸ hv
  have hs (a : MulAut G) (ha : ∀ u ∈ U, a u ∈ U) : ∀ u ∈ closure s, a u ∈ closure s := by
    apply image_closure
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨a u, ha u hu, map_pow a u q⟩
  exact h.minimal _ hlt (hs b h.left) (hs z h.right) _ (subset_closure ⟨x, hx, rfl⟩)

private lemma power_collect (h : MinimalMoved U b z) (hU : IsPGroup q U) {x y : G}
    (hx : x ∈ U) (hy : y ∈ U) (n : ℕ) :
    ∃ k : ℕ, 2 * k + n = n * n ∧ (x * y) ^ n = x ^ n * y ^ n * ⁅y, x⁆ ^ k := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk, he⟩ := ih
    refine ⟨k + n, by nlinarith, ?_⟩
    let c := ⁅y, x⁆
    have h1 : y ^ n * x = x * y ^ n * c ^ n := by
      have h2 : c ^ n = ⁅y ^ n, x⁆ := (h.comm_central hU hy hx hy).commutatorElement_pow_left n
      rw [((h.comm_central hU hy hx (U.mul_mem hx (U.pow_mem hy n))).pow_right n).eq, h2,
        commutatorElement_def]
      group
    have h3 : Commute c (x * y) := (h.comm_central hU hy hx (U.mul_mem hx hy)).symm
    have h4 : Commute c y := (h.comm_central hU hy hx hy).symm
    rw [pow_succ, he, mul_assoc (x ^ n * y ^ n), (h3.pow_left k).eq, ← mul_assoc,
      ← mul_assoc, mul_assoc (x ^ n) (y ^ n) x, h1, mul_assoc (x ^ n), mul_assoc (x * y ^ n),
      (h4.pow_left n).eq, pow_succ x, pow_succ y, Nat.add_comm k n, pow_add]
    simp only [c, mul_assoc]

-- For odd `q`, each minimal moved `q`-subgroup of a finite group has exponent dividing `q`.
lemma pow_eq_one (h : MinimalMoved U b z) (hU : IsPGroup q U) (ho : Odd q) :
    ∀ x ∈ U, x ^ q = 1 := by
  have hm {x y : G} (hx : x ∈ U) (hy : y ∈ U) : (x * y) ^ q = x ^ q * y ^ q := by
    obtain ⟨k, hk, he⟩ := h.power_collect hU hx hy q
    have hd : q ∣ 2 * k := (Nat.dvd_add_iff_left (dvd_refl q)).mpr (hk.symm ▸ dvd_mul_right q q)
    have hqk : q ∣ k := (Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left hd
    have hc : ⁅y, x⁆ ^ q = 1 := by
      rw [(h.comm_central hU hy hx hy).commutatorElement_pow_left]
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        (h.central_of_fixed hU (U.pow_mem hy q) (h.pow_fixed hU hy) _ hx).symm
    rw [he, orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hc).trans hqk), mul_one]
  intro x hx
  have hh := h.diff_generate hx
  clear hx
  induction hh using Subgroup.closure_induction with
  | mem d hd =>
    obtain ⟨a, ha, rfl⟩ := hd
    rw [hm (U.inv_mem ha) (h.left a ha), inv_pow, ← map_pow, h.pow_fixed hU ha, inv_mul_cancel]
  | one => exact one_pow _
  | mul a c ha hc ia ic =>
    have hl : closure {d | ∃ x ∈ U, d = x⁻¹ * b x} ≤ U := by
      rw [closure_le]
      rintro _ ⟨v, hv, rfl⟩
      exact U.mul_mem (U.inv_mem hv) (h.left v hv)
    rw [hm (hl ha) (hl hc), ia, ic, one_mul]
  | inv a _ ia => rw [inv_pow, ia, inv_one]

end MathlibExt.GroupTheory.CoprimeAction.Internal.MinimalMoved
