/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CoprimeAction.Internal.CompatibleForm
public import MathlibExt.GroupTheory.CoprimeAction.Internal.CompatibleShift

/-!
# Isotropy of the stabilizer of a commutator value

Let `V` be a finite abelian group of order prime to three. Suppose `b` and `z` are automorphisms
of `V` with `z ^ 2 = 1`, and `b` fixes every point of `V` fixed by `z`. Let `U` be a `3`-group
of automorphisms of `V` satisfying `MinimalMoved` for conjugation by `b` and `z`.

Take `x ∈ U` inverted by conjugation by `z`. Put `c = [b x b⁻¹, x]` and suppose `c` commutes
with `z`. Then `z` inverts every `x`-fixed point `v` with `v * c(v) * c²(v) = 1`. If `a, d ∈ U`
and both `[a, x]` and `[d, x]` fix such a point `v`, then `[a, d]` fixes `v` too.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CoprimeAction.Internal.MinimalMoved

open Subgroup
open scoped commutatorElement

section Pairing

variable {G : Type} [Group G] [Finite G] {U : Subgroup G} {b z : MulAut G}
  {q : ℕ} [Fact q.Prime]

-- For a `q`-subgroup `U` of finite `G` with `MinimalMoved U b z`, `⁅z a, x⁆ = ⁅a, x⁆⁻¹` on `U`.
lemma comm_z_left (h : MinimalMoved U b z) (hU : IsPGroup q U) {a x : G}
    (ha : a ∈ U) (hx : x ∈ U) : ⁅z a, x⁆ = ⁅a, x⁆⁻¹ := by
  have hl : closure {a | a ∈ U ∧ z a = a⁻¹} ≤ U := (closure_le _).mpr fun _ hv => hv.1
  have hh := h.inverted_generate ha
  clear ha
  induction hh using Subgroup.closure_induction with
  | mem a ha => rw [ha.2, h.comm_inv_left hU ha.1 hx, commutatorElement_inv]
  | one => simp
  | mul a d ha hd ia id =>
    have hc := h.comm_central hU (hl hd) hx (comm_mem (hl ha) hx)
    rw [map_mul, h.comm_mul_left hU (h.right _ (hl ha)) (h.right _ (hl hd)) hx,
      ia, id, h.comm_mul_left hU (hl ha) (hl hd) hx, hc.eq, mul_inv_rev]
  | inv a ha ia =>
    rw [map_inv, h.comm_inv_left hU (h.right _ (hl ha)) hx, ← commutatorElement_inv, ia,
      h.comm_inv_left hU (hl ha) hx, commutatorElement_inv]

end Pairing

variable {V : Type} [CommGroup V] [Finite V] {U : Subgroup (MulAut V)} {b z : MulAut V}

private lemma comm_value (h : MinimalMoved U (MulAut.conj b) (MulAut.conj z)) (hU : IsPGroup 3 U)
    {a d : MulAut V} (ha : a ∈ U) (hd : d ∈ U) (v : V) :
    (d * a) (⁅a, d⁆ v) = a (d v) := by
  rw [← MulAut.mul_apply, (h.comm_central hU ha hd (U.mul_mem hd ha)).eq,
    show ⁅a, d⁆ * (d * a) = a * d by rw [commutatorElement_def]; group, MulAut.mul_apply]

private lemma comm_value_iff (h : MinimalMoved U (MulAut.conj b) (MulAut.conj z))
    (hU : IsPGroup 3 U) {a d : MulAut V} (ha : a ∈ U) (hd : d ∈ U) {v : V} :
    ⁅a, d⁆ v = v ↔ a (d v) = d (a v) := by
  rw [← h.comm_value hU ha hd v]
  exact ⟨fun he => congrArg (d * a) he, fun he => (d * a).injective he⟩

variable {x c : MulAut V}

omit [Finite V] in
private lemma inverted_fixed_space (co : Nat.Coprime 3 (Nat.card V))
    (hz : z ^ 2 = 1) (hf : ∀ v : V, z v = v → b v = v) (hi : MulAut.conj z x = x⁻¹)
    (he : c = ⁅MulAut.conj b x, x⁆) (hcz : Commute c z)
    {w : V} (hx : x w = w) (hn : orbitProd 3 c w = 1) : z w = w⁻¹ := by
  have hxz : z * x = x⁻¹ * z := mul_inv_eq_iff_eq_mul.mp hi
  have hxw : x (z w) = z w := by
    have h1 : x⁻¹ (z w) = z w := by rw [← MulAut.mul_apply, ← hxz, MulAut.mul_apply, hx]
    exact (x⁻¹).injective (by rw [MulAut.inv_apply_self, h1])
  let u := w * z w
  have hzu : z u = u := by
    unfold u
    rw [map_mul, ← MulAut.mul_apply, ← pow_two, hz, MulAut.one_apply, mul_comm]
  have hbu := hf u hzu
  have hxu : x u = u := by rw [show u = w * z w from rfl, map_mul, hx, hxw]
  let S := MulAction.stabilizer (MulAut V) u
  have hbS : b ∈ S := MulAction.mem_stabilizer_iff.mpr hbu
  have hxS : x ∈ S := MulAction.mem_stabilizer_iff.mpr hxu
  have hyS : MulAut.conj b x ∈ S := S.mul_mem (S.mul_mem hbS hxS) (S.inv_mem hbS)
  have hcS : c ∈ S := he.symm ▸ S.mul_mem (S.mul_mem (S.mul_mem hyS hxS) (S.inv_mem hyS))
    (S.inv_mem hxS)
  have hc : c u = u := MulAction.mem_stabilizer_iff.mp hcS
  have hu : u ^ 3 = 1 := by
    rw [← orbitProd_of_apply_eq hc]
    unfold u
    rw [map_mul, ← apply_orbitProd_of_commute hcz, hn, map_one, one_mul]
  exact eq_inv_of_mul_eq_one_right (eq_one_of_pow_eq_one_of_coprime co hu)

-- As in the overview, for `a, d ∈ U`, if `⁅a, x⁆` and `⁅d, x⁆` fix `v`, so does `⁅a, d⁆`.
lemma isotropic (h : MinimalMoved U (MulAut.conj b) (MulAut.conj z)) (hU : IsPGroup 3 U)
    (co : Nat.Coprime 3 (Nat.card V)) (hz : z ^ 2 = 1) (hf : ∀ v : V, z v = v → b v = v)
    (hx : x ∈ U) (hi : MulAut.conj z x = x⁻¹) (he : c = ⁅MulAut.conj b x, x⁆)
    (hcz : Commute c z) {v : V} (hv : x v = v) (hn : orbitProd 3 c v = 1)
    {a d : MulAut V} (ha : a ∈ U) (hd : d ∈ U)
    (hax : ⁅a, x⁆ v = v) (hdx : ⁅d, x⁆ v = v) : ⁅a, d⁆ v = v := by
  have hc (t : MulAut V) (ht : t ∈ U) : Commute c t := by
    rw [he]
    exact (h.comm_central hU (h.left _ hx) hx ht).symm
  have h1 (t : MulAut V) (ht : t ∈ U) (htx : ⁅t, x⁆ v = v) : x (t v) = t v := by
    rw [← (h.comm_value_iff hU ht hx).mp htx, hv]
  have h2 (t : MulAut V) (ht : t ∈ U) : orbitProd 3 c (t v) = 1 := by
    rw [← apply_orbitProd_of_commute (hc _ ht), hn, map_one]
  have h3 : x (a (d v)) = a (d v) := by
    have h4 : ⁅a, x⁆ (d v) = d v := by
      rw [← MulAut.mul_apply, (h.comm_central hU ha hx hd).symm.eq, MulAut.mul_apply, hax]
    rw [← (h.comm_value_iff hU ha hx).mp h4, h1 _ hd hdx]
  have hzv := inverted_fixed_space co hz hf hi he hcz hv hn
  have hza := inverted_fixed_space co hz hf hi he hcz (h1 _ ha hax) (h2 _ ha)
  have hzd := inverted_fixed_space co hz hf hi he hcz (h1 _ hd hdx) (h2 _ hd)
  have hzad := inverted_fixed_space co hz hf hi he hcz h3 (h2 _ (U.mul_mem ha hd))
  have hsame {w : V} (hw : z w = w⁻¹) (haw : z (a w) = (a w)⁻¹) :
      MulAut.conj z a w = a w := by
    have hw' : z⁻¹ w = w⁻¹ := z.injective (by rw [MulAut.apply_inv_self, map_inv, hw, inv_inv])
    rw [MulAut.conj_apply, MulAut.mul_apply, MulAut.mul_apply, hw', map_inv, map_inv, haw, inv_inv]
  let k := ⁅a, d⁆
  have hka := h.comm_value hU (h.right _ ha) hd v
  rw [h.comm_z_left hU ha hd, hsame hzd hzad] at hka
  have hk : k⁻¹ v = k v := by
    apply (d * a).injective
    calc (d * a) (k⁻¹ v) = k⁻¹ ((d * a) v) :=
          DFunLike.congr_fun (h.comm_central hU ha hd (U.mul_mem hd ha)).inv_right.eq v
      _ = k⁻¹ ((d * MulAut.conj z a) v) := by rw [MulAut.mul_apply, MulAut.mul_apply, hsame hzv hza]
      _ = (d * MulAut.conj z a) (k⁻¹ v) :=
          DFunLike.congr_fun
            (h.comm_central hU ha hd (U.mul_mem hd (h.right _ ha))).inv_right.symm.eq v
      _ = a (d v) := hka
      _ = (d * a) (k v) := (h.comm_value hU ha hd v).symm
  have hk2 : (k ^ 2) v = v := by rw [pow_two, MulAut.mul_apply, ← hk, MulAut.apply_inv_self]
  have hk3 : k ^ 3 = 1 := h.pow_eq_one hU (by decide) _ (comm_mem ha hd)
  have hkv : (k ^ 3) v = v := by rw [hk3, MulAut.one_apply]
  rwa [show 3 = 2 + 1 from rfl, pow_succ', MulAut.mul_apply, hk2] at hkv

end MathlibExt.GroupTheory.CoprimeAction.Internal.MinimalMoved
