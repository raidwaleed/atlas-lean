/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CoprimeAction.Internal.CompatibleThree
public import MathlibExt.GroupTheory.CoprimeAction.Internal.CompatibleOrbit

/-!
# Two commutator coordinates at the prime three

Let `V` be a finite abelian group of order prime to three, and let `b` and `z` be automorphisms
of `V`. Suppose `z ^ 2 = 1` and `b` fixes the `z`-fixed points of `V` pointwise. Let `U` be a
`3`-group of automorphisms of `V` satisfying `MinimalMoved` for conjugation by `b` and `z`.
Take `x ∈ U` inverted by conjugation by `z` such that `y = b x b⁻¹` does not commute with `x`.

For `c = [y, x]`, choose a point `v` fixed by `x` but moved by `c`, with `v * c(v) * c²(v) = 1`,
such that every element of the centre of `U` acts on `v` as a power of `c`. The commutators
against `x` and `y` evaluated at `v` give two coordinates, each with three possible values.
If `s, t ∈ U` have the same coordinates, `s * t⁻¹` belongs to the radical of the pairing at `v`.
The radical is proper and invariant, so `b` centralizes `s * t⁻¹` by minimality.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CoprimeAction.Internal.MinimalMoved

open Subgroup
open scoped commutatorElement

variable {V : Type} [CommGroup V] [Finite V] {U : Subgroup (MulAut V)} {b z : MulAut V}
  {x y c a : MulAut V} {v : V}

private lemma fixed_of_radical (h : MinimalMoved U (MulAut.conj b) (MulAut.conj z))
    (hU : IsPGroup 3 U) (hx : x ∈ U) (hy : y ∈ U) (hne : ⁅y, x⁆ v ≠ v)
    (ha : a ∈ U) (hrad : ∀ d ∈ U, ⁅a, d⁆ v = v) : MulAut.conj b a = a := by
  let D : Subgroup (MulAut V) := {
    carrier := {t | t ∈ U ∧ ∀ d ∈ U, ⁅t, d⁆ v = v}
    one_mem' := ⟨U.one_mem, fun d _ => by simp⟩
    mul_mem' := fun {s t} hs ht => ⟨U.mul_mem hs.1 ht.1, fun d hd => by
      rw [h.comm_mul_left hU hs.1 ht.1 hd, MulAut.mul_apply, ht.2 d hd, hs.2 d hd]⟩
    inv_mem' := fun {s} hs => ⟨U.inv_mem hs.1, fun d hd => by
      rw [h.comm_inv_left hU hs.1 hd, ← commutatorElement_inv]
      exact (⁅s, d⁆ : MulAut V).injective (by rw [MulAut.apply_inv_self, hs.2 d hd])⟩ }
  have hlt : D < U := lt_of_le_not_ge (fun _ ht => ht.1) (fun hle => hne ((hle hy).2 x hx))
  refine h.minimal D hlt ?_ ?_ a ⟨ha, hrad⟩
  · rintro t ⟨ht, htv⟩
    refine ⟨h.left _ ht, fun d hd => ?_⟩
    obtain ⟨u, hu, rfl⟩ := surjOn h.left hd
    rw [← map_commutatorElement, h.commutator_fixed hU _ (commutator_mem_commutator ht hu),
      htv _ hu]
  · rintro t ⟨ht, htv⟩
    refine ⟨h.right _ ht, fun d hd => ?_⟩
    rw [h.comm_z_left hU ht hd]
    exact (⁅t, d⁆ : MulAut V).injective (by rw [MulAut.apply_inv_self, htv d hd])

private lemma radical_of_two_coordinates (h : MinimalMoved U (MulAut.conj b) (MulAut.conj z))
    (hU : IsPGroup 3 U) (hx : x ∈ U) (hy : y ∈ U) (ha : a ∈ U)
    (hay : ⁅a, y⁆ v = v)
    (hiso : ∀ t ∈ U, ⁅t, x⁆ v = v → ⁅a, t⁆ v = v)
    (hval : ∀ d ∈ U, ∃ i : ℕ, ⁅d, x⁆ v = (⁅y, x⁆ ^ i) v) :
    ∀ d ∈ U, ⁅a, d⁆ v = v := by
  intro d hd
  obtain ⟨i, hi⟩ := hval d hd
  have hiU := U.pow_mem hy i
  let t := (y ^ i)⁻¹ * d
  have ht : t ∈ U := U.mul_mem (U.inv_mem hiU) hd
  have htfix : ⁅t, x⁆ v = v := by
    unfold t
    rw [h.comm_mul_left hU (U.inv_mem hiU) hd hx, h.comm_inv_left hU hiU hx,
      ← commutatorElement_inv, ← (h.comm_central hU hy hx hy).commutatorElement_pow_left,
      MulAut.mul_apply, hi, MulAut.inv_apply_self]
  have hay' : ⁅a, y ^ i⁆ v = v := by
    rw [← (h.comm_central hU ha hy hy).commutatorElement_pow_right]
    exact MulAction.mem_stabilizer_iff.mp ((MulAction.stabilizer (MulAut V) v).pow_mem
      (MulAction.mem_stabilizer_iff.mpr hay) i)
  have he : y ^ i * t = d := mul_inv_cancel_left _ _
  rw [← he, h.comm_mul_right hU ha hiU ht, MulAut.mul_apply, hiso _ ht htfix, hay']

private lemma same_value (h : MinimalMoved U (MulAut.conj b) (MulAut.conj z))
    (hU : IsPGroup 3 U) {s t : MulAut V} (hs : s ∈ U) (ht : t ∈ U) (hx : x ∈ U)
    (he : ⁅s, x⁆ v = ⁅t, x⁆ v) : ⁅s * t⁻¹, x⁆ v = v := by
  rw [h.comm_mul_left hU hs (U.inv_mem ht) hx, h.comm_inv_left hU ht hx,
    ← commutatorElement_inv t x, (h.comm_central hU ht hx (comm_mem hs hx)).inv_right.eq,
    MulAut.mul_apply, he, MulAut.inv_apply_self]

-- For `U` as in the overview, use nine labels so `F s = F t` implies `b` centralizes `s * t⁻¹`.
lemma nine_values (h : MinimalMoved U (MulAut.conj b) (MulAut.conj z)) (hU : IsPGroup 3 U)
    (co : Nat.Coprime 3 (Nat.card V)) (hz : z ^ 2 = 1) (hf : ∀ v : V, z v = v → b v = v)
    (hx : x ∈ U) (hi : MulAut.conj z x = x⁻¹) (hne : ⁅MulAut.conj b x, x⁆ ≠ 1) :
    ∃ F : U → Fin 3 × Fin 3, ∀ s t : U, F s = F t →
      MulAut.conj b ((s : MulAut V) * (t : MulAut V)⁻¹) = (s : MulAut V) * (t : MulAut V)⁻¹ := by
  let y := MulAut.conj b x
  let c := ⁅y, x⁆
  let C := U ⊓ centralizer (U : Set (MulAut V))
  have hy : y ∈ U := h.left _ hx
  have hc : c ∈ C := ⟨comm_mem hy hx, mem_centralizer_iff.mpr fun _ hw =>
    (h.comm_central hU hy hx hw).eq⟩
  have hpow := h.pow_eq_one hU (by decide)
  have hc3 : c ^ 3 = 1 := hpow _ hc.1
  have hcx : Commute c x := (h.comm_central hU hy hx hx).symm
  have hcy : Commute c y := (h.comm_central hU hy hx hy).symm
  have hcz : Commute c z := (mul_inv_eq_iff_eq_mul.mp
    (show z * c * z⁻¹ = c from h.comm_fixed_of_inverted hU hy hx (h.inverted_image hi) hi)).symm
  have hshift : MulAut.conj y x = x * c := conj_eq_commutatorElement_mul.trans hcx.eq
  obtain ⟨v, hv, hcv, hn, hval⟩ := exists_shift_scalar co x y c (hpow _ hx) hc3 hne hcx hcy
    hshift C hc (fun _ hd _ he => (mem_centralizer_iff.mp hd.2 _ he.1).symm)
    (fun _ hd => hpow _ hd.1) (fun _ hd => (mem_centralizer_iff.mp hd.2 _ hx).symm)
  have hvalues (d : U) (a : MulAut V) (ha : a ∈ U) :
      ∃ i : Fin 3, ⁅(d : MulAut V), a⁆ v = (c ^ (i : ℕ)) v := by
    obtain ⟨j, hj⟩ := hval _ ⟨comm_mem d.2 ha, mem_centralizer_iff.mpr fun _ hw =>
      (h.comm_central hU d.2 ha hw).eq⟩
    refine ⟨⟨j % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩
    rw [Fin.val_mk, ← pow_eq_pow_mod _ hc3, hj]
  choose X hX using fun d => hvalues d x hx
  choose Y hY using fun d => hvalues d y hy
  refine ⟨fun d => (X d, Y d), fun s t hst => ?_⟩
  have ha := U.mul_mem s.2 (U.inv_mem t.2)
  have h1 : X s = X t := congrArg Prod.fst hst
  have h2 : Y s = Y t := congrArg Prod.snd hst
  have hax := h.same_value hU s.2 t.2 hx ((hX s).trans (by rw [h1, hX t]))
  have hay := h.same_value hU s.2 t.2 hy ((hY s).trans (by rw [h2, hY t]))
  apply h.fixed_of_radical hU hx hy hcv ha
  refine h.radical_of_two_coordinates hU hx hy ha hay ?_ ?_
  · intro e he hefix
    exact h.isotropic hU co hz hf hx hi (c := c) rfl hcz hv hn ha he hax hefix
  · intro d hd
    exact ⟨(X ⟨d, hd⟩).val, hX ⟨d, hd⟩⟩

end MathlibExt.GroupTheory.CoprimeAction.Internal.MinimalMoved
