/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CoprimeAction.Internal.CompatibleShift

/-!
# A three-element orbit for commuting automorphisms

Let `x`, `y` and `c` be automorphisms of a finite abelian group `V` of order prime to `3`, with
`x ^ 3 = c ^ 3 = 1`, `c ≠ 1` commuting with `x` and `y`, and `y x y⁻¹ = x c`. Let `C` be an
abelian subgroup of exponent `3` of the automorphisms, containing `c` and centralizing `x`. Then
some element `v` fixed by `x`, moved by `c`, with orbit product `1` under `c`, is mapped by every
member of `C` to its image under a power of `c` (`exists_shift_scalar`).

Among the nonidentity elements fixed by `x` with orbit product `1` under `c`, take one whose
stabilizer in `C` is largest. For `d` in `C` the orbit products of `v` under `d c ^ i`,
`i = 0, 1, 2`, multiply to `v ^ 3`, so one of them is not the identity. It is fixed by `x`, has
orbit product `1` under `c`, and is fixed by the stabilizer of `v` and by `d c ^ i`; by maximality
`d c ^ i` fixes `v`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CoprimeAction.Internal

open Finset

variable {V : Type} [CommGroup V]

-- As above, some `x`-fixed `v` has `c`-orbit product `1` and equal three-point `c`- and `C`-orbits.
theorem exists_shift_scalar [Finite V] (co : Nat.Coprime 3 (Nat.card V)) (x y c : MulAut V)
    (hx : x ^ 3 = 1) (hc : c ^ 3 = 1) (hc1 : c ≠ 1) (hcx : Commute c x) (hcy : Commute c y)
    (hshift : MulAut.conj y x = x * c) (C : Subgroup (MulAut V)) (hmem : c ∈ C)
    (hab : ∀ d ∈ C, ∀ e ∈ C, Commute d e) (hexp : ∀ d ∈ C, d ^ 3 = 1)
    (hcen : ∀ d ∈ C, Commute d x) :
    ∃ v : V, x v = v ∧ c v ≠ v ∧ orbitProd 3 c v = 1 ∧ ∀ d ∈ C, ∃ i : ℕ, d v = (c ^ i) v := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  -- a nonidentity element with orbit product `1` under `c` is moved by `c`
  have hmoved : ∀ v : V, v ≠ 1 → orbitProd 3 c v = 1 → c v ≠ v := by
    intro v hv hN hcv
    rw [orbitProd_of_apply_eq hcv] at hN
    exact hv (eq_one_of_pow_eq_one_of_coprime co hN)
  -- the candidates
  let S : Set V := {v | v ≠ 1 ∧ x v = v ∧ orbitProd 3 c v = 1}
  let stab : V → Set (MulAut V) := fun v => {d | d ∈ C ∧ d v = v}
  obtain ⟨v₀, hv₀x, hv₀c⟩ := exists_shift_fixed co x y c hx hc hc1 hcx hcy hshift
  have hw₀ : v₀⁻¹ * c v₀ ∈ S := by
    refine ⟨fun h => hv₀c (inv_mul_eq_one.mp h).symm, ?_, ?_⟩
    · rw [map_mul, map_inv, hv₀x, ← MulAut.mul_apply, ← hcx.eq, MulAut.mul_apply, hv₀x]
    · rw [map_mul, map_inv, ← apply_orbitProd_of_commute (Commute.refl c),
        apply_orbitProd_self hc, inv_mul_cancel]
  have hSfin : S.Finite := Set.toFinite S
  obtain ⟨v, hvS, hvmax⟩ := hSfin.toFinset.exists_max_image (fun v => (stab v).ncard)
    ⟨_, hSfin.mem_toFinset.mpr hw₀⟩
  rw [Set.Finite.mem_toFinset] at hvS
  obtain ⟨hv1, hvx, hvN⟩ := hvS
  refine ⟨v, hvx, hmoved v hv1 hvN, hvN, fun d hd => ?_⟩
  -- the orbit products of `v` under `d c ^ i`
  have hdc : Commute c d := hab c hmem d hd
  have hdci : ∀ i : ℕ, d * c ^ i ∈ C := fun i => C.mul_mem hd (C.pow_mem hmem i)
  have hid := prod_orbitProd_mul_pow Nat.prime_three hdc hc v
  have hT : ∏ n ∈ range 3, orbitProd 3 c ((d ^ n) v) = 1 := by
    refine prod_eq_one fun n _ => ?_
    rw [← apply_orbitProd_of_commute (hdc.pow_right n), hvN, map_one]
  rw [hvN, mul_one, hT, mul_one] at hid
  obtain ⟨i, hir, hi⟩ : ∃ i ∈ range 3, orbitProd 3 (d * c ^ i) v ≠ 1 := by
    by_contra hall
    push Not at hall
    rw [prod_eq_one hall] at hid
    exact hv1 (eq_one_of_pow_eq_one_of_coprime co hid.symm)
  set w := orbitProd 3 (d * c ^ i) v with hwdef
  have hcomm : ∀ e ∈ C, Commute (d * c ^ i) e := fun e he => hab _ (hdci i) e he
  have hwx : x w = w := by
    rw [hwdef, apply_orbitProd_of_commute ((hcen d hd).mul_left (hcx.pow_left i)), hvx]
  have hwN : orbitProd 3 c w = 1 := by
    rw [hwdef, orbitProd_orbitProd_of_commute (hab c hmem _ (hdci i)), hvN, map_one]
  have hwS : w ∈ S := ⟨hi, hwx, hwN⟩
  -- the stabilizer of `w` contains that of `v` and `d c ^ i`
  have hsub : stab v ⊆ stab w := by
    rintro e ⟨he, hev⟩
    refine ⟨he, ?_⟩
    rw [hwdef, apply_orbitProd_of_commute (hcomm e he), hev]
  have hdcq : (d * c ^ i) ^ 3 = 1 := by
    rw [(hdc.symm.pow_right i).mul_pow, hexp d hd, ← pow_mul, Nat.mul_comm i 3, pow_mul, hc,
      one_pow, one_mul]
  have hdw : d * c ^ i ∈ stab w := ⟨hdci i, apply_orbitProd_self hdcq v⟩
  have hdv : d * c ^ i ∈ stab v := by
    by_contra hnot
    have hlt : (stab v).ncard < (stab w).ncard :=
      Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hnot (h ▸ hdw)⟩)
        (Set.toFinite _)
    have hle := hvmax w (hSfin.mem_toFinset.mpr hwS)
    omega
  -- so `d` acts on `v` as a power of `c`
  refine ⟨3 - i, ?_⟩
  have h1 : (c ^ i) (d v) = v := by
    rw [← MulAut.mul_apply, ← (hdc.symm.pow_right i).eq]
    exact hdv.2
  have hi3 : i < 3 := mem_range.mp hir
  calc d v = (c ^ (3 - i)) ((c ^ i) (d v)) := by
        rw [← MulAut.mul_apply, ← pow_add, Nat.sub_add_cancel hi3.le, hc, MulAut.one_apply]
    _ = (c ^ (3 - i)) v := by rw [h1]

end MathlibExt.GroupTheory.CoprimeAction.Internal
