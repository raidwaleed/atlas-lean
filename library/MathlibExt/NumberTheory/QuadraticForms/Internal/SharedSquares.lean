/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.NormalizedTail
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Periodic masks for normalized square tests

Each schedule has a representative coefficient `c` and a list of trial multipliers.
The mask of residues `a` for which `-c a` passes every slot can be rotated by the
square of each multiplier. To reuse a schedule, check that the actual coefficient
belongs to the same unit square class at each slot.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.Tail

structure Shared where
  slots : List ℤ
  omitted : List ℕ
  c : ℤ
  trials : List ℕ

namespace Shared

def check (H : Shared) : Bool :=
  let L := period H.slots
  let b := Mask.rule H.slots (-H.c) 0 L
  let need := (Part.mk 1 H.omitted).aux L
  decide (0 < L) && H.omitted.all (fun p => decide (p ∣ L)) &&
    Mask.includes (Mask.union (fun (u : ℕ) => Mask.shift b L (-(u : ℤ) ^ 2) L) H.trials) need

private theorem translate {L : ℕ} {p c : ℤ} {u a : ℕ} (hl : 0 < L) (hp : p ∣ (L : ℤ))
    (h : (Mask.signed p (-c) 0 L).testBit (((a : ℤ) + -(u : ℤ) ^ 2) % L).toNat = true) :
    Pass p (c * ((u : ℤ) ^ 2 - a)) := by
  refine scale isCoprime_one_left ?_ (Mask.signed_sound h)
  rw [one_pow, one_mul, Int.toNat_of_nonneg
    (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hl.ne')), Int.emod_def]
  apply hp.trans
  exact ⟨-(c * (((a : ℤ) + -(u : ℤ) ^ 2) / L)), by ring⟩

theorem cover {H : Shared} {P : Part} {r : List ℤ} (h : H.check = true)
    (hs : H.slots = P.remaining r) (ho : H.omitted = P.omitted) :
    NormalCover P r (fun _ => H.c) H.trials := by
  simp only [check, hs, ho, Bool.and_eq_true, decide_eq_true_eq] at h
  intro a ha hne
  have hf : (Part.mk 1 P.omitted).fits a := ⟨one_dvd a, hne⟩
  have hb := Part.aux_bit hf h.1.1
  rw [Nat.mod_eq_of_lt ha] at hb
  obtain ⟨u,hu,ht⟩ := Mask.of_union (Mask.includes.get h.2 hb)
  refine ⟨u, hu, fun p hp => ?_⟩
  exact translate h.1.1 (divides hp) (Mask.of_inter (Mask.of_shift h.1.1 ht) p hp)

def matchesClass (H : Shared) (D : ℤ) : Bool :=
  H.slots.all fun p =>
    (Mask.squares p.natAbs H.c false).testBit (D % p.natAbs).toNat

theorem classes {H : Shared} {D t : ℤ} (h : H.matchesClass D = true)
    (hl : 0 < period H.slots) (hu : IsCoprime (D * t ^ 2) (period H.slots : ℤ)) :
    ∀ p ∈ H.slots, ∃ v : ℤ, IsCoprime v p ∧ p ∣ D - H.c * v ^ 2 := by
  intro p hp
  have hd := divides hp
  have hn : p ≠ 0 := by
    rintro rfl
    have := zero_dvd_iff.mp hd
    omega
  obtain ⟨v,he,_⟩ := Mask.square_hit (Int.natAbs_pos.mpr hn) (List.all_eq_true.mp h _ hp)
  have hv : p ∣ D - H.c * v ^ 2 := by simpa using Int.modEq_iff_dvd.mp he
  have hc : IsCoprime D p := (hu.of_isCoprime_of_dvd_right hd).of_isCoprime_of_dvd_left
    (dvd_mul_right _ _)
  have hh : IsCoprime (H.c * v ^ 2) p := by
    obtain ⟨a,b,hab⟩ := hc
    obtain ⟨k,hk⟩ := hv
    exact ⟨a, b + a * k, by linear_combination hab - a * hk⟩
  have hdiv : v ∣ H.c * v ^ 2 := (dvd_pow (dvd_refl v) (by decide : 2 ≠ 0)).mul_left _
  exact ⟨v, hh.of_isCoprime_of_dvd_left hdiv, hv⟩

end Shared

end NumberTheory.QuadraticForms.Internal.Sieve.Tail
