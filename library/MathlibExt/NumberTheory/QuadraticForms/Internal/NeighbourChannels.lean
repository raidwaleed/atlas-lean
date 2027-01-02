/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.ProjectiveTransport
public import MathlibExt.NumberTheory.QuadraticForms.Internal.RootMovement
import Mathlib.Tactic.Ring

/-!
# Checking simultaneous incidence at a neighbour

At an odd moving prime the reverse congruence is checked modulo its square. At
two the move itself supplies the reverse incidence. Transport along other slots
uses a projective substitution, checked on the three labels individually at two
and by identities of binary quadratics at odd primes.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Neighbour

local notation "Vec" => Fin 3 → ℤ

structure Channel where
  src : ℕ
  prime : ℕ
  side : List ℕ
  offsets : ℕ
  data : ℕ

namespace Channel

/- Each record gives the return multiplier in six bits and one substitution per side prime. -/
def record (H : Channel) (t : ℕ) : ℕ :=
  H.data >>> ((6 + 30 * H.side.length) * ((H.offsets >>> (6 * t)) % 64))

def sub (H : Channel) (t q : ℕ) : Substitution :=
  let n := H.record t >>> (6 + 30 * H.side.idxOf q)
  ⟨n % 64, (n >>> 6) % 64, (n >>> 12) % 64, (n >>> 18) % 64, (n >>> 24) % 64⟩

def reverse (H : Channel) (D : Diagram) (t : ℕ) : Bool :=
  let p : ℤ := H.prime
  let b := D.block H.src H.prime
  let e := b.arrow t
  let v := (D.block e.dst H.prime).covector (b.back t)
  decide (b.back t ≤ H.prime) && Receiver.every fun j =>
    decide (p ^ 2 ∣ Substitution.post v e.mat j - p * (H.record t % 64 : ℕ) * b.covector t j)

def sideTwo (H : Channel) (D : Diagram) (t : ℕ) : Bool :=
  let e := (D.block H.src H.prime).arrow t
  decide (H.prime ≠ 2) && (List.range 3).all fun a =>
    let v := (D.block H.src 2).twoLine a
    let v' := (D.block e.dst 2).twoLine ((H.sub t 2).image 2 a)
    Receiver.every fun i => decide ((2 : ℤ) ∣ Receiver.row e.mat v i - v' i)

def checkAt (H : Channel) (D : Diagram) (t : ℕ) : Bool :=
  let e := (D.block H.src H.prime).arrow t
  decide (e.dst = 0) || ((decide (H.prime = 2) || H.reverse D t) && H.side.all fun q =>
    decide (IsCoprime (q : ℤ) H.prime) &&
      if q = 2 then H.sideTwo D t
      else (H.sub t q).check q (D.block H.src q).chart (D.block e.dst q).chart e.mat)

def check (H : Channel) (D : Diagram) : Bool :=
  (List.range (H.prime + 1)).all (H.checkAt D)

variable {H : Channel} {D : Diagram} {z u : Vec} {t : ℕ}

private theorem reverse_sound (h : H.reverse D t = true) (hp : 0 < H.prime) (ho : H.prime ≠ 2)
    (hr : D.root H.src z H.prime t)
    (he : ((D.block H.src H.prime).arrow t).mat *ᵥ z = (H.prime : ℤ) • u) :
    D.root ((D.block H.src H.prime).arrow t).dst u H.prime ((D.block H.src H.prime).back t) := by
  let b := D.block H.src H.prime
  let e := b.arrow t
  let v := (D.block e.dst H.prime).covector (b.back t)
  let p : ℤ := H.prime
  let a : ℤ := (H.record t % 64 : ℕ)
  simp only [reverse, Bool.and_eq_true, Receiver.every_iff, decide_eq_true_eq] at h
  simp only [Diagram.root, ite_eq_right ho] at hr ⊢
  refine ⟨h.1, ?_⟩
  have hd : p ^ 2 ∣ v ⬝ᵥ e.mat *ᵥ z - p * a * (b.covector t ⬝ᵥ z) := by
    rw [dotProduct_mulVec, ← Substitution.post_eq]
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [← mul_assoc, ← sub_mul]
    exact (h.2 i).mul_right _
  have hm : p ^ 2 ∣ p * a * (b.covector t ⬝ᵥ z) := by
    obtain ⟨k, hk⟩ := hr.2
    change b.covector t ⬝ᵥ z = p * k at hk
    exact ⟨a * k, by rw [hk]; ring⟩
  have hd' := dvd_add hd hm
  change e.mat *ᵥ z = p • u at he
  rw [sub_add_cancel, he, dotProduct_smul, smul_eq_mul, sq] at hd'
  have hp' : 0 < p := Int.natCast_pos.mpr hp
  obtain ⟨k,hk⟩ := hd'
  exact ⟨k, mul_left_cancel₀ hp'.ne' (by rw [hk, mul_assoc])⟩

private theorem sideTwo_sound (h : H.sideTwo D t = true) (hc : D.crossed H.src H.prime t u)
    (he : ((D.block H.src H.prime).arrow t).mat *ᵥ z = (H.prime : ℤ) • u)
    (hu : Dyadic.Parity (D.form ((D.block H.src H.prime).arrow t).dst) u)
    (hcop : IsCoprime (2 : ℤ) H.prime) {a : ℕ} (ha : D.root H.src z 2 a) :
    D.root ((D.block H.src H.prime).arrow t).dst u 2 ((H.sub t 2).image 2 a) := by
  simp only [sideTwo, Bool.and_eq_true, decide_eq_true_eq] at h
  have hline := List.all_eq_true.mp h.2 a (List.mem_range.mpr (Nat.lt_succ_of_le ha.1))
  simp only [Receiver.every_iff, Receiver.row_eq, decide_eq_true_eq] at hline
  simp only [Diagram.root, ite_true] at ha ⊢
  exact ⟨Substitution.image_le _ (by decide) _,
    Dyadic.push_two_line hcop (hc.2 h.1) he hline hu ha.2⟩

theorem push (h : H.check D = true) (hp : 0 < H.prime)
    (hr : D.root H.src z H.prime t)
    (he : ((D.block H.src H.prime).arrow t).mat *ᵥ z = (H.prime : ℤ) • u)
    (hne : ((D.block H.src H.prime).arrow t).dst ≠ 0)
    (hc : D.crossed H.src H.prime t u)
    (hu : Dyadic.Parity (D.form ((D.block H.src H.prime).arrow t).dst) u) :
    let b := D.block H.src H.prime
    let k := (b.arrow t).dst
    D.root k u H.prime (b.back t) ∧ ∀ q ∈ H.side, q.Prime →
      ∀ a, D.root H.src z q a → D.root k u q ((H.sub t q).image q a) := by
  have ht := List.all_eq_true.mp h t (List.mem_range.mpr (Nat.lt_succ_of_le hr.1))
  simp only [checkAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨hrev, hs⟩ := ht.resolve_left hne
  constructor
  · by_cases ht : H.prime = 2
    · exact hc.1 ht
    · exact reverse_sound (hrev.resolve_left ht) hp ht hr he
  intro q hq hprime a ha
  have hh := List.all_eq_true.mp hs q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  by_cases htwo : q = 2
  · subst q
    simp only [ite_true, Nat.cast_ofNat] at hh
    exact sideTwo_sound hh.2 hc he hu hh.1 ha
  · let _ : Fact q.Prime := ⟨hprime⟩
    simp only [Diagram.root, ite_eq_right htwo] at hh ha ⊢
    exact ⟨Substitution.image_le _ hprime.pos _, Substitution.transfer hh.2 hh.1 he ha.2⟩

end Channel

structure NetData where
  diagram : Diagram
  channels : List Channel

end NumberTheory.QuadraticForms.Internal.Neighbour
