/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.ChartedSlot
public import MathlibExt.NumberTheory.QuadraticForms.Internal.ReceiverCertificate
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Checking a prime block of a neighbour diagram

An entry consists of the destination, its reverse label and a matrix, packed as a natural
number. The indices are zero for infinity and one plus the finite coordinate otherwise.
All tests evaluate integer identities. The search that produced the matrices is not used
in the proof of soundness.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Neighbour

local notation "Gram3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "Vec3" => Fin 3 → ℤ

/- A block of `p+1` possible moves together with their common projective chart. -/
structure Block where
  /- The denominator. -/
  p : ℕ
  /- Coefficients of the binary quadratic in the incident-label test. -/
  chart : Chart
  /- Packed moves, least significant record first. -/
  data : ℕ

namespace Block

/- A field of a packed record, translated back to its signed range. -/
def field (n pos bits : ℕ) (bias : ℤ) : ℤ := (((n >>> pos) % 2 ^ bits : ℕ) : ℤ) - bias

/- Matrix part of a record. The disjoint field widths are 7,8,9,7,8,9,7,7,8 bits. -/
def numerator (n : ℕ) : Gram3 :=
  !![field n 8 7 65, field n 15 8 92, field n 23 9 175;
     field n 32 7 60, field n 39 8 75, field n 47 9 203;
     field n 56 7 42, field n 63 7 48, field n 70 8 83]

/- The `i`th move as a numerator and a denominator. -/
def arrow (b : Block) (i : ℕ) : Arrow ℕ :=
  let n := b.data >>> (78 * i)
  ⟨n % 4, b.p, numerator n⟩

/- The stored label of the reverse line. The check of a block does not test it. At an odd prime, a
checked channel certifies that the moved vector meets that line if the move does not end at vertex
zero. At two, `checkEdge` certifies it. -/
def back (b : Block) (i : ℕ) : ℕ := (b.data >>> (78 * i + 2)) % 64

/- The covector for a given label in the chart. -/
def covector (b : Block) : ℕ → Vec3
  | 0 => b.chart.a
  | t + 1 => fun i => b.chart.a i * (t : ℤ) ^ 2 + b.chart.b i * t + b.chart.c i

/- An explicit pivot witnessing proportionality modulo the denominator. -/
def pivot (p : ℤ) (v : Vec3) (M : Gram3) (j : Fin 3) : Bool :=
  decide (IsCoprime p (v j)) && Receiver.every fun k => Receiver.every fun t =>
    decide (p ∣ v j * M k t - M k j * v t)

/- Check the numerator, destination and incidence of a move. -/
def checkMove (b : Block) (B : Gram3) (form : ℕ → Gram3) (i : ℕ) : Bool :=
  let e := b.arrow i
  let v := b.covector i
  let f := pivot b.p v e.mat
  (f 0 || f 1 || f 2) && Receiver.every fun j => Receiver.every fun k =>
    decide (Receiver.pull (form e.dst) e.mat j k = (b.p : ℤ) ^ 2 * B j k)

/- Check the three-by-three discriminant identity. -/
def checkChart (b : Block) (B : Gram3) (d : ℤ) : Bool :=
  let C := b.chart
  Receiver.every fun i => Receiver.every fun j =>
    decide ((b.p : ℤ) ∣ C.b i * C.b j - 2 * (C.a i * C.c j + C.c i * C.a j) + d * B i j)

/- Check a full block, including all projective indices. -/
def check (b : Block) (B : Gram3) (form : ℕ → Gram3) (d : ℤ) : Bool :=
  decide (0 < b.p ∧ IsCoprime (b.p : ℤ) d) && b.checkChart B d &&
    (List.range (b.p + 1)).all (b.checkMove B form)

private theorem pivot_sound {p : ℤ} {v : Vec3} {M : Gram3} {j : Fin 3} (h : pivot p v M j = true) :
    IsCoprime p (v j) ∧ ∀ k t : Fin 3, p ∣ v j * M k t - M k j * v t := by
  simpa only [pivot, Bool.and_eq_true, Receiver.every_iff, decide_eq_true_eq] using h

/- A checked move is a rational isometry and its kernel includes the indicated line condition. -/
theorem move_sound {b : Block} {B : Gram3} {form : ℕ → Gram3} {d : ℤ}
    (h : b.check B form d = true) {i : ℕ} (hi : i ≤ b.p) :
    (b.arrow i).valid form B d ∧ (b.arrow i).annihilates (b.covector i) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hm := List.all_eq_true.mp h.2 i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  simp only [checkMove, Bool.and_eq_true, Bool.or_eq_true, Receiver.every_iff,
    decide_eq_true_eq, Receiver.pull_eq] at hm
  refine ⟨⟨?_, h.1.1.2, ?_⟩, ?_⟩
  · change 0 < (b.p : ℤ)
    exact_mod_cast h.1.1.1
  · ext j k
    exact hm.2 j k
  · rcases hm.1 with (h0 | h1) | h2
    · exact ⟨0, pivot_sound h0⟩
    · exact ⟨1, pivot_sound h1⟩
    · exact ⟨2, pivot_sound h2⟩

/- A checked chart satisfies the discriminant identity over the integers modulo its prime. -/
theorem chart_sound {b : Block} {B : Gram3} {form : ℕ → Gram3} {d : ℤ}
    (h : b.check B form d = true) : b.chart.identity B d b.p := by
  simp only [check, Bool.and_eq_true, checkChart, Receiver.every_iff, decide_eq_true_eq] at h
  exact h.1.2

/- A numerical code for a projective parameter. -/
def index {p : ℕ} : Option (ZMod p) → ℕ
  | none => 0
  | some t => t.val + 1

theorem index_injective {p : ℕ} [Fact p.Prime] : Function.Injective (@index p) := by
  rintro (_ | t) (_ | u) h
  · rfl
  · simp [index] at h
  · simp [index] at h
  · have hv : t.val = u.val := Nat.succ.inj h
    have he := congrArg (fun n : ℕ => (n : ZMod p)) hv
    simpa only [ZMod.natCast_zmod_val] using congrArg some he

end Block

end NumberTheory.QuadraticForms.Internal.Neighbour
