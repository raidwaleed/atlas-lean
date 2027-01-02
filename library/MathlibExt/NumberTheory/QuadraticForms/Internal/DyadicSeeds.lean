/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.ReceiveFour
public import MathlibExt.NumberTheory.QuadraticForms.Internal.ReceiverCertificate

/-!
# Local tests at two for the ternaries with a dyadic slot

Search for a vector with even pairings whose value is minus the determinant modulo
eight, and for nonsingular zeros of the translated equations modulo two. These
checks depend only on the ternary matrix. The entries of the last column are not
restricted to canonical rows.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Dyadic

local notation "Vec" => Fin 3 → ℤ
local notation "Gram" => Matrix (Fin 3) (Fin 3) ℤ

private def someVector (n : ℕ) (f : Vec → Bool) : Bool :=
  (List.range n).any fun i => (List.range n).any fun j => (List.range n).any fun k =>
    f ![(i : ℤ), (j : ℤ), (k : ℤ)]

private theorem witness {n : ℕ} {f : Vec → Bool} (h : someVector n f = true) :
    ∃ x, f x = true := by
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hi
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hj
  exact ⟨_, hk⟩

def evenPairings (T : Gram) (v : Vec) : Bool :=
  Receiver.every fun i => decide ((2 : ℤ) ∣ Receiver.row T v i)

theorem evenPairings_iff (T : Gram) (v : Vec) : evenPairings T v = true ↔ Parity T v := by
  simp only [evenPairings, Parity, Receiver.every_iff, Receiver.row_eq, decide_eq_true_eq]

private def test (T : Gram) : Bool :=
  (someVector 2 fun u => evenPairings T u &&
    decide ((8 : ℤ) ∣ Receiver.val T u + Receiver.det T)) &&
  Receiver.cube 2 fun b => ([0, 1] : List ℤ).all fun t => someVector 2 fun x =>
    decide ((4 : ℤ) ∣ Receiver.val T x + 2 * Keys.dot b x + 2 * t) &&
      ([0, 1, 2] : List (Fin 3)).any fun i => decide (¬ (2 : ℤ) ∣ Receiver.row T x i + b i)

private theorem test_sound {T : Gram} (h : test T = true) : Seed T ∧ Seeds T := by
  rw [test, Bool.and_eq_true] at h
  obtain ⟨v, hv⟩ := witness h.1
  simp only [Bool.and_eq_true, evenPairings_iff, Receiver.val_eq, Receiver.det_eq,
    decide_eq_true_eq] at hv
  refine ⟨⟨v, hv⟩, ?_⟩
  intro b hb t hlo hhi
  have hmem : t ∈ ([0, 1] : List ℤ) := by simp; omega
  obtain ⟨x, hx⟩ := witness (List.all_eq_true.mp (Receiver.cube_sound h.2 b hb) t hmem)
  rw [Bool.and_eq_true] at hx
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hx.2
  refine ⟨x, i, ?_, ?_⟩
  · simpa only [Receiver.row_eq, decide_eq_true_eq] using hi
  · simpa only [Keys.dot_eq, Receiver.val_eq, decide_eq_true_eq] using hx.1

def stagesAtTwo : List Stage :=
  [stage5, stage12, stage13, stage14, stage15, stage22, stage24, stage28, stage30, stage33]

theorem seeds_of_mem {S : Stage} (hs : S ∈ stagesAtTwo) : Seed S.T ∧ Seeds S.T := by
  have h : stagesAtTwo.all (fun A => test A.T) = true := by decide +kernel
  exact test_sound (List.all_eq_true.mp h S hs)

end NumberTheory.QuadraticForms.Internal.Dyadic
