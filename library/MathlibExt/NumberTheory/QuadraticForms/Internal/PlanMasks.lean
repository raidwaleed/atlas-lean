/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.TailSide
public import MathlibExt.NumberTheory.QuadraticForms.Internal.AffineTransfer

/-!
# Transfer tests along an affine progression

For a fixed dyadic level, remove the first slot of each eligible signed rule.
On the resulting odd lists apply the ordinary affine square test. Also allow the
square-divisor test regardless of level. An initial direct move at two needs no
additional slot.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.Tail

open Neighbour

def eligible (k : ℕ) (r : List ℤ) : Bool :=
  match r with
  | [] => false
  | s :: xs =>
    decide ((s = 2 ∧ 1 ≤ k) ∨ (s = -2 ∧ 2 ≤ k)) && xs.all (fun p => p.natAbs != 2)

def restricted (S : Stage) (P : Plan) (k : ℕ) : Stage :=
  ⟨S.T, S.test, S.direct, (P.rules.filter (eligible k)).map List.tail⟩

def transferBits (S : Stage) (P : Plan) (k width : ℕ) (d c : ℤ) : ℕ :=
  if k = 3 then Mask.interval width
  else Mask.along (restricted S P k) (Receiver.det S.T) d c width

private theorem allowed {S : Stage} {P : Plan} {k : ℕ} {g l : ℤ}
    (hl : 0 < l) (hc : IsCoprime l S.T.det) (hd : l ^ 2 ∣ g)
    (h : (restricted S P k).allows g l) (hk : k ≤ level g P.directTwo) :
    Plan.squareDivisor S g ∨ P.permits g := by
  rcases h with h | ⟨_, r, hr, hp⟩
  · exact Or.inl ⟨l, h, hl, hc, hd⟩
  obtain ⟨r', hm, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hm, hv⟩ := List.mem_filter.mp hm
  cases r' with
  | nil => simp [eligible] at hv
  | cons s r =>
    simp only [eligible, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hx : ∀ p ∈ r, Pass p g := hp
    right
    rcases hv.1 with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
    · apply ticket_sound (k := 1) _ (level_sound (by decide) (by simp) (hn.trans hk)) hx
      simp [ticket, hv.2, hm]
    · apply ticket_sound (k := 2) _ (level_sound (by decide) (by simp) (hn.trans hk)) hx
      simp [ticket, hv.2, hm]

theorem transferBits_sound {S : Stage} {P : Plan} {k width i : ℕ} {d c g : ℤ}
    (h : (transferBits S P k width d c).testBit i = true)
    (he : g = c + d * i) (hk : k ≤ level g P.directTwo) :
    Plan.squareDivisor S g ∨ P.permits g := by
  unfold transferBits at h
  split at h
  next h3 =>
    subst k
    have hh := level_sound (by decide : 0 < 3) (by simp : (16 : ℤ) ∣ g - g) hk
    rcases hh with hd | ⟨heq, _⟩ | ⟨heq, _⟩
    · exact Or.inr (Or.inl hd)
    · contradiction
    · contradiction
  next =>
    obtain ⟨l, hl, hc, hd, hv⟩ := Mask.along_sound h
    rw [Receiver.det_eq] at hc
    subst g
    exact allowed hl hc hd hv hk

end NumberTheory.QuadraticForms.Internal.Sieve.Tail
