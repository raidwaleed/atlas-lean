/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.OddMark
public import MathlibExt.NumberTheory.QuadraticForms.Internal.DyadicArrows
import Mathlib.Tactic.Ring

/-!
# The mark along mixed sequences of moves

Before the first dyadic move we have a lift of the original shift. Once a dyadic
move is used, we instead retain the annihilator at the odd part of the determinant.
Both kinds of point have even pairings. A prime-to-determinant move respects either
kind, and both give a marked representation on reaching the target.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Neighbour

open _root_.NumberTheory.QuadraticForms.Internal.Dyadic

local notation "Vec" => Fin 3 → ℤ
local notation "Gram" => Matrix (Fin 3) (Fin 3) ℤ

def Transit (A : Extension) (m : ℕ) (w : ℤ) (B : Gram) (y : Vec) : Prop :=
  B.det = A.T.det ∧ A.T.det ≠ 0 ∧ Parity B y ∧
    (Point A m w B y ∨ ∃ q, Form A.T q ∧ OddPoint A m w q B y)

namespace Transit

variable {A : Extension} {m : ℕ} {w q : ℤ} {B : Gram} {y : Vec}

protected theorem start (hd : A.T.det ≠ 0) (he : (2 : ℤ) ∣ A.T.det) (hb : B.det = A.T.det)
    (hy : Point A m w B y) : Transit A m w B y := by
  refine ⟨hb, hd, ?_, Or.inl hy⟩
  obtain ⟨⟨P, a, _, hc, hp, hz⟩, _⟩ := hy
  have h := (transport_modulus hd hb hc hp hz (A.shift_radical w)).1
  exact fun i => he.trans (h i)

theorem norm (h : Transit A m w B y) : y ⬝ᵥ B *ᵥ y = -A.T.det * A.residual m w := by
  rcases h.2.2.2 with h | ⟨_, _, h⟩
  · exact h.2
  · exact h.2.2.1

theorem odd (h : Transit A m w B y) (ht : Form A.T q) : OddPoint A m w q B y := by
  rcases h.2.2.2 with hp | ⟨r, hr, hp⟩
  · exact odd_point_start ht h.1 hp
  · have he := hr.2.2.1.symm.trans ht.2.2.1
    rwa [show q = r by omega]

theorem finish (h : Transit A m w A.T y) (hu : A.uniqueMark w) : A.marked m w := by
  rcases h.2.2.2 with ⟨⟨_, _, _, hc, he, hm⟩, hn⟩ | ⟨q, ht, hp⟩
  · exact Extension.marked_of_return h.2.1 hu hc he hn hm
  · exact odd_point_return ht hu hp

variable {ι : Type} {e : Arrow ι} {C : ι → Gram}

theorem step (h : Transit A m w B y) (hc : (C e.dst).det = A.T.det)
    (he : e.valid C B A.T.det) (ho : IsCoprime e.p 2) (hu : e.usable y) :
    ∃ z : Vec, e.mat *ᵥ y = e.p • z ∧ Transit A m w (C e.dst) z := by
  choose z hz using hu
  have hv : e.mat *ᵥ y = e.p • z := funext hz
  have hd := hc.trans h.1.symm
  have hn : B.det ≠ 0 := h.1.symm ▸ h.2.1
  have hm (i) : (2 : ℤ) ∣ e.p * z i - (e.mat *ᵥ y) i := by
    rw [hz i, sub_self]; exact dvd_zero _
  have hp := (transport_modulus hn hd ho he.2.2 hm h.2.2.1).1
  refine ⟨z, hv, hc, h.2.1, hp, ?_⟩
  rcases h.2.2.2 with h' | ⟨q, ht, h'⟩
  · obtain ⟨hl, hv'⟩ := h'.1.step he.1 he.2.1 he.2.2 hv
    exact Or.inl ⟨hl, hv'.trans h'.2⟩
  · have hq : q ∣ A.T.det := by rw [ht.2.2.1]; exact dvd_mul_left _ _
    have he' : e.valid C B q := ⟨he.1, he.2.1.of_isCoprime_of_dvd_right hq, he.2.2⟩
    exact Or.inr ⟨q, ht, odd_point_step hn hd he' h' hv hp⟩

theorem step_two (h : Transit A m w B y) (ht : Form A.T q) (hc : (C e.dst).det = A.T.det)
    (he : e.valid C B q) (hp : e.p = 2) {v back : Vec}
    (ha : ∀ x, Box 8 x → Parity B x → Incident B x v → EdgeTest e (C e.dst) back x)
    (hi : Incident B y v) :
    ∃ z : Vec, e.mat *ᵥ y = e.p • z ∧ Transit A m w (C e.dst) z ∧ Incident (C e.dst) z back := by
  obtain ⟨z, hz, hz', hb⟩ := two_arrow_of_box hp ha h.2.2.1 hi
  have hn : B.det ≠ 0 := h.1.symm ▸ h.2.1
  have h' := odd_point_step hn (hc.trans h.1.symm) he (h.odd ht) hz hz'
  exact ⟨z, hz, ⟨hc, h.2.1, hz', Or.inr ⟨q, ht, h'⟩⟩, hb⟩

end Transit

end NumberTheory.QuadraticForms.Internal.Neighbour
