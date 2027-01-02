/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.InitialPageTower
public meta import Lean.Elab.Tactic.Omega

/-! Equality of consecutive cycle subobjects detects outgoing vanishing. -/

@[expose] public noncomputable section

namespace CategoryTheory.SpectralSequence

open Limits HomologicalComplex

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- If the actual next cycle subobject equals the current one, the
current outgoing differentials at that spot are zero. -/
theorem initialPage_d_eq_zero_of_cycleSubobject_succ_eq
    (S : SpectralSequence C c r₀) (i : κ) (k : ℕ)
    (h : initialPageCycleSubobject S i (k + 1) = initialPageCycleSubobject S i k) (j : κ) :
    (S.page (r₀ + (k : ℤ)) (by omega)).d i j = 0 := by
  let P := S.page (r₀ + (k : ℤ)) (by omega)
  let s := initialPageStage S i k
  let t := initialPageStage S i (k + 1)
  let a := pullback.fst s.proj (P.iCycles i)
  let b := pullback.snd s.proj (P.iCycles i)
  let _ : Mono s.incl := s.mono_incl
  let _ : Mono t.incl := t.mono_incl
  have hle : Subobject.mk s.incl ≤ Subobject.mk t.incl := h.ge
  let u := Subobject.ofMkLEMk s.incl t.incl hle
  have hu : u ≫ t.incl = s.incl := Subobject.ofMkLEMk_comp hle
  change u ≫ (a ≫ s.incl) = s.incl at hu
  have ha : u ≫ a = 𝟙 s.obj :=
    (cancel_mono s.incl).1
      ((Category.assoc u a s.incl).trans (hu.trans (Category.id_comp s.incl).symm))
  have hc : a ≫ s.proj = b ≫ P.iCycles i := pullback.condition
  have hproj : (u ≫ b) ≫ P.iCycles i = s.proj :=
    (Category.assoc u b (P.iCycles i)).trans
      ((congrArg (fun f => u ≫ f) hc.symm).trans
        ((Category.assoc u a s.proj).symm.trans
          ((congrArg (fun f => f ≫ s.proj) ha).trans (Category.id_comp s.proj))))
  change P.d i j = 0
  let _ : Epi s.proj := initialPageStage_proj_epi S i k
  apply (cancel_epi s.proj).1
  rw [← hproj, Category.assoc, P.iCycles_d, comp_zero, comp_zero]

end CategoryTheory.SpectralSequence
