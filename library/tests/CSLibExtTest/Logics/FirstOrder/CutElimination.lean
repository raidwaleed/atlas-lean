/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.FirstOrder.CutElimination

/-!
# Cut elimination on small sequents

* The rule `structural` gives `[A, A ⟹ ⊥] ⊢ ⊥` a cut-free derivation.
* Cut-free derivations are sound, so by cut elimination the calculus with cut does not derive
  `⊥` from the empty context.
* Cut elimination needs infinitely many variables. The sequent `[P x] ⊢ ∀ y, ∃ z, P z` is
  derivable with a cut on `∃ z, P z`, but if `x` is the only variable, there is no cut-free
  derivation: the rule `allR` has to drop `P x` first, and without it `∃ z, P z` does not follow.
-/

open FirstOrder FirstOrder.Language Cslib.Logic.FOL Cslib.Logic.FOLCutEliminationWanted

namespace CSLibExtTest.Logics.FirstOrder.CutElimination

section General

variable {L : Language} {α : Type*} [DecidableEq α]

example (A : L.Formula α) : CutFreeSequent [A, A.imp ⊥] ⊥ :=
  .structural (Γ := [A.imp ⊥, A]) (by simp) (.impL (.ax (by simp)) (.botE (by simp)))

-- The same sequent from a derivation with a cut on `A ⟹ ⊥`.
example [Infinite α] (A : L.Formula α) : CutFreeSequent [A, A.imp ⊥] ⊥ :=
  fol_cut_elimination
    (.cut (φ := A.imp ⊥) (.ax (by simp)) (.impL (.ax (by simp)) (.botE (by simp))))

/-- Cut-free derivations are sound in every structure. -/
private theorem sound {M : Type*} [L.Structure M] {Γ : List (L.Formula α)} {φ : L.Formula α}
    (h : CutFreeSequent Γ φ) : ∀ v : α → M, (∀ ψ ∈ Γ, ψ.Realize v) → φ.Realize v := by
  induction h with
  | ax h => exact fun v hΓ ↦ hΓ _ h
  | botE h => exact fun v hΓ ↦ (Formula.realize_bot.mp (hΓ _ h)).elim
  | impR _ ih =>
    exact fun v hΓ ↦ Formula.realize_imp.mpr fun hφ ↦
      ih v (List.forall_mem_cons.mpr ⟨hφ, hΓ⟩)
  | impL _ _ ih₁ ih₂ =>
    intro v hΓ
    obtain ⟨hi, hΓ⟩ := List.forall_mem_cons.mp hΓ
    exact ih₂ v (List.forall_mem_cons.mpr ⟨Formula.realize_imp.mp hi (ih₁ v hΓ), hΓ⟩)
  | @allR Γ φ x hx hxφ _ ih =>
    intro v hΓ
    refine (realize_all_formula φ v).mpr fun a ↦ ?_
    have agree {n : ℕ} (ψ : L.BoundedFormula α n) (hψ : x ∉ ψ.freeVarFinset) :
        ∀ b ∈ ψ.freeVarFinset, Function.update v x a b = v b := fun b hb ↦
      Function.update_of_ne (fun h : b = x ↦ hψ (h ▸ hb)) a v
    have h := ih (Function.update v x a) fun ψ hψ ↦
      (realize_congr (agree ψ (hx ψ hψ)) _).mpr (hΓ ψ hψ)
    rwa [realize_instantiate_formula, realize_congr (agree φ hxφ), Term.realize_var,
      Function.update_self] at h
  | @allL Γ φ ψ t _ ih =>
    intro v hΓ
    obtain ⟨ha, hΓ⟩ := List.forall_mem_cons.mp hΓ
    exact ih v (List.forall_mem_cons.mpr
      ⟨(realize_instantiate_formula t φ v).mpr ((realize_all_formula φ v).mp ha _), hΓ⟩)
  | @byContra Γ φ _ ih =>
    intro v hΓ
    by_contra hφ
    exact Formula.realize_bot.mp
      (ih v (List.forall_mem_cons.mpr ⟨Formula.realize_not.mpr hφ, hΓ⟩))
  | refl t => exact fun v _ ↦ Formula.realize_equal.mpr rfl
  | @subst Γ φ s t _ _ ih₁ ih₂ =>
    intro v hΓ
    rw [realize_instantiate_formula, ← Formula.realize_equal.mp (ih₁ v hΓ),
      ← realize_instantiate_formula]
    exact ih₂ v hΓ
  | structural hs _ ih => exact fun v hΓ ↦ ih v fun ψ hψ ↦ hΓ ψ (hs hψ)

example [Infinite α] : ¬ Sequent ([] : List (L.Formula α)) ⊥ := fun h ↦ by
  let _ : L.Structure Unit := ⟨fun _ _ ↦ (), fun _ _ ↦ True⟩
  exact Formula.realize_bot.mp (sound (fol_cut_elimination h) (fun _ ↦ ()) (by simp))

end General

/-! ### One variable is not enough -/

private inductive Rel : ℕ → Type
  | p : Rel 1

/-- One unary relation symbol and no function symbols. -/
private def unary : Language where
  Functions _ := Empty
  Relations := Rel

private def p : unary.Relations 1 := Rel.p

section Unary

variable {α : Type} [DecidableEq α]

/-- `P x`. -/
private def atom (x : α) : unary.Formula α := .rel p fun _ ↦ .var (.inl x)

/-- `∃ z, P z`, below `n` other quantifiers. -/
private def somewhere (n : ℕ) : unary.BoundedFormula α n :=
  (BoundedFormula.rel p fun _ ↦ .var (.inr (Fin.last n))).ex

omit [DecidableEq α] in
private theorem instantiate_somewhere (t : unary.Term α) :
    instantiate t (somewhere 1) = somewhere 0 := by
  have h : instantiate t (.rel p fun _ ↦ .var (.inr (Fin.last 1))) =
      .rel p fun _ ↦ .var (.inr (Fin.last 0)) := by rw [instantiate_rel]; rfl
  rw [somewhere, BoundedFormula.ex, instantiate_not, instantiate_all, instantiate_not, h]
  rfl

/-- With cut, `P x` gives `∃ z, P z`, and this gives `∀ y, ∃ z, P z`. -/
private theorem with_cut (x : α) : Sequent [atom x] (somewhere 1).all := by
  refine .cut (φ := somewhere 0) (.impR (.allL (.var x) ?_))
    (.structural (Γ := [somewhere 0]) (by simp) (.allR (x := x) (fun ψ hψ ↦ ?_) ?_ (.ax ?_)))
  · have h : instantiate (.var x) (.rel p fun _ ↦ .var (.inr (Fin.last 0))) = atom x := by
      rw [instantiate_rel]; rfl
    rw [instantiate_not, h]
    exact .impL (.ax (by simp)) (.botE (by simp))
  · obtain rfl : ψ = somewhere 0 := by simpa using hψ
    simp [somewhere, BoundedFormula.ex, BoundedFormula.not, BoundedFormula.freeVarFinset,
      Term.varFinsetLeft]
  · simp [somewhere, BoundedFormula.ex, BoundedFormula.not, BoundedFormula.freeVarFinset,
      Term.varFinsetLeft]
  · simp [instantiate_somewhere]

-- With infinitely many variables, the cut can be eliminated.
example : CutFreeSequent [atom 0] (somewhere (α := ℕ) 1).all := fol_cut_elimination (with_cut 0)

end Unary

/-- The one-point structure in which `P` is empty. -/
local instance point : unary.Structure Unit where
  funMap _ _ := ()
  RelMap _ _ := False

private theorem not_somewhere : ¬ Formula.Realize (somewhere (α := Unit) 0) fun _ ↦ () := by
  simp only [somewhere, Formula.Realize, BoundedFormula.realize_ex]
  exact fun ⟨_, h⟩ ↦ h

private theorem term_eq (s t : unary.Term Unit) : s = t := by
  rcases s with _ | f
  · rcases t with _ | f
    · rfl
    · exact f.elim
  · exact f.elim

/-- With one variable, contexts of `P x`, `¬ ∀ y, ∃ z, P z` and `¬ ⊥` derive neither
`∀ y, ∃ z, P z` nor `⊥` without cut. -/
private theorem not_without_cut {Γ : List (unary.Formula Unit)} {φ : unary.Formula Unit}
    (h : CutFreeSequent Γ φ) :
    (∀ ψ ∈ Γ, ψ = atom () ∨ ψ = (somewhere 1).all.not ∨ ψ = (⊥ : unary.Formula Unit).not) →
      φ ≠ (somewhere 1).all ∧ φ ≠ ⊥ := by
  induction h with
  | ax h =>
    intro hΓ
    constructor <;> rintro rfl <;> rcases hΓ _ h with h | h | h <;> cases h
  | botE h => intro hΓ; rcases hΓ _ h with h | h | h <;> cases h
  | impR _ _ => intro _; constructor <;> intro h <;> cases h
  | impL _ _ ih _ =>
    intro hΓ
    obtain ⟨h, hΔ⟩ := List.forall_mem_cons.mp hΓ
    have := ih hΔ
    rcases h with h | h | h <;> cases h
    exacts [absurd rfl this.1, absurd rfl this.2]
  | @allR Γ φ x hx hxφ h _ =>
    -- the context no longer contains `P x`, so all of it is true in the one-point structure
    intro hΓ
    refine ⟨fun hG ↦ ?_, fun h ↦ by cases h⟩
    cases hG
    refine not_somewhere (instantiate_somewhere (Term.var x) ▸ sound h (fun _ ↦ ()) fun ψ hψ ↦ ?_)
    rcases hΓ ψ hψ with rfl | rfl | rfl
    · exact absurd (by simp [atom, Term.varFinsetLeft]) (hx _ hψ)
    · refine Formula.realize_not.mpr fun h ↦ not_somewhere ?_
      rw [← instantiate_somewhere (.var ()), realize_instantiate_formula]
      exact (realize_all_formula _ _).mp h _
    · exact Formula.realize_not.mpr id
  | allL t _ _ =>
    intro hΓ
    rcases hΓ _ List.mem_cons_self with h | h | h <;> cases h
  | byContra _ ih =>
    intro hΓ
    constructor <;> rintro rfl
    · exact (ih (List.forall_mem_cons.mpr ⟨.inr (.inl rfl), hΓ⟩)).2 rfl
    · exact (ih (List.forall_mem_cons.mpr ⟨.inr (.inr rfl), hΓ⟩)).2 rfl
  | refl t => intro _; constructor <;> intro h <;> cases h
  | @subst Γ φ s t _ _ _ ih => exact term_eq s t ▸ ih
  | structural hs _ ih => exact fun hΓ ↦ ih fun ψ hψ ↦ hΓ ψ (hs hψ)

example : Sequent [atom ()] (somewhere 1).all ∧ ¬ CutFreeSequent [atom ()] (somewhere 1).all :=
  ⟨with_cut (), fun h ↦ (not_without_cut h (by simp)).1 rfl⟩

end CSLibExtTest.Logics.FirstOrder.CutElimination
