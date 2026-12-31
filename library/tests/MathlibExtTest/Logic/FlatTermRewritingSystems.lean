/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Logic.FlatTermRewritingSystems

/-!
# Tests for flat term rewriting systems
-/

@[expose] public section

namespace MathlibExtTest.Logic.FlatTermRewritingSystems

open FirstOrder.Language FirstOrder.Language.Term FirstOrder.Language.TermRewritingWanted

universe u v w

section General

variable {L : FirstOrder.Language.{u, v}} {V : Type w}

/-- A constant has height `0`. -/
private theorem height_constant (c : L.Functions 0) (ts : Fin 0 → L.Term V) :
    (func c ts).height = 0 := by
  simp [height]

/-- Each argument of a term is lower than the term. -/
private theorem height_lt_height_func {m : ℕ} (f : L.Functions m) (ts : Fin m → L.Term V)
    (i : Fin m) : (ts i).height < (func f ts).height := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    have h := Finset.le_sup (f := fun j => (ts j).height) (Finset.mem_univ i)
    simp only [height]
    omega

/-- A term `f(t₁, …, tₘ)` is flat exactly when each argument is a variable or a constant. -/
private theorem isFlat_func_iff {m : ℕ} (f : L.Functions m) (ts : Fin m → L.Term V) :
    (func f ts).IsFlat ↔ ∀ i, (ts i).height = 0 := by
  cases m with
  | zero => simp [IsFlat, height]
  | succ m =>
    simp only [IsFlat, height]
    constructor
    · intro h i
      have hi := Finset.le_sup (f := fun j => (ts j).height) (Finset.mem_univ i)
      omega
    · intro h
      have h0 : (Finset.univ.sup fun i => (ts i).height) ≤ 0 := Finset.sup_le fun i _ => (h i).le
      omega

/-- The terms of height `0` are the variables and the constants. -/
example (t : L.Term V) :
    t.height = 0 ↔ (∃ x, t = var x) ∨ ∃ (c : L.Functions 0) (ts : _), t = func c ts := by
  cases t with
  | var x => simp [height]
  | @func m f ts =>
    cases m with
    | zero => exact ⟨fun _ => Or.inr ⟨f, ts, rfl⟩, fun _ => height_constant f ts⟩
    | succ m => simp [height]

/-- The empty set of rules is a flat term rewriting system over every finite signature. -/
example [Finite ((n : ℕ) × L.Functions n)] :
    IsFlatSystem (∅ : Set (L.Term V × L.Term V)) where
  isSystem :=
    ((termRewritingSemantics L V).isSystem_iff ∅).2 fun _ _ h => absurd h (Set.notMem_empty _)
  finite := Set.finite_empty
  flat := fun _ _ h => absurd h (Set.notMem_empty _)

end General

section Example

/-- The function symbols of a small signature: a constant `c`, a unary `g` and a binary `f`. -/
inductive Sym : ℕ → Type
  | c : Sym 0
  | g : Sym 1
  | f : Sym 2

/-- The language whose function symbols are those of `Sym`, with no relation symbols. -/
abbrev lang : FirstOrder.Language.{0, 0} := ⟨Sym, fun _ => Empty⟩

/-- The three function symbols of `lang`. -/
private def symbol : Fin 3 → (n : ℕ) × lang.Functions n
  | 0 => ⟨0, Sym.c⟩
  | 1 => ⟨1, Sym.g⟩
  | 2 => ⟨2, Sym.f⟩

/-- The signature of `lang` is finite. -/
instance instFiniteSymbols : Finite ((n : ℕ) × lang.Functions n) :=
  Finite.of_surjective symbol (by
    rintro ⟨n, s⟩
    cases s
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩])

/-- The term `f(x₀, c)` is flat. -/
private theorem isFlat_f_var_c :
    (func Sym.f ![var 0, func Sym.c ![]] : lang.Term ℕ).IsFlat :=
  (isFlat_func_iff _ _).2 (Fin.forall_fin_two.2 ⟨by simp [height], by simp [height]⟩)

/-- The term `f(g(c), c)` has height `2`, so it is not flat, although no variable occurs in it. -/
private theorem height_f_g_c :
    (func Sym.f ![func Sym.g ![func Sym.c ![]], func Sym.c ![]] : lang.Term ℕ).height = 2 := by
  simp [height, Fin.univ_succ]

/-- The one-rule system `f(x₀, c) → x₀` is a flat term rewriting system. -/
example : IsFlatSystem
    ({(func Sym.f ![var 0, func Sym.c ![]], var 0)} : Set (lang.Term ℕ × lang.Term ℕ)) where
  isSystem := by
    refine ((termRewritingSemantics lang ℕ).isSystem_iff _).2 fun l r h => ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 h)
    refine ⟨(fun _ hx => nomatch hx), ?_⟩
    simp [variablesContained, Term.varFinset, Fin.exists_fin_two]
  finite := Set.finite_singleton _
  flat := by
    intro l r h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 h)
    exact ⟨isFlat_f_var_c, by simp [IsFlat, height]⟩

/-- The one-rule system `f(g(c), c) → c` is not flat. -/
example : ¬ IsFlatSystem
    ({(func Sym.f ![func Sym.g ![func Sym.c ![]], func Sym.c ![]], func Sym.c ![])} :
      Set (lang.Term ℕ × lang.Term ℕ)) := by
  intro h
  have h2 := (h.flat rfl).1
  rw [IsFlat, height_f_g_c] at h2
  omega

end Example

end MathlibExtTest.Logic.FlatTermRewritingSystems
