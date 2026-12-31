/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.FirstOrder.Syntax
import CSLibExt.Logics.FirstOrder.Completeness

/-!
# Cut elimination for first-order logic

`Sequent` is a sequent calculus for classical first-order logic with equality over Mathlib's
syntax, with one formula on the right, reductio, one structural rule and cut. `CutFreeSequent` is
the same calculus without cut. By `fol_cut_elimination`, every sequent that the first derives is
derived by the second, for every language and infinitely many variables.

The proof is semantic. The finite contexts, ordered by `⊆`, are the worlds of a Kripke model with
the terms as its domain. A context forces (`Force`)

* `⊥` or an atom, if it derives it without cut;
* `φ ⟹ ψ`, if every larger context that forces `φ` forces `ψ`;
* `∀' φ`, if it forces `φ` for every term.

Every rule of `Sequent`, cut included, preserves forcing (`Sequent.force`): reductio because a
formula is forced as soon as its double negation is (`force_of_not_not`), and substitution of
equals because provably equal terms force the same formulas (`force_iff_of_equal`). Moreover a
context forces its own members, and it derives without cut whatever it forces
(`force_of_mem_and_derivable`); for a universal formula this takes a fresh variable. So a context
that derives `φ` with cut forces `φ`, and then derives it without cut.

## Main results

- `Sequent`, `CutFreeSequent` : the calculus with and without cut.
- `fol_cut_elimination` : cut elimination.

## References

- G. Gentzen, *Untersuchungen über das logische Schließen I*, Mathematische Zeitschrift 39, 1935,
  176-210, section III: the calculus LK and the Hauptsatz.
- S. R. Buss, *An Introduction to Proof Theory*, in Handbook of Proof Theory, Elsevier, 1998,
  §§2.3 and 2.4.
- H. Herbelin and G. Lee, *Forcing-based cut-elimination for Gentzen-style intuitionistic sequent
  calculus*, WoLLIC 2009, Lecture Notes in Computer Science 5514, Springer, 209-217: the model of
  finite contexts, for an intuitionistic calculus with `⟹` and `∀`.
-/

namespace Cslib.Logic.FOLCutEliminationWanted

open FirstOrder FirstOrder.Language Cslib.Logic.FOL

variable {L : FirstOrder.Language} {α : Type*} [DecidableEq α]

/-- A Gentzen sequent calculus for classical first-order logic over the repository's
natural deduction syntax (`BoundedFormula`), with an explicit cut rule. The rules mirror
the repository's natural deduction calculus `Derivable`: `ax`, `botE`, `impR`/`impL`,
`allR`/`allL`, classical reductio (`byContra`, matching `Derivable.byContra`), and the
equality rules (`refl`, `subst`, matching `Derivable.refl`/`Derivable.subst`) for
Mathlib's built-in equality. Contexts are lists of formulas. The left rules `impL` and `allL`
act on the first formula of the context; the rule `structural` (matching `Derivable.mono`) is
weakening, exchange and contraction of the context in one. -/
public inductive Sequent : List (L.Formula α) → L.Formula α → Prop
  /-- Assumption. -/
  | ax {Γ : List (L.Formula α)} {φ : L.Formula α} : φ ∈ Γ → Sequent Γ φ
  /-- Ex falso: from `⊥` in the context, conclude anything. -/
  | botE {Γ : List (L.Formula α)} {φ : L.Formula α} : ⊥ ∈ Γ → Sequent Γ φ
  /-- `⟹`-introduction: discharge the antecedent. -/
  | impR {Γ : List (L.Formula α)} {φ ψ : L.Formula α} :
      Sequent (φ :: Γ) ψ → Sequent Γ (φ.imp ψ)
  /-- `⟹`-elimination on the left. -/
  | impL {Γ : List (L.Formula α)} {φ ψ χ : L.Formula α} :
      Sequent Γ φ → Sequent (ψ :: Γ) χ → Sequent ((φ.imp ψ) :: Γ) χ
  /-- `∀`-introduction with an eigenvariable free neither in the context nor in the body. -/
  | allR {Γ : List (L.Formula α)} {φ : L.BoundedFormula α 1} {x : α} :
      (∀ ψ ∈ Γ, x ∉ ψ.freeVarFinset) → x ∉ φ.freeVarFinset →
        Sequent Γ (instantiate (Term.var x) φ) → Sequent Γ φ.all
  /-- `∀`-elimination on the left. -/
  | allL {Γ : List (L.Formula α)} {φ : L.BoundedFormula α 1} {ψ : L.Formula α}
      (t : L.Term α) :
      Sequent ((instantiate t φ) :: Γ) ψ → Sequent (φ.all :: Γ) ψ
  /-- Classical reductio ad absurdum. -/
  | byContra {Γ : List (L.Formula α)} {φ : L.Formula α} :
      Sequent (φ.not :: Γ) ⊥ → Sequent Γ φ
  /-- Reflexivity of equality. -/
  | refl {Γ : List (L.Formula α)} (t : L.Term α) : Sequent Γ (t.equal t)
  /-- Substitution of equals into a one-variable body. -/
  | subst {Γ : List (L.Formula α)} {φ : L.BoundedFormula α 1} {s t : L.Term α} :
      Sequent Γ (s.equal t) → Sequent Γ (instantiate s φ) → Sequent Γ (instantiate t φ)
  /-- Structural rule: weakening, exchange and contraction of the context in one. -/
  | structural {Γ Δ : List (L.Formula α)} {φ : L.Formula α} :
      Γ ⊆ Δ → Sequent Γ φ → Sequent Δ φ
  /-- Cut: a lemma may be used as a hypothesis. -/
  | cut {Γ : List (L.Formula α)} {φ ψ : L.Formula α} :
      Sequent Γ φ → Sequent (φ :: Γ) ψ → Sequent Γ ψ

/-- The cut-free fragment of the sequent calculus: the same rules with the cut rule
removed (classical reductio, the equality rules and the structural rule stay: they are not
cuts). -/
public inductive CutFreeSequent : List (L.Formula α) → L.Formula α → Prop
  /-- Assumption. -/
  | ax {Γ : List (L.Formula α)} {φ : L.Formula α} : φ ∈ Γ → CutFreeSequent Γ φ
  /-- Ex falso: from `⊥` in the context, conclude anything. -/
  | botE {Γ : List (L.Formula α)} {φ : L.Formula α} : ⊥ ∈ Γ → CutFreeSequent Γ φ
  /-- `⟹`-introduction: discharge the antecedent. -/
  | impR {Γ : List (L.Formula α)} {φ ψ : L.Formula α} :
      CutFreeSequent (φ :: Γ) ψ → CutFreeSequent Γ (φ.imp ψ)
  /-- `⟹`-elimination on the left. -/
  | impL {Γ : List (L.Formula α)} {φ ψ χ : L.Formula α} :
      CutFreeSequent Γ φ → CutFreeSequent (ψ :: Γ) χ → CutFreeSequent ((φ.imp ψ) :: Γ) χ
  /-- `∀`-introduction with an eigenvariable free neither in the context nor in the body. -/
  | allR {Γ : List (L.Formula α)} {φ : L.BoundedFormula α 1} {x : α} :
      (∀ ψ ∈ Γ, x ∉ ψ.freeVarFinset) → x ∉ φ.freeVarFinset →
        CutFreeSequent Γ (instantiate (Term.var x) φ) → CutFreeSequent Γ φ.all
  /-- `∀`-elimination on the left. -/
  | allL {Γ : List (L.Formula α)} {φ : L.BoundedFormula α 1} {ψ : L.Formula α}
      (t : L.Term α) :
      CutFreeSequent ((instantiate t φ) :: Γ) ψ → CutFreeSequent (φ.all :: Γ) ψ
  /-- Classical reductio ad absurdum. -/
  | byContra {Γ : List (L.Formula α)} {φ : L.Formula α} :
      CutFreeSequent (φ.not :: Γ) ⊥ → CutFreeSequent Γ φ
  /-- Reflexivity of equality. -/
  | refl {Γ : List (L.Formula α)} (t : L.Term α) : CutFreeSequent Γ (t.equal t)
  /-- Substitution of equals into a one-variable body. -/
  | subst {Γ : List (L.Formula α)} {φ : L.BoundedFormula α 1} {s t : L.Term α} :
      CutFreeSequent Γ (s.equal t) → CutFreeSequent Γ (instantiate s φ) →
        CutFreeSequent Γ (instantiate t φ)
  /-- Structural rule: weakening, exchange and contraction of the context in one. -/
  | structural {Γ Δ : List (L.Formula α)} {φ : L.Formula α} :
      Γ ⊆ Δ → CutFreeSequent Γ φ → CutFreeSequent Δ φ

/-! ### Two derived rules of the cut-free calculus -/

/-- A context that contains `¬A` and derives `A` derives `⊥`. -/
private theorem CutFreeSequent.contradiction {Γ : List (L.Formula α)} {A : L.Formula α}
    (hn : A.not ∈ Γ) (h : CutFreeSequent Γ A) : CutFreeSequent Γ ⊥ :=
  .structural (Γ := A.not :: Γ) (List.cons_subset.mpr ⟨hn, List.Subset.refl _⟩)
    (.impL h (.botE List.mem_cons_self))

private theorem CutFreeSequent.symm {Γ : List (L.Formula α)} {s t : L.Term α}
    (h : CutFreeSequent Γ (s.equal t)) : CutFreeSequent Γ (t.equal s) := by
  have := subst (φ := .equal (.var (.inr 0)) (s.relabel Sum.inl)) h
    (by rw [instantiate_equal_left]; exact refl s)
  rwa [instantiate_equal_left] at this

/-! ### Forcing -/

/-- The terms as a structure: evaluating a term in it is substituting into the term. -/
local instance termAlgebra : L.Structure (L.Term α) where
  funMap f ts := .func f ts
  RelMap _ _ := False

/-- `Force v φ xs Γ` says that the context `Γ` forces `φ` when the free variables of `φ` stand
for the terms `v` and its bound variables for the terms `xs`. -/
private def Force (v : α → L.Term α) :
    ∀ {n : ℕ}, L.BoundedFormula α n → (Fin n → L.Term α) → List (L.Formula α) → Prop
  | _, .falsum, _, Γ => CutFreeSequent Γ ⊥
  | _, .equal s t, xs, Γ =>
    CutFreeSequent Γ ((s.realize (Sum.elim v xs)).equal (t.realize (Sum.elim v xs)))
  | _, .rel R ts, xs, Γ => CutFreeSequent Γ (R.formula fun i ↦ (ts i).realize (Sum.elim v xs))
  | _, .imp φ ψ, xs, Γ => ∀ Δ, Γ ⊆ Δ → Force v φ xs Δ → Force v ψ xs Δ
  | _, .all φ, xs, Γ => ∀ t, Force v φ (Fin.snoc xs t) Γ

/-- A larger context forces more. -/
private theorem Force.mono {v : α → L.Term α} : ∀ {n : ℕ} (φ : L.BoundedFormula α n)
    {xs : Fin n → L.Term α} {Γ Δ : List (L.Formula α)}, Γ ⊆ Δ → Force v φ xs Γ → Force v φ xs Δ
  | _, .falsum, _, _, _, h, hf => .structural h hf
  | _, .equal _ _, _, _, _, h, hf => .structural h hf
  | _, .rel _ _, _, _, _, h, hf => .structural h hf
  | _, .imp _ _, _, _, _, h, hf => fun Θ hΘ ↦ hf Θ (List.Subset.trans h hΘ)
  | _, .all φ, _, _, _, h, hf => fun t ↦ Force.mono φ h (hf t)

private theorem force_instantiate (v : α → L.Term α) (t : L.Term α) :
    ∀ {m : ℕ} (φ : L.BoundedFormula α (m + 1)) (xs : Fin m → L.Term α) (Γ : List (L.Formula α)),
      Force v (instantiate t φ) xs Γ ↔ Force v φ (Fin.cons (t.realize v) xs) Γ
  | _, .falsum, _, _ => by simp only [instantiate_falsum, Force]
  | _, .equal _ _, _, _ => by simp only [instantiate_equal, Force, realize_instantiateTerm]
  | _, .rel _ _, _, _ => by simp only [instantiate_rel, Force, realize_instantiateTerm]
  | _, .imp φ ψ, _, _ => by
    simp only [instantiate_imp, Force, force_instantiate v t φ, force_instantiate v t ψ]
  | _, .all φ, _, _ => by
    simp only [instantiate_all, Force, force_instantiate v t φ, Fin.cons_snoc_eq_snoc_cons]

private theorem force_instantiate_formula (v : α → L.Term α) (t : L.Term α)
    (φ : L.BoundedFormula α 1) (Γ : List (L.Formula α)) :
    Force v (instantiate t φ) default Γ ↔ Force v φ (fun _ ↦ t.realize v) Γ := by
  rw [force_instantiate, show (Fin.cons (t.realize v) default : Fin 1 → L.Term α) =
    fun _ ↦ t.realize v from funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl]

private theorem force_all_formula (v : α → L.Term α) (φ : L.BoundedFormula α 1)
    (Γ : List (L.Formula α)) : Force v φ.all default Γ ↔ ∀ t, Force v φ (fun _ ↦ t) Γ :=
  forall_congr' fun t ↦ by
    rw [show (Fin.snoc default t : Fin 1 → L.Term α) = fun _ ↦ t from
      funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl]

/-- Forcing depends only on the free variables. -/
private theorem force_congr {v w : α → L.Term α} : ∀ {n : ℕ} (φ : L.BoundedFormula α n),
    (∀ a ∈ φ.freeVarFinset, v a = w a) → ∀ (xs : Fin n → L.Term α) (Γ : List (L.Formula α)),
      Force v φ xs Γ ↔ Force w φ xs Γ
  | _, .falsum, _, _, _ => Iff.rfl
  | _, .equal s t, h, xs, Γ => by
    simp only [BoundedFormula.freeVarFinset, Finset.mem_union] at h
    simp only [Force, realize_congr_left s fun a ha ↦ h a (.inl ha),
      realize_congr_left t fun a ha ↦ h a (.inr ha)]
  | _, .rel R ts, h, xs, Γ => by
    simp only [BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at h
    simp only [Force, fun i ↦ realize_congr_left (xs := xs) (ts i) fun a ha ↦ h a ⟨i, ha⟩]
  | _, .imp φ ψ, h, xs, Γ => by
    simp only [BoundedFormula.freeVarFinset, Finset.mem_union] at h
    simp only [Force, force_congr φ fun a ha ↦ h a (.inl ha),
      force_congr ψ fun a ha ↦ h a (.inr ha)]
  | _, .all φ, h, xs, Γ => by
    simp only [BoundedFormula.freeVarFinset] at h
    simp only [Force, force_congr φ h]
where
  /-- The value of a term depends only on its free variables. -/
  realize_congr_left {n : ℕ} {xs : Fin n → L.Term α} (t : L.Term (α ⊕ Fin n))
      (h : ∀ a ∈ t.varFinsetLeft, v a = w a) :
      t.realize (Sum.elim v xs) = t.realize (Sum.elim w xs) :=
    (Term.realize_restrictVarLeft (f := id) (xs := Sum.elim (fun a : t.varFinsetLeft ↦ v a) xs) v
      fun _ ↦ rfl).symm.trans (Term.realize_restrictVarLeft (f := id) w fun a ↦ h a a.2)

/-- A formula is forced as soon as its double negation is. This is where `byContra` is used. -/
private theorem force_of_not_not {v : α → L.Term α} : ∀ {n : ℕ} (φ : L.BoundedFormula α n)
    {xs : Fin n → L.Term α} {Γ : List (L.Formula α)},
    (∀ Δ, Γ ⊆ Δ → (∀ Θ, Δ ⊆ Θ → Force v φ xs Θ → CutFreeSequent Θ ⊥) → CutFreeSequent Δ ⊥) →
      Force v φ xs Γ
  | _, .falsum, _, _, h => h _ (List.Subset.refl _) fun _ _ ↦ id
  | _, .equal _ _, _, _, h => .byContra (h _ (List.subset_cons_self _ _) fun _ hΘ ↦
      .contradiction (hΘ List.mem_cons_self))
  | _, .rel _ _, _, _, h => .byContra (h _ (List.subset_cons_self _ _) fun _ hΘ ↦
      .contradiction (hΘ List.mem_cons_self))
  | _, .imp φ ψ, _, _, h => fun _ hΔ hφ ↦ force_of_not_not ψ fun Θ hΘ hψ ↦
      h Θ (List.Subset.trans hΔ hΘ) fun Ξ hΞ hi ↦
        hψ Ξ hΞ (hi Ξ (List.Subset.refl _) (hφ.mono φ (List.Subset.trans hΘ hΞ)))
  | _, .all φ, _, _, h => fun t ↦ force_of_not_not φ fun Δ hΔ hφ ↦
      h Δ hΔ fun Θ hΘ ha ↦ hφ Θ hΘ (ha t)

/-- The term `t` with its free variables replaced by `v`, its bound variables by `zs`, and the
bound variable `i` left open. -/
private def openAt (v : α → L.Term α) {n : ℕ} (zs : Fin n → L.Term α) (i : Fin n)
    (t : L.Term (α ⊕ Fin n)) : L.Term (α ⊕ Fin 1) :=
  t.subst (Sum.elim (fun a ↦ (v a).relabel Sum.inl)
    fun j ↦ if j = i then .var (.inr 0) else (zs j).relabel Sum.inl)

omit [DecidableEq α] in
private theorem instantiateTerm_openAt (v : α → L.Term α) {n : ℕ} (zs : Fin n → L.Term α)
    (i : Fin n) (s : L.Term α) (t : L.Term (α ⊕ Fin n)) :
    instantiateTerm s (openAt v zs i t) =
      (t.realize (Sum.elim v (Function.update zs i s))).relabel Sum.inl := by
  induction t with
  | var x =>
    rcases x with a | j
    · exact instantiateTerm_relabel_inl s (v a)
    · by_cases hj : j = i
      · subst hj
        simp only [openAt, Term.subst, Sum.elim_inr, ↓reduceIte, Term.realize_var,
          Function.update_self]
        rfl
      · simp only [openAt, Term.subst, Sum.elim_inr, hj, ↓reduceIte, Term.realize_var,
          Function.update_of_ne hj, instantiateTerm_relabel_inl]
  | func f ts ih => exact congrArg _ (funext ih)

/-- Provably equal terms force the same formulas. This is where `refl` and `subst` are used. -/
private theorem force_update_iff {v : α → L.Term α} {s t : L.Term α} :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n) (zs : Fin n → L.Term α) (i : Fin n)
      {Γ : List (L.Formula α)}, CutFreeSequent Γ (s.equal t) →
        (Force v φ (Function.update zs i s) Γ ↔ Force v φ (Function.update zs i t) Γ)
  | _, .falsum, _, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, zs, i, Γ, h => by
    have key (u : L.Term α) : instantiate u (.equal (openAt v zs i t₁) (openAt v zs i t₂)) =
        (t₁.realize (Sum.elim v (Function.update zs i u))).equal
          (t₂.realize (Sum.elim v (Function.update zs i u))) := by
      rw [instantiate_equal, instantiateTerm_openAt, instantiateTerm_openAt]; rfl
    simp only [Force, ← key]
    exact ⟨.subst h, .subst h.symm⟩
  | _, .rel R ts, zs, i, Γ, h => by
    have key (u : L.Term α) : instantiate u (.rel R fun j ↦ openAt v zs i (ts j)) =
        R.formula fun j ↦ (ts j).realize (Sum.elim v (Function.update zs i u)) := by
      rw [instantiate_rel]; simp only [instantiateTerm_openAt]; rfl
    simp only [Force, ← key]
    exact ⟨.subst h, .subst h.symm⟩
  | _, .imp φ ψ, zs, i, Γ, h =>
    forall_congr' fun _ ↦ forall_congr' fun hΔ ↦
      imp_congr (force_update_iff φ zs i (.structural hΔ h))
        (force_update_iff ψ zs i (.structural hΔ h))
  | _, .all φ, zs, i, Γ, h => by
    simp only [Force, Fin.snoc_update]
    exact forall_congr' fun _ ↦ force_update_iff φ _ _ h

private theorem force_iff_of_equal {v : α → L.Term α} {s t : L.Term α} (φ : L.BoundedFormula α 1)
    {Γ : List (L.Formula α)} (h : CutFreeSequent Γ (s.equal t)) :
    Force v φ (fun _ ↦ s) Γ ↔ Force v φ (fun _ ↦ t) Γ := by
  have key (u : L.Term α) : Function.update (fun _ : Fin 1 ↦ s) 0 u = fun _ ↦ u :=
    funext fun i ↦ by rw [Fin.fin_one_eq_zero i, Function.update_self]
  simpa only [key] using force_update_iff (v := v) φ (fun _ ↦ s) 0 h

/-- What may be dropped from the context in cut-free derivations may be dropped in forcing. -/
private theorem force_of_cons {v : α → L.Term α} {A : L.Formula α} : ∀ {n : ℕ}
    (φ : L.BoundedFormula α n) {xs : Fin n → L.Term α} {Γ : List (L.Formula α)},
    (∀ Δ, Γ ⊆ Δ → ∀ C, CutFreeSequent (A :: Δ) C → CutFreeSequent Δ C) →
      Force v φ xs (A :: Γ) → Force v φ xs Γ
  | _, .falsum, _, _, h, hf => h _ (List.Subset.refl _) _ hf
  | _, .equal _ _, _, _, h, hf => h _ (List.Subset.refl _) _ hf
  | _, .rel _ _, _, _, h, hf => h _ (List.Subset.refl _) _ hf
  | _, .imp φ ψ, _, _, h, hf => fun Δ hΔ hφ ↦ force_of_cons ψ
      (fun Θ hΘ ↦ h Θ (List.Subset.trans hΔ hΘ))
      (hf (A :: Δ) (List.cons_subset_cons _ hΔ) (hφ.mono φ (List.subset_cons_self _ _)))
  | _, .all φ, _, _, h, hf => fun t ↦ force_of_cons φ h (hf t)

/-! ### Forced formulas are derivable without cut -/

omit [DecidableEq α] in
private theorem relabel_realize_var (t : L.Term (α ⊕ Fin 0)) (xs : Fin 0 → L.Term α) :
    (t.realize (Sum.elim .var xs)).relabel Sum.inl = t := by
  induction t with
  | var x =>
    rcases x with a | i
    · rfl
    · exact i.elim0
  | func f ts ih => exact congrArg _ (funext ih)

omit [DecidableEq α] in
private theorem realize_var_self (t : L.Term α) : t.realize Term.var = t := by
  induction t with
  | var => rfl
  | func f ts ih => exact congrArg _ (funext ih)

/-- When every variable stands for itself, a context forces its members, and it derives without
cut whatever it forces. -/
private theorem force_of_mem_and_derivable [Infinite α] (φ : L.Formula α) :
    (∀ Γ, φ ∈ Γ → Force .var φ default Γ) ∧
      ∀ Γ, Force .var φ default Γ → CutFreeSequent Γ φ := by
  induction hd : depth φ using Nat.strong_induction_on generalizing φ with
  | _ d ih =>
    cases φ with
    | falsum => exact ⟨fun _ ↦ .ax, fun _ ↦ id⟩
    | equal s t =>
      have key : (s.realize (Sum.elim (.var : α → L.Term α) default)).equal
          (t.realize (Sum.elim .var default)) = .equal s t := by
        rw [Term.equal, relabel_realize_var, relabel_realize_var]; rfl
      simp only [Force, key]
      exact ⟨fun _ ↦ .ax, fun _ ↦ id⟩
    | rel R ts =>
      have key : (R.formula fun i ↦ (ts i).realize (Sum.elim (.var : α → L.Term α) default)) =
          .rel R ts := by
        rw [Relations.formula]; simp only [relabel_realize_var]; rfl
      simp only [Force, key]
      exact ⟨fun _ ↦ .ax, fun _ ↦ id⟩
    | imp φ ψ =>
      rw [depth] at hd
      obtain ⟨memφ, derφ⟩ := ih _ (by omega) φ rfl
      obtain ⟨memψ, derψ⟩ := ih _ (by omega) ψ rfl
      refine ⟨fun Γ h Δ hΔ hφ ↦ ?_, fun Γ h ↦ .impR (derψ _ (h _ (List.subset_cons_self _ _)
        (memφ _ List.mem_cons_self)))⟩
      refine force_of_cons ψ (A := ψ) (fun Θ hΘ C hC ↦ ?_) (memψ _ List.mem_cons_self)
      exact .structural (List.cons_subset.mpr ⟨hΘ (hΔ h), List.Subset.refl _⟩)
        (.impL (.structural hΘ (derφ Δ hφ)) hC)
    | all φ =>
      rw [depth] at hd
      have ih (t : L.Term α) := ih _ (by rw [depth_instantiate]; omega) (instantiate t φ) rfl
      simp only [force_instantiate_formula, realize_var_self] at ih
      simp only [force_all_formula]
      refine ⟨fun Γ h t ↦ ?_, fun Γ h ↦ ?_⟩
      · refine force_of_cons φ (A := instantiate t φ) (fun Θ hΘ C hC ↦ ?_)
          ((ih t).1 _ List.mem_cons_self)
        exact .structural (List.cons_subset.mpr ⟨hΘ h, List.Subset.refl _⟩) (.allL t hC)
      · classical
        obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset
          (φ.freeVarFinset ∪ Γ.toFinset.biUnion BoundedFormula.freeVarFinset)
        simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, not_or, not_exists,
          not_and] at hx
        exact .allR hx.2 hx.1 ((ih (.var x)).2 Γ (h _))

/-! ### Every rule preserves forcing -/

/-- The calculus with cut is sound for forcing. -/
private theorem Sequent.force {Γ : List (L.Formula α)} {φ : L.Formula α} (h : Sequent Γ φ) :
    ∀ (v : α → L.Term α) (Δ : List (L.Formula α)), (∀ ψ ∈ Γ, Force v ψ default Δ) →
      Force v φ default Δ := by
  induction h with
  | ax h => exact fun v Δ hΓ ↦ hΓ _ h
  | botE h =>
    exact fun v Δ hΓ ↦ force_of_not_not _ fun Θ hΘ _ ↦ .structural hΘ (hΓ _ h)
  | impR _ ih =>
    exact fun v Δ hΓ Θ hΘ hφ ↦
      ih v Θ (List.forall_mem_cons.mpr ⟨hφ, fun ψ hψ ↦ (hΓ ψ hψ).mono ψ hΘ⟩)
  | impL _ _ ih₁ ih₂ =>
    intro v Δ hΓ
    obtain ⟨hi, hΓ⟩ := List.forall_mem_cons.mp hΓ
    exact ih₂ v Δ (List.forall_mem_cons.mpr ⟨hi Δ (List.Subset.refl _) (ih₁ v Δ hΓ), hΓ⟩)
  | @allR Γ φ x hx hxφ _ ih =>
    intro v Δ hΓ
    refine (force_all_formula v φ Δ).mpr fun t ↦ ?_
    -- the premise at the environment that sends the eigenvariable `x` to `t`
    have agree {n : ℕ} (ψ : L.BoundedFormula α n) (hψ : x ∉ ψ.freeVarFinset) :
        ∀ a ∈ ψ.freeVarFinset, Function.update v x t a = v a := fun a ha ↦
      Function.update_of_ne (fun h : a = x ↦ hψ (h ▸ ha)) t v
    have h := ih (Function.update v x t) Δ fun ψ hψ ↦
      (force_congr ψ (agree ψ (hx ψ hψ)) _ _).mpr (hΓ ψ hψ)
    rwa [force_instantiate_formula, force_congr φ (agree φ hxφ), Term.realize_var,
      Function.update_self] at h
  | @allL Γ φ ψ t _ ih =>
    intro v Δ hΓ
    obtain ⟨ha, hΓ⟩ := List.forall_mem_cons.mp hΓ
    exact ih v Δ (List.forall_mem_cons.mpr
      ⟨(force_instantiate_formula v t φ Δ).mpr ((force_all_formula v φ Δ).mp ha _), hΓ⟩)
  | byContra _ ih =>
    exact fun v Δ hΓ ↦ force_of_not_not _ fun Θ hΘ hn ↦
      ih v Θ (List.forall_mem_cons.mpr ⟨hn, fun ψ hψ ↦ (hΓ ψ hψ).mono ψ hΘ⟩)
  | refl t => exact fun v Δ _ ↦ .refl _
  | @subst Γ φ s t _ _ ih₁ ih₂ =>
    intro v Δ hΓ
    have h := ih₁ v Δ hΓ
    simp only [Term.equal, Term.bdEqual, Force, Term.realize_relabel, Sum.elim_comp_inl] at h
    rw [force_instantiate_formula, ← force_iff_of_equal φ h, ← force_instantiate_formula]
    exact ih₂ v Δ hΓ
  | structural hs _ ih => exact fun v Δ hΓ ↦ ih v Δ fun ψ hψ ↦ hΓ ψ (hs hψ)
  | cut _ _ ih₁ ih₂ =>
    exact fun v Δ hΓ ↦ ih₂ v Δ (List.forall_mem_cons.mpr ⟨ih₁ v Δ hΓ, hΓ⟩)

/-- Gentzen's Hauptsatz (cut elimination) for the classical sequent calculus above:
every sequent derivable with cut is derivable without cut. Gentzen's proof, for LK,
eliminates a topmost mix, a cut that removes all copies of its formula at once, by double
induction on the degree (complexity) of the formula and the rank of the derivation. The proof
here is semantic, by forcing over contexts.
Two things were corrected in the statement, because cut elimination fails without them. The
calculus had no rule `structural`: its left rules act only on the first formula of the context,
so for an atomic formula `P` the sequent `[P, P ⟹ ⊥] ⊢ ⊥` was derivable with a cut on `P ⟹ ⊥`
but not without cut. And the statement did not assume `[Infinite α]`, which gives `allR` its
fresh variables: with a single variable `x` and a unary relation symbol `P`, the sequent
`[P x] ⊢ ∀ y, ∃ z, P z` is derivable with a cut on `∃ z, P z` but not without cut.
Source: G. Gentzen, "Untersuchungen über das logische Schließen I", Mathematische
Zeitschrift 39 (1935), 176-210, section III, and S. Buss, "An Introduction to Proof
Theory", in Handbook of Proof Theory, Elsevier, 1998, §2.4.2, both for LK, with several formulas
on the right instead of `byContra` and without equality rules. This variant is derived here, by
the method of H. Herbelin and G. Lee, "Forcing-based cut-elimination for Gentzen-style
intuitionistic sequent calculus", WoLLIC 2009, Theorem 15. -/
public theorem fol_cut_elimination [Infinite α] {Γ : List (L.Formula α)} {φ : L.Formula α}
    (h : Sequent Γ φ) : CutFreeSequent Γ φ :=
  (force_of_mem_and_derivable φ).2 Γ
    (h.force .var Γ fun ψ hψ ↦ (force_of_mem_and_derivable ψ).1 Γ hψ)

end Cslib.Logic.FOLCutEliminationWanted
