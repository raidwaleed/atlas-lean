/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The simply typed lambda calculus with references: preservation and safety
-/
module

public import CSLibExt.Languages.LambdaCalculus.References.Progress

/-!
# Preservation and type safety

Pierce, *Types and Programming Languages*, Theorem 13.5.3 (preservation): if
`Γ | Σ ⊢ t : T`, `Γ | Σ ⊢ μ`, and `t | μ → t' | μ'`, then for some store
typing `Σ' ⊇ Σ`, `Γ | Σ' ⊢ t' : T` and `Γ | Σ' ⊢ μ'`. Store typings grow by
allocation, so `Σ ⊆ Σ'` is the prefix order `S <+: S'` on lists.

The proof uses TAPL's supporting lemmas: substitution (Lemma 13.5.4, here
derived from stability of typing under renamings and parallel substitutions
that respect the variable contexts), store update (Lemma 13.5.5: overwriting
a location with a value of its type keeps the store well typed), and store
weakening (Lemma 13.5.6: typing is stable under extension of the store
typing).

Type safety combines preservation with progress (Theorem 13.5.7): a closed
well-typed term evaluated in a well-typed store, in particular in the empty
store, never reaches a stuck configuration.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.References

universe u

variable {Base : Type u}

namespace HasType

/-- **Renaming preserves typing.** Let $\Gamma$ and $\Delta$ be variable contexts, $S$ a store
typing, and $\rho : \mathbb{N} \to \mathbb{N}$ a renaming of variable indices such that whenever
$\Gamma$ assigns type $A$ to variable $x$, $\Delta$ assigns type $A$ to variable $\rho(x)$. If a
term $t$ has type $T$ under $\Gamma$ and $S$, then the term obtained from $t$ by renaming its
variables by $\rho$ has type $T$ under $\Delta$ and $S$. -/
theorem rename {Γ Δ S : List (Ty Base)} {t : Term Base} {T : Ty Base}
    (h : HasType Γ S t T) {ρ : Nat → Nat}
    (hρ : ∀ x A, Γ[x]? = some A → Δ[ρ x]? = some A) :
    HasType Δ S (t.rename ρ) T := by
  induction h generalizing Δ ρ with
  | lam _ ih => exact .lam (ih fun | 0, _, hx => hx | x + 1, _, hx => hρ x _ hx)
  | _ => constructor <;> solve_by_elim

/-- **Weakening of typing.** If a term $t$ has type $T$ in a variable context $\Gamma$ under a
store typing $S$, then for every type $A$, the term obtained from $t$ by shifting each free de
Bruijn variable up by one has type $T$ under $S$ in the context obtained from $\Gamma$ by adding
$A$ in front as variable $0$. -/
theorem weaken {Γ S : List (Ty Base)} {t : Term Base} {T : Ty Base} (A : Ty Base)
    (h : HasType Γ S t T) : HasType (A :: Γ) S (t.rename Nat.succ) T :=
  h.rename fun _ _ hx => hx

/-- **Parallel substitution preserves typing.** Let $\Gamma$ and $\Delta$ be variable contexts,
$S$ a store typing, and $\sigma$ a substitution sending each variable index to a term, such
that whenever $\Gamma$ assigns type $A$ to variable $x$, the term $\sigma(x)$ has type $A$ under
$\Delta$ and $S$. If a term $t$ has type $T$ under $\Gamma$ and $S$, then the term obtained from
$t$ by applying $\sigma$ has type $T$ under $\Delta$ and $S$. -/
theorem subst {Γ Δ S : List (Ty Base)} {t : Term Base} {T : Ty Base}
    (h : HasType Γ S t T) {σ : Nat → Term Base}
    (hσ : ∀ x A, Γ[x]? = some A → HasType Δ S (σ x) A) :
    HasType Δ S (t.subst σ) T := by
  induction h generalizing Δ σ with
  | var hx => exact hσ _ _ hx
  | lam _ ih => exact .lam (ih fun | 0, _, hx => .var hx | x + 1, _, hx => (hσ x _ hx).weaken _)
  | _ => constructor <;> solve_by_elim

/-- **Substitution lemma for the lambda calculus with references.** Let $\Gamma$ be a variable
context and $S$ a store typing. If a term $t$ has type $T$ under $S$ and the context that extends
$\Gamma$ by a new innermost variable (index $0$) of type $A$, and a term $s$ has type $A$ under
$\Gamma$ and $S$, then substituting $s$ for variable $0$ in $t$ (and lowering every other free
variable of $t$ by one) gives a term of type $T$ under $\Gamma$ and $S$.

This is TAPL Lemma 13.5.4 in de Bruijn form. -/
theorem instantiate {Γ S : List (Ty Base)} {body s : Term Base} {A T : Ty Base}
    (hbody : HasType (A :: Γ) S body T) (hs : HasType Γ S s A) :
    HasType Γ S (body.instantiate s) T :=
  hbody.subst fun | 0, _, hx => Option.some.inj hx ▸ hs | _ + 1, _, hx => .var hx

/-- **Store-typing weakening.** Let $\Gamma$ be a variable context and let $S$ and $S'$ be store
typings such that $S$ is a prefix of $S'$. If a term $t$ has type $T$ under $\Gamma$ and $S$,
then $t$ has type $T$ under $\Gamma$ and $S'$.

This is TAPL Lemma 13.5.6, with the extension of store typings taken as the prefix order on
lists. -/
theorem extendStore {Γ S S' : List (Ty Base)} {t : Term Base} {T : Ty Base}
    (h : HasType Γ S t T) (hS : S <+: S') : HasType Γ S' t T := by
  induction h with
  | loc hl =>
    obtain ⟨_, rfl⟩ := hS
    exact .loc ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp hl).1).trans hl)
  | _ => constructor <;> solve_by_elim

end HasType

namespace StoreTyped

variable {Γ S : List (Ty Base)} {μ : Store Base}

/-- **Retyping a well-typed store under an extended store typing.** Let $\Gamma$ be a variable
context, let $S$ and $S'$ be store typings such that $S$ is a prefix of $S'$, and let $\mu$ be a
store that is well typed under $\Gamma$ and $S$. Then $\mu$ and $S$ have the same length, and for
every location $l$ less than this length, the entry of $\mu$ at $l$ is a value that has, under
$\Gamma$ and $S'$, the type that $S$ assigns to $l$. -/
theorem extendStore {S' : List (Ty Base)} (h : StoreTyped Γ S μ) (hS : S <+: S') :
    List.Forall₂ (fun v T => v.Value ∧ HasType Γ S' v T) μ S :=
  h.imp fun _ _ hv => ⟨hv.1, hv.2.extendStore hS⟩

/-- **Allocation preserves store typing.** Let $\Gamma$ be a variable context, $S$ a store
typing and $\mu$ a store that is well typed under $\Gamma$ and $S$. If $v$ is a value of type
$T$ under $\Gamma$ and $S$, then the store obtained by appending $v$ at the end of $\mu$ is well
typed under $\Gamma$ and the store typing obtained by appending $T$ at the end of $S$. -/
theorem append {v : Term Base} {T : Ty Base} (h : StoreTyped Γ S μ) (hval : v.Value)
    (hv : HasType Γ S v T) : StoreTyped Γ (S ++ [T]) (μ ++ [v]) :=
  List.rel_append (h.extendStore (List.prefix_append S [T]))
    (.cons ⟨hval, hv.extendStore (List.prefix_append S [T])⟩ .nil)

/-- **Assignment preserves store typing.** Let the store $\mu$ be well typed under the variable
context $\Gamma$ and the store typing $S$, and let $l$ be a location to which $S$ assigns the
type $T$. If $v$ is a value of type $T$ under $\Gamma$ and $S$, then the store obtained from
$\mu$ by overwriting the entry at $l$ with $v$ is well typed under $\Gamma$ and $S$.

This is TAPL Lemma 13.5.5. -/
theorem set {l : Nat} {v : Term Base} {T : Ty Base} (h : StoreTyped Γ S μ)
    (hl : S[l]? = some T) (hval : v.Value) (hv : HasType Γ S v T) :
    StoreTyped Γ S (μ.set l v) := by
  unfold StoreTyped at h ⊢
  suffices key : ∀ (μ₀ : Store Base) (S₀ : List (Ty Base)) (l : Nat),
      List.Forall₂ (fun v T => v.Value ∧ HasType Γ S v T) μ₀ S₀ → S₀[l]? = some T →
      List.Forall₂ (fun v T => v.Value ∧ HasType Γ S v T) (μ₀.set l v) S₀ from key μ S l h hl
  intro μ₀ S₀ l h₀ hl₀
  induction h₀ generalizing l with
  | nil => simp at hl₀
  | cons hhead _ ih =>
      cases l with
      | zero =>
          cases hl₀
          exact .cons ⟨hval, hv⟩ ‹_›
      | succ l => exact .cons hhead (ih l hl₀)

end StoreTyped

/-- **Preservation for the lambda calculus with references.** Let $\Gamma$ be a variable context
and $S$ a store typing. If a term $t$ has type $T$ under $\Gamma$ and $S$, the store $\mu$ is
well typed under $\Gamma$ and $S$, and $t$ with store $\mu$ takes one evaluation step to $t'$
with store $\mu'$, then there is a store typing $S'$ having $S$ as a prefix such that $t'$ has
type $T$ under $\Gamma$ and $S'$ and $\mu'$ is well typed under $\Gamma$ and $S'$.

This is TAPL Theorem 13.5.3, with the extension of store typings taken as the prefix order on
lists. -/
theorem preservation {Γ S : List (Ty Base)} {t t' : Term Base} {μ μ' : Store Base}
    {T : Ty Base} (ht : HasType Γ S t T) (hμ : StoreTyped Γ S μ) (hstep : Step t μ t' μ') :
    ∃ S', S <+: S' ∧ HasType Γ S' t' T ∧ StoreTyped Γ S' μ' := by
  induction hstep generalizing T with
  | appAbs _ => match ht with
    | .app (.lam hbody) ha => exact ⟨S, List.prefix_refl S, hbody.instantiate ha, hμ⟩
  | refValue hval => match ht with
    | .ref hv => exact ⟨_, List.prefix_append S _, .loc (by simp [hμ.length_eq]), hμ.append hval hv⟩
  | derefLoc hl => match ht with
    | .deref (.loc hlS) =>
      obtain ⟨_, hv, _, hvT⟩ := hμ.exists_of_getElem? hlS
      exact ⟨S, List.prefix_refl S, Option.some.inj (hv.symm.trans hl) ▸ hvT, hμ⟩
  | assignLoc hval _ => match ht with
    | .assign (.loc hlS) ht₂ => exact ⟨S, List.prefix_refl S, .unit, hμ.set hlS hval ht₂⟩
  | _ =>
    -- For a congruence step, weaken the unchanged subterms to the resulting store typing.
    rename_i ih
    cases ht
    obtain ⟨S', hS, ht', hμ'⟩ := ih (by assumption) hμ
    refine ⟨S', hS, ?_, hμ'⟩
    constructor <;> solve_by_elim [HasType.extendStore]

/-- **Preservation for multi-step evaluation.** Let $\Gamma$ be a variable context and $S$ a
store typing. If a term $t$ has type $T$ under $\Gamma$ and $S$, the store $\mu$ is well typed
under $\Gamma$ and $S$, and $t$ with store $\mu$ evaluates in zero or more steps to $t'$ with
store $\mu'$, then there is a store typing $S'$ having $S$ as a prefix such that $t'$ has type
$T$ under $\Gamma$ and $S'$ and $\mu'$ is well typed under $\Gamma$ and $S'$. -/
theorem Steps.preservation {Γ S : List (Ty Base)} {t t' : Term Base}
    {μ μ' : Store Base} {T : Ty Base} (h : Steps t μ t' μ')
    (ht : HasType Γ S t T) (hμ : StoreTyped Γ S μ) :
    ∃ S', S <+: S' ∧ HasType Γ S' t' T ∧ StoreTyped Γ S' μ' := by
  suffices key : ∀ c : Term Base × Store Base,
      Relation.ReflTransGen (fun c c' => Step c.1 c.2 c'.1 c'.2) (t, μ) c →
      ∃ S', S <+: S' ∧ HasType Γ S' c.1 T ∧ StoreTyped Γ S' c.2 from key _ h
  intro c hc
  induction hc with
  | refl => exact ⟨S, List.prefix_refl S, ht, hμ⟩
  | tail _ hstep ih =>
    obtain ⟨S₁, hS₁, ht₁, hμ₁⟩ := ih
    obtain ⟨S₂, hS₂, h₂⟩ := References.preservation ht₁ hμ₁ hstep
    exact ⟨S₂, hS₁.trans hS₂, h₂⟩

/-- **Type safety.** Let $S$ be a store typing, $T$ a type, $t$ a term of type $T$ in the
empty variable context under $S$, and $\mu$ a store that is well typed under $S$ in the empty
context. If the configuration $(t, \mu)$ evaluates in zero or more steps to $(t', \mu')$, then
$t'$ is a value or $(t', \mu')$ takes a step to some configuration $(t'', \mu'')$. So a closed
term that is well typed in a well-typed store never reaches a stuck configuration. -/
theorem typeSafety {S : List (Ty Base)} {t t' : Term Base} {μ μ' : Store Base}
    {T : Ty Base} (ht : HasType [] S t T) (hμ : StoreTyped [] S μ)
    (h : Steps t μ t' μ') : t'.Value ∨ ∃ t'' μ'', Step t' μ' t'' μ'' := by
  obtain ⟨S', _, ht', hμ'⟩ := h.preservation ht hμ
  exact progress ht' hμ'

/-- **Type safety from the empty store.** A closed term typed under the empty store typing, run
from the empty store, never gets stuck: every term it reaches in zero or more steps, together
with the store reached alongside it, is a value or can take a further step. -/
theorem typeSafety_empty {t t' : Term Base} {μ' : Store Base} {T : Ty Base}
    (ht : HasType [] [] t T) (h : Steps t [] t' μ') :
    t'.Value ∨ ∃ t'' μ'', Step t' μ' t'' μ'' :=
  typeSafety ht .nil h

end Cslib.Languages.LambdaCalculus.References
