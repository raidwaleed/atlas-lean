/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal.Labels
public import Mathlib.Data.DFinsupp.WellFounded
public import Mathlib.SetTheory.Ordinal.Basic
import CSLibExt.Logics.Modal.MuCalculusApproximants

/-!
# Every model carries labels with ordinal ranks

A *stage* assigns an ordinal to every node; for the node of a least fixed point it says at which
approximant the bound variable is read. The least stage, in the lexicographic order, at which a node
is true at a world gives the ranks of a coherent label (`exists_labels`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal

open Cslib.Modal Cslib.Modal.MuCalculus

variable {S : Nodes} {n : ℕ}

/-- An ordinal for each of the `n` nodes. -/
private abbrev Stage (n : ℕ) := Fin n → Ordinal.{0}

/-- Some stage that agrees with `s` on the nodes `c ≤ x` with `c < y`, and is smaller at `y` if
`y ≤ x` is a least fixed point, makes the node `y` true at `v`. -/
private def Move {W : Type} (S : Nodes) (T : ℕ → Stage n → W → Prop) (x y : ℕ) (s : Stage n)
    (v : W) : Prop :=
  ∃ s' : Stage n, (∀ c : Fin n, c.1 < y → c.1 ≤ x → s' c = s c) ∧
    (∀ c : Fin n, c.1 = y → c.1 ≤ x → S.tag y = 9 → s' c < s c) ∧ T y s' v

private theorem Move.mono {W : Type} {T T' : ℕ → Stage n → W → Prop} {x y : ℕ} {s : Stage n}
    {v : W} (h : Move S T x y s v) (hT : ∀ s, T y s v → T' y s v) : Move S T' x y s v := by
  obtain ⟨s', h₁, h₂, h₃⟩ := h
  exact ⟨s', h₁, h₂, hT _ h₃⟩

/-- The truth `T` of nodes at stages and worlds respects the connectives at the node `x`, where
`out b` says that the variable bound at the node `b` holds. -/
private structure Local {W : Type} (S : Nodes) (M : KripkeModel W ℕ)
    (T : ℕ → Stage n → W → Prop) (out : ℕ → Prop) (x : ℕ) (s : Stage n) (w : W) : Prop where
  atom : S.tag x = 0 → M.valuation w (S.arg x)
  natom : S.tag x = 1 → ¬ M.valuation w (S.arg x)
  bot : S.tag x ≠ 3
  var : S.tag x = 2 → out (S.arg x) ∨ Move S T x (S.arg x) s w
  and : S.tag x = 5 → Move S T x (x + 1) s w ∧ Move S T x (S.arg x) s w
  or : S.tag x = 6 → Move S T x (x + 1) s w ∨ Move S T x (S.arg x) s w
  box : S.tag x = 7 → ∀ v, M.rel w v → Move S T x (x + 1) s v
  dia : S.tag x = 8 → ∃ v, M.rel w v ∧ Move S T x (x + 1) s v
  fix : S.tag x = 9 ∨ S.tag x = 10 → Move S T x (x + 1) s w

private theorem Local.mono {W : Type} {M : KripkeModel W ℕ} {T T' : ℕ → Stage n → W → Prop}
    {out out' : ℕ → Prop} {x : ℕ} {s : Stage n} {w : W} (h : Local S M T out x s w)
    (hT : ∀ y s v, T y s v → T' y s v)
    (ho : S.tag x = 2 → out (S.arg x) → out' (S.arg x) ∨ Move S T' x (S.arg x) s w) :
    Local S M T' out' x s w where
  atom := h.atom
  natom := h.natom
  bot := h.bot
  var ht := (h.var ht).elim (ho ht) fun h => .inr (h.mono fun s => hT _ s _)
  and ht := (h.and ht).imp (·.mono fun s => hT _ s _) (·.mono fun s => hT _ s _)
  or ht := (h.or ht).imp (·.mono fun s => hT _ s _) (·.mono fun s => hT _ s _)
  box ht v hv := (h.box ht v hv).mono fun s => hT _ s _
  dia ht := (h.dia ht).imp fun _ h => ⟨h.1, h.2.mono fun s => hT _ s _⟩
  fix ht := (h.fix ht).mono fun s => hT _ s _

/-- A step to a later node is allowed if the stages of all nodes before the later one are kept. -/
private theorem Move.of_lt {W : Type} {T : ℕ → Stage n → W → Prop} {x y : ℕ} {s : Stage n} {v : W}
    (hxy : x < y)
    (h : ∃ s' : Stage n, (∀ c : Fin n, c.1 < y → s' c = s c) ∧ T y s' v) : Move S T x y s v := by
  obtain ⟨s', h₁, h₂⟩ := h
  exact ⟨s', fun c hc _ => h₁ c hc, fun c hc hx => by omega, h₂⟩

/-- For an environment that depends only on the stages of the nodes before the formula, the nodes of
the formula have a notion of truth at stages that respects the connectives. Wherever the formula is
true, its first node is true at a stage that agrees with the given one before the formula. -/
private theorem exists_truth {W : Type} (M : KripkeModel W ℕ) : ∀ (φ : MuFormula ℕ) {i j d : ℕ}
    {β : ℕ → ℕ}, Occ S φ i j β → MuFormula.ClosedAt d φ → j ≤ n →
      ∀ env : Stage n → ℕ → W → Prop,
        (∀ s s' : Stage n, (∀ c : Fin n, c.1 < i → s c = s' c) → env s = env s') →
      ∃ T : ℕ → Stage n → W → Prop,
        (∀ s w, sat M (env s) φ w → ∃ s' : Stage n, (∀ c : Fin n, c.1 < i → s' c = s c) ∧
          T i s' w) ∧
        ∀ x s w, T x s w → (i ≤ x ∧ x < j) ∧
          Local S M T (fun b => ∃ k < d, b = β k ∧ env s k w) x s w := by
  -- A formula without subformulas is true at its only node when it is true.
  have leaf : ∀ {φ : MuFormula ℕ} {i d : ℕ} {β : ℕ → ℕ} {env : Stage n → ℕ → W → Prop},
      (∀ s w, sat M (env s) φ w → Local S M (fun x s w => x = i ∧ sat M (env s) φ w)
        (fun b => ∃ k < d, b = β k ∧ env s k w) i s w) →
      ∃ T : ℕ → Stage n → W → Prop,
        (∀ s w, sat M (env s) φ w → ∃ s' : Stage n, (∀ c : Fin n, c.1 < i → s' c = s c) ∧
          T i s' w) ∧
        ∀ x s w, T x s w → (i ≤ x ∧ x < i + 1) ∧
          Local S M T (fun b => ∃ k < d, b = β k ∧ env s k w) x s w := by
    intro φ i d β env h
    refine ⟨fun x s w => x = i ∧ sat M (env s) φ w, fun s w hs => ⟨s, fun _ _ => rfl, rfl, hs⟩, ?_⟩
    rintro x s w ⟨rfl, hs⟩
    exact ⟨⟨le_rfl, x.lt_succ_self⟩, h s w hs⟩
  intro φ
  induction φ with
  | atom a =>
    rintro i j d β ⟨h, rfl, rfl⟩ - - env -
    refine leaf fun s w hs => ?_
    constructor <;> intros <;> first | omega | exact hs
  | natom a =>
    rintro i j d β ⟨h, rfl, rfl⟩ - - env -
    refine leaf fun s w hs => ?_
    constructor <;> intros <;> first | omega | exact hs
  | var k =>
    rintro i j d β ⟨h, h', rfl⟩ hcl - env -
    refine leaf fun s w hs => ?_
    constructor <;> intros <;> first | omega | exact .inl ⟨k, hcl, h', hs⟩
  | bot =>
    rintro i j d β ⟨h, rfl⟩ - - env -
    exact leaf fun s w hs => hs.elim
  | top =>
    rintro i j d β ⟨h, rfl⟩ - - env -
    refine leaf fun s w hs => ?_
    constructor <;> intros <;> omega
  | and φ ψ ih₁ ih₂ =>
    rintro i j d β ⟨h, s₁, s₂⟩ hcl hj env he
    have l₁ := s₁.lt
    have l₂ := s₂.lt
    obtain ⟨T₁, r₁, t₁⟩ := ih₁ s₁ hcl.1 (by omega) env fun s s' hs =>
      he s s' fun c hc => hs c (by omega)
    obtain ⟨T₂, r₂, t₂⟩ := ih₂ s₂ hcl.2 hj env fun s s' hs => he s s' fun c hc => hs c (by omega)
    refine ⟨fun x s w => (x = i ∧ sat M (env s) (.and φ ψ) w) ∨ T₁ x s w ∨ T₂ x s w,
      fun s w hs => ⟨s, fun _ _ => rfl, .inl ⟨rfl, hs⟩⟩, ?_⟩
    rintro x s w (⟨rfl, hs⟩ | hs | hs)
    · refine ⟨⟨le_rfl, by omega⟩, ?_⟩
      have m₁ := Move.of_lt (S := S) x.lt_succ_self (r₁ s w hs.1)
      have m₂ := Move.of_lt (S := S) (show x < S.arg x by omega) (r₂ s w hs.2)
      constructor <;> intros <;> try omega
      exact ⟨m₁.mono fun s h => .inr (.inl h), m₂.mono fun s h => .inr (.inr h)⟩
    · obtain ⟨h₁, h₂⟩ := t₁ x s w hs
      exact ⟨by omega, h₂.mono (fun y s v h => .inr (.inl h)) fun _ => .inl⟩
    · obtain ⟨h₁, h₂⟩ := t₂ x s w hs
      exact ⟨by omega, h₂.mono (fun y s v h => .inr (.inr h)) fun _ => .inl⟩
  | or φ ψ ih₁ ih₂ =>
    rintro i j d β ⟨h, s₁, s₂⟩ hcl hj env he
    have l₁ := s₁.lt
    have l₂ := s₂.lt
    obtain ⟨T₁, r₁, t₁⟩ := ih₁ s₁ hcl.1 (by omega) env fun s s' hs =>
      he s s' fun c hc => hs c (by omega)
    obtain ⟨T₂, r₂, t₂⟩ := ih₂ s₂ hcl.2 hj env fun s s' hs => he s s' fun c hc => hs c (by omega)
    refine ⟨fun x s w => (x = i ∧ sat M (env s) (.or φ ψ) w) ∨ T₁ x s w ∨ T₂ x s w,
      fun s w hs => ⟨s, fun _ _ => rfl, .inl ⟨rfl, hs⟩⟩, ?_⟩
    rintro x s w (⟨rfl, hs⟩ | hs | hs)
    · refine ⟨⟨le_rfl, by omega⟩, ?_⟩
      have m : Move S T₁ x (x + 1) s w ∨ Move S T₂ x (S.arg x) s w :=
        hs.imp (fun hs => Move.of_lt x.lt_succ_self (r₁ s w hs)) fun hs =>
          Move.of_lt (by omega) (r₂ s w hs)
      constructor <;> intros <;> try omega
      exact m.imp (·.mono fun s h => .inr (.inl h)) (·.mono fun s h => .inr (.inr h))
    · obtain ⟨h₁, h₂⟩ := t₁ x s w hs
      exact ⟨by omega, h₂.mono (fun y s v h => .inr (.inl h)) fun _ => .inl⟩
    · obtain ⟨h₁, h₂⟩ := t₂ x s w hs
      exact ⟨by omega, h₂.mono (fun y s v h => .inr (.inr h)) fun _ => .inl⟩
  | box φ ih =>
    rintro i j d β ⟨h, s₁⟩ hcl hj env he
    have l₁ := s₁.lt
    obtain ⟨T₁, r₁, t₁⟩ := ih s₁ hcl hj env fun s s' hs => he s s' fun c hc => hs c (by omega)
    refine ⟨fun x s w => (x = i ∧ sat M (env s) (.box φ) w) ∨ T₁ x s w,
      fun s w hs => ⟨s, fun _ _ => rfl, .inl ⟨rfl, hs⟩⟩, ?_⟩
    rintro x s w (⟨rfl, hs⟩ | hs)
    · refine ⟨⟨le_rfl, by omega⟩, ?_⟩
      constructor <;> intros <;> try omega
      rename_i v hv
      exact (Move.of_lt x.lt_succ_self (r₁ s v (hs v hv))).mono fun s h => .inr h
    · obtain ⟨h₁, h₂⟩ := t₁ x s w hs
      exact ⟨by omega, h₂.mono (fun y s v h => .inr h) fun _ => .inl⟩
  | dia φ ih =>
    rintro i j d β ⟨h, s₁⟩ hcl hj env he
    have l₁ := s₁.lt
    obtain ⟨T₁, r₁, t₁⟩ := ih s₁ hcl hj env fun s s' hs => he s s' fun c hc => hs c (by omega)
    refine ⟨fun x s w => (x = i ∧ sat M (env s) (.dia φ) w) ∨ T₁ x s w,
      fun s w hs => ⟨s, fun _ _ => rfl, .inl ⟨rfl, hs⟩⟩, ?_⟩
    rintro x s w (⟨rfl, hs⟩ | hs)
    · refine ⟨⟨le_rfl, by omega⟩, ?_⟩
      constructor <;> intros <;> try omega
      obtain ⟨v, hv, hs⟩ := hs
      exact ⟨v, hv, (Move.of_lt x.lt_succ_self (r₁ s v hs)).mono fun s h => .inr h⟩
    · obtain ⟨h₁, h₂⟩ := t₁ x s w hs
      exact ⟨by omega, h₂.mono (fun y s v h => .inr h) fun _ => .inl⟩
  | mu φ ih =>
    rintro i j d β ⟨h, s₁⟩ hcl hj env he
    have l₁ := s₁.lt
    -- The bound variable is read at the approximant given by the stage of the node.
    let c₀ : Fin n := ⟨i, by omega⟩
    let env' : Stage n → ℕ → W → Prop := fun s =>
      extendEnv (env s) ((approximants M (env s) φ).muLt (s c₀))
    have he₀ (s : Stage n) (o : Ordinal) : env (Function.update s c₀ o) = env s :=
      he _ _ fun c hc => Function.update_of_ne (Fin.ne_of_lt hc) _ _
    obtain ⟨T₁, r₁, t₁⟩ := ih s₁ hcl hj env' fun s s' hs => by
      simp only [env', he s s' fun c hc => hs c (by omega), hs c₀ i.lt_succ_self]
    -- An approximant makes the node true at its stage.
    have root (s : Stage n) (o : Ordinal) (w : W) (hs : (approximants M (env s) φ).mu o w) :
        ∃ s' : Stage n, (∀ c : Fin n, c.1 < i → s' c = s c) ∧ s' c₀ = o ∧ T₁ (i + 1) s' w := by
      obtain ⟨s', h₁, h₂⟩ := r₁ (Function.update s c₀ o) w (by
        simpa only [env', he₀, Function.update_self] using
          (approximants_mu_iff M (env s) φ o w).mp hs)
      exact ⟨s', fun c hc => (h₁ c (by omega)).trans
        (Function.update_of_ne (Fin.ne_of_lt hc) _ _), (h₁ c₀ i.lt_succ_self).trans
          (Function.update_self ..), h₂⟩
    refine ⟨fun x s w => (x = i ∧ T₁ (i + 1) s w) ∨ T₁ x s w, fun s w hs => ?_, ?_⟩
    · rw [sat_mu_eq_iSup_approximants_mu] at hs
      obtain ⟨o, ho⟩ : ∃ o, (approximants M (env s) φ).mu o w := by
        simpa only [iSup_apply, iSup_Prop_eq] using hs
      obtain ⟨s', h₁, -, h₂⟩ := root s o w ho
      exact ⟨s', h₁, .inl ⟨rfl, h₂⟩⟩
    rintro x s w (⟨rfl, hs⟩ | hs)
    · refine ⟨⟨le_rfl, by omega⟩, ?_⟩
      constructor <;> intros <;> try omega
      exact Move.of_lt x.lt_succ_self ⟨s, fun _ _ => rfl, .inr hs⟩
    · obtain ⟨h₁, h₂⟩ := t₁ x s w hs
      refine ⟨by omega, h₂.mono (fun y s v h => .inr h) fun ht => ?_⟩
      rintro ⟨k, hk, hb, hs⟩
      cases k with
      | succ k => exact .inl ⟨k, by omega, hb, hs⟩
      | zero =>
        obtain ⟨o, ho, hs⟩ := (approximants_muLt_iff M (env s) φ _ w).mp hs
        obtain ⟨s', h₃, h₄, h₅⟩ := root s o w hs
        refine .inr ⟨s', fun c hc _ => h₃ c (by simpa [hb, bind] using hc), fun c hc _ _ => ?_,
          .inl ⟨hb, h₅⟩⟩
        obtain rfl : c = c₀ := Fin.ext (hc.trans hb)
        exact h₄ ▸ ho
  | nu φ ih =>
    rintro i j d β ⟨h, s₁⟩ hcl hj env he
    have l₁ := s₁.lt
    let env' : Stage n → ℕ → W → Prop := fun s => extendEnv (env s) (sat M (env s) (.nu φ))
    obtain ⟨T₁, r₁, t₁⟩ := ih s₁ hcl hj env' fun s s' hs => by
      simp only [env', he s s' fun c hc => hs c (by omega)]
    refine ⟨fun x s w => (x = i ∧ sat M (env s) (.nu φ) w) ∨ T₁ x s w,
      fun s w hs => ⟨s, fun _ _ => rfl, .inl ⟨rfl, hs⟩⟩, ?_⟩
    rintro x s w (⟨rfl, hs⟩ | hs)
    · refine ⟨⟨le_rfl, by omega⟩, ?_⟩
      constructor <;> intros <;> try omega
      exact (Move.of_lt x.lt_succ_self (r₁ s w (nu_post_fixed M (env s) φ w hs))).mono
        fun s h => .inr h
    · obtain ⟨h₁, h₂⟩ := t₁ x s w hs
      refine ⟨by omega, h₂.mono (fun y s v h => .inr h) fun ht => ?_⟩
      rintro ⟨k, hk, hb, hs⟩
      cases k with
      | succ k => exact .inl ⟨k, by omega, hb, hs⟩
      | zero =>
        have hb : S.arg x = i := hb
        exact .inr ⟨s, fun _ _ _ => rfl, fun c hc _ h' => by rw [hb, h] at h'; omega,
          .inl ⟨hb, hs⟩⟩

/-! ### Ranks -/

-- The ranks: a stage, cut off after a node, in the lexicographic order.
@[nolint docBlame]
abbrev Rank (n : ℕ) := Lex (Fin n → Ordinal.{0})

/-- The stage `s`, cut off after the node `b`. -/
private noncomputable def cut (b : ℕ) (s : Stage n) : Rank n :=
  toLex fun c => if c.1 ≤ b then s c else 0

private theorem cut_congr {b : ℕ} {s s' : Stage n} (h : ∀ c : Fin n, c.1 ≤ b → s c = s' c) :
    cut b s = cut b s' :=
  congrArg toLex (funext fun c => by by_cases hc : c.1 ≤ b <;> simp [hc, h])

private theorem cut_mono {b : ℕ} {s s' : Stage n} (h : toLex s ≤ toLex s') :
    cut b s ≤ cut b s' := by
  rcases h.eq_or_lt with h | ⟨c, h₁, h₂⟩
  · rw [toLex_inj.mp h]
  · by_cases hc : c.1 ≤ b
    · refine le_of_lt ⟨c, fun c' hc' => ?_, ?_⟩
      · have : s c' = s' c' := h₁ c' hc'
        simp [cut, this]
      · have : s c < s' c := h₂
        simpa [cut, hc] using this
    · refine (cut_congr fun c' hc' => h₁ c' ?_).le
      exact Fin.lt_def.mpr (by omega)

private theorem cut_lt {y : Fin n} {s s' : Stage n} (h : ∀ c : Fin n, c.1 < y.1 → s c = s' c)
    (hy : s y < s' y) : cut y s < cut y s' := by
  refine ⟨y, fun c hc => ?_, ?_⟩
  · have := h c hc
    simp [cut, this]
  · simpa [cut] using hy

-- Every model carries coherent labels. If the nodes `0, …, n - 1` belong to a closed formula, then
-- the worlds of every model have coherent labels with ranks in a well-order such that only these
-- nodes are live, the labels respect the live boxes and diamonds, and the first node is live
-- wherever the formula is true.
theorem exists_labels {W : Type} (M : KripkeModel W ℕ) {φ : MuFormula ℕ} {β : ℕ → ℕ}
    (hφ : Occ S φ 0 n β) (hcl : φ.Closed) : ∃ lab : W → Label (Rank n),
      (∀ w, Coherent S (lab w)) ∧ (∀ w x, (lab w).live x → x < n) ∧
      (∀ w v, M.rel w v → Boxes S (lab w) (lab v)) ∧
      (∀ w x, (lab w).live x → S.tag x = 8 →
        ∃ v, M.rel w v ∧ Step S x (x + 1) (lab w) (lab v)) ∧
      ∀ w, sat M (fun _ _ => False) φ w → (lab w).live 0 := by
  classical
  obtain ⟨T, hroot, hT⟩ := exists_truth M φ hφ hcl le_rfl (fun _ _ _ => False) fun _ _ _ => rfl
  have wf : WellFounded ((· < ·) : Rank n → Rank n → Prop) := wellFounded_lt
  let sig (w : W) (x : ℕ) : Rank n :=
    if h : {s : Rank n | T x (ofLex s) w}.Nonempty then wf.min _ h else toLex fun _ => 0
  have hsig {w : W} {x : ℕ} (h : ∃ s, T x s w) : T x (ofLex (sig w x)) w := by
    have h : {s : Rank n | T x (ofLex s) w}.Nonempty := h
    simp only [sig, dite_eq_left h]
    exact wf.min_mem _ h
  have hmin {w : W} {x : ℕ} {s : Stage n} (h : T x s w) : sig w x ≤ toLex s := by
    have h' : {s : Rank n | T x (ofLex s) w}.Nonempty := ⟨toLex s, h⟩
    simp only [sig, dite_eq_left h']
    exact not_lt.mp (wf.not_lt_min _ (x := toLex s) h)
  let lab (w : W) : Label (Rank n) := ⟨fun x => ∃ s, T x s w, fun x b => cut b (ofLex (sig w x))⟩
  have hlt {w : W} {x : ℕ} (h : ∃ s, T x s w) : x < n := (hT x _ w (hsig h)).1.2
  have step {w v : W} {x y : ℕ} (hx : ∃ s, T x s w) (h : Move S T x y (ofLex (sig w x)) v) :
      Step S x y (lab w) (lab v) := by
    obtain ⟨s', h₁, h₂, h₃⟩ := h
    have hn := hlt hx
    refine ⟨⟨s', h₃⟩, fun b hb ht => ⟨fun hy => ?_, ?_⟩⟩
    · exact (cut_mono (hmin h₃)).trans (cut_congr fun c hc => h₁ c (by omega) (by omega)).le
    · rintro rfl
      exact (cut_mono (hmin h₃)).trans_lt (cut_lt (y := ⟨b, by omega⟩)
        (fun c hc => h₁ c hc (hc.le.trans hb)) (h₂ ⟨b, by omega⟩ rfl hb ht))
  have loc {w : W} {x : ℕ} (hx : ∃ s, T x s w) :
      Local S M T (fun _ => False) x (ofLex (sig w x)) w :=
    (hT x _ w (hsig hx)).2.mono (fun _ _ _ => id) fun _ ⟨_, hk, _⟩ => absurd hk (Nat.not_lt_zero _)
  refine ⟨lab, fun w => ?_, fun w x h => hlt h, fun w v hv x hx ht => ?_, fun w x hx ht => ?_,
    fun w hw => ?_⟩
  · constructor
    · intro x y hx hy hx' hy' h
      exact (loc hy).natom hy' (h ▸ (loc hx).atom hx')
    · exact fun x hx => (loc hx).bot
    · exact fun x hx ht => step hx (((loc hx).var ht).resolve_left id)
    · exact fun x hx ht => ((loc hx).and ht).imp (step hx) (step hx)
    · exact fun x hx ht => ((loc hx).or ht).imp (step hx) (step hx)
    · exact fun x hx ht => step hx ((loc hx).fix ht)
  · exact step hx ((loc hx).box ht v hv)
  · exact ((loc hx).dia ht).imp fun v h => ⟨h.1, step hx h.2⟩
  · obtain ⟨s', -, h⟩ := hroot (fun _ => 0) w hw
    exact ⟨s', h⟩

end MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal
