/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.MuCalculusEncoding

/-!
# Labels of worlds that certify the truth of a μ-calculus formula

The nodes of a formula are numbered in the order of its tokens. A *label* gives a world a set of
live nodes and a rank for every node `x` and every node `b`; the ranks matter where `b` is a
μ-binder, the node of a least fixed point. A label is *coherent* when the live nodes respect the
connectives, by allowed steps: on a step `x → y`, a μ-binder `b ≤ x` has nonincreasing rank if
`b < y` and strictly decreasing rank if `b = y`. With ranks in a well-order and with compatible
valuation and modal witnesses, a live root certifies truth of a closed formula (`sat_of_labels`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal

open Cslib.Modal Cslib.Modal.MuCalculus

/-! ### Nodes of a formula -/

-- The nodes of a formula: the kind of every node (`0` atom, `1` negated atom, `2` variable, `3`
-- falsity, `4` truth, `5` conjunction, `6` disjunction, `7` box, `8` diamond, `9` least and `10`
-- greatest fixed point), and its argument: the atom, the binder of a variable, or the second child
-- of a conjunction or disjunction. The first child of a node is the next node.
@[nolint docBlame]
structure Nodes where
  -- The kind of a node.
  tag : ℕ → ℕ
  -- The argument of a node.
  arg : ℕ → ℕ

attribute [nolint docBlame] Nodes.tag Nodes.arg

-- The list `β` of binders, extended by the binder `i`.
@[nolint docBlame]
def bind (i : ℕ) (β : ℕ → ℕ) : ℕ → ℕ
  | 0 => i
  | k + 1 => β k

-- The formula has the nodes `i, …, j - 1`, and its free variable `k` is bound at the node `β k`.
@[nolint docBlame]
def Occ (S : Nodes) : MuFormula ℕ → ℕ → ℕ → (ℕ → ℕ) → Prop
  | .atom a, i, j, _ => S.tag i = 0 ∧ S.arg i = a ∧ j = i + 1
  | .natom a, i, j, _ => S.tag i = 1 ∧ S.arg i = a ∧ j = i + 1
  | .var n, i, j, β => S.tag i = 2 ∧ S.arg i = β n ∧ j = i + 1
  | .bot, i, j, _ => S.tag i = 3 ∧ j = i + 1
  | .top, i, j, _ => S.tag i = 4 ∧ j = i + 1
  | .and φ ψ, i, j, β => S.tag i = 5 ∧ Occ S φ (i + 1) (S.arg i) β ∧ Occ S ψ (S.arg i) j β
  | .or φ ψ, i, j, β => S.tag i = 6 ∧ Occ S φ (i + 1) (S.arg i) β ∧ Occ S ψ (S.arg i) j β
  | .box φ, i, j, β => S.tag i = 7 ∧ Occ S φ (i + 1) j β
  | .dia φ, i, j, β => S.tag i = 8 ∧ Occ S φ (i + 1) j β
  | .mu φ, i, j, β => S.tag i = 9 ∧ Occ S φ (i + 1) j (bind i β)
  | .nu φ, i, j, β => S.tag i = 10 ∧ Occ S φ (i + 1) j (bind i β)

variable {S : Nodes}

theorem Occ.lt {φ : MuFormula ℕ} : ∀ {i j : ℕ} {β : ℕ → ℕ}, Occ S φ i j β → i < j := by
  induction φ with
  | atom | natom | var => rintro i j β ⟨-, -, rfl⟩; exact i.lt_succ_self
  | bot | top => rintro i j β ⟨-, rfl⟩; exact i.lt_succ_self
  | and φ ψ h₁ h₂ | or φ ψ h₁ h₂ =>
    intro i j β h
    have := h₁ h.2.1
    have := h₂ h.2.2
    omega
  | box φ ih | dia φ ih | mu φ ih | nu φ ih => intro i j β h; have := ih h.2; omega

/-! ### Labels -/

variable {A : Type*} [LinearOrder A]

-- The label of a world: its live nodes, and the rank of every node `x` for every node `b`.
@[nolint docBlame]
structure Label (A : Type*) where
  -- The live nodes.
  live : ℕ → Prop
  -- The rank of a node for a binder.
  rank : ℕ → ℕ → A

attribute [nolint docBlame] Label.live Label.rank

-- The step from the node `x` with label `l` to the node `y` with label `l'` is allowed: `y` is
-- live, and for every least fixed point `b ≤ x`, the rank for `b` does not grow if `b < y` and
-- drops if `b = y`.
@[nolint docBlame]
def Step (S : Nodes) (x y : ℕ) (l l' : Label A) : Prop :=
  l'.live y ∧ ∀ b ≤ x, S.tag b = 9 →
    (b < y → l'.rank y b ≤ l.rank x b) ∧ (b = y → l'.rank y b < l.rank x b)

-- A label respects the connectives of the formula, apart from the modalities.
@[nolint docBlame]
structure Coherent (S : Nodes) (l : Label A) : Prop where
  atom : ∀ x y, l.live x → l.live y → S.tag x = 0 → S.tag y = 1 → S.arg x ≠ S.arg y
  bot : ∀ x, l.live x → S.tag x ≠ 3
  var : ∀ x, l.live x → S.tag x = 2 → Step S x (S.arg x) l l
  and : ∀ x, l.live x → S.tag x = 5 → Step S x (x + 1) l l ∧ Step S x (S.arg x) l l
  or : ∀ x, l.live x → S.tag x = 6 → Step S x (x + 1) l l ∨ Step S x (S.arg x) l l
  fix : ∀ x, l.live x → S.tag x = 9 ∨ S.tag x = 10 → Step S x (x + 1) l l

-- A world with label `l'` may be a successor of a world with label `l`: every live box is
-- respected.
@[nolint docBlame]
def Boxes (S : Nodes) (l l' : Label A) : Prop :=
  ∀ x, l.live x → S.tag x = 7 → Step S x (x + 1) l l'

private theorem step_trans {x z y : ℕ} {l l' l'' : Label A} (h : Step S x z l l')
    (hx : x < z) (h' : Step S z y l' l'') : Step S x y l l'' := by
  refine ⟨h'.1, fun b hb ht => ?_⟩
  have h₁ := (h.2 b hb ht).1 (by omega)
  have h₂ := h'.2 b (by omega) ht
  exact ⟨fun hy => (h₂.1 hy).trans h₁, fun hy => (h₂.2 hy).trans_le h₁⟩

-- Labels certify truth. In a model whose worlds have coherent labels with ranks in a well-order,
-- such that the labels respect the boxes, the live diamonds and the valuation, every live node is
-- true: a formula with free variables holds at `w` if its first node is live there and each free
-- variable holds wherever a step may lead from there to its binder.
theorem sat_of_labels [WellFoundedLT A] {W : Type*} {M : KripkeModel W ℕ} {lab : W → Label A}
    (hc : ∀ w, Coherent S (lab w)) (hb : ∀ w v, M.rel w v → Boxes S (lab w) (lab v))
    (hd : ∀ w x, (lab w).live x → S.tag x = 8 →
      ∃ v, M.rel w v ∧ Step S x (x + 1) (lab w) (lab v))
    (ha : ∀ w x, (lab w).live x → S.tag x = 0 → M.valuation w (S.arg x))
    (hn : ∀ w x, (lab w).live x → S.tag x = 1 → ¬ M.valuation w (S.arg x)) :
    ∀ (φ : MuFormula ℕ) {i j d : ℕ} {β : ℕ → ℕ} {env : ℕ → W → Prop} {w : W}, Occ S φ i j β →
      MuFormula.ClosedAt d φ → (∀ k < d, β k < i) → (lab w).live i →
      (∀ k < d, ∀ v, Step S i (β k) (lab w) (lab v) → env k v) → sat M env φ w := by
  intro φ
  induction φ with
  | atom a => rintro i j d β env w ⟨h, rfl, -⟩ - - hl -; exact ha w i hl h
  | natom a => rintro i j d β env w ⟨h, rfl, -⟩ - - hl -; exact hn w i hl h
  | var n =>
    rintro i j d β env w ⟨h, h', -⟩ hcl - hl he
    exact he n hcl w (h' ▸ (hc w).var i hl h)
  | bot => rintro i j d β env w ⟨h, -⟩ - - hl -; exact absurd h ((hc w).bot i hl)
  | top => intros; trivial
  | and φ ψ ih₁ ih₂ =>
    rintro i j d β env w ⟨h, s₁, s₂⟩ hcl hβ hl he
    obtain ⟨h₁, h₂⟩ := (hc w).and i hl h
    have := s₁.lt
    exact ⟨ih₁ s₁ hcl.1 (fun k hk => (hβ k hk).trans i.lt_succ_self) h₁.1 fun k hk v hv =>
        he k hk v (step_trans h₁ i.lt_succ_self hv),
      ih₂ s₂ hcl.2 (fun k hk => (hβ k hk).trans (by omega)) h₂.1 fun k hk v hv =>
        he k hk v (step_trans h₂ (by omega) hv)⟩
  | or φ ψ ih₁ ih₂ =>
    rintro i j d β env w ⟨h, s₁, s₂⟩ hcl hβ hl he
    have := s₁.lt
    rcases (hc w).or i hl h with h₁ | h₁
    · exact Or.inl (ih₁ s₁ hcl.1 (fun k hk => (hβ k hk).trans i.lt_succ_self) h₁.1
        fun k hk v hv => he k hk v (step_trans h₁ i.lt_succ_self hv))
    · exact Or.inr (ih₂ s₂ hcl.2 (fun k hk => (hβ k hk).trans (by omega)) h₁.1
        fun k hk v hv => he k hk v (step_trans h₁ (by omega) hv))
  | box φ ih =>
    rintro i j d β env w ⟨h, s₁⟩ hcl hβ hl he u hu
    have h₁ := hb w u hu i hl h
    exact ih s₁ hcl (fun k hk => (hβ k hk).trans i.lt_succ_self) h₁.1 fun k hk v hv =>
      he k hk v (step_trans h₁ i.lt_succ_self hv)
  | dia φ ih =>
    rintro i j d β env w ⟨h, s₁⟩ hcl hβ hl he
    obtain ⟨u, hu, h₁⟩ := hd w i hl h
    exact ⟨u, hu, ih s₁ hcl (fun k hk => (hβ k hk).trans i.lt_succ_self) h₁.1 fun k hk v hv =>
      he k hk v (step_trans h₁ i.lt_succ_self hv)⟩
  | mu φ ih =>
    rintro i j d β env w ⟨h, s₁⟩ hcl hβ hl he T hT
    -- Every world that a step may reach at the binder is in `T`, by induction on its rank there.
    suffices H : ∀ (a : A) (u : W), (lab u).rank i i = a → (lab u).live i →
        (∀ b < i, S.tag b = 9 → (lab u).rank i b ≤ (lab w).rank i b) → T u from
      H _ w rfl hl fun _ _ _ => le_rfl
    intro a
    induction a using WellFoundedLT.induction with
    | ind a iha =>
      rintro u rfl hlu hr
      have h₁ := (hc u).fix i hlu (.inl h)
      refine hT u (ih s₁ hcl (fun k hk => ?_) h₁.1 fun k hk v hv => ?_)
      · cases k with
        | zero => exact i.lt_succ_self
        | succ k => exact (hβ k (by omega)).trans i.lt_succ_self
      · have hv' := step_trans h₁ i.lt_succ_self hv
        cases k with
        | zero =>
          exact iha _ ((hv'.2 i le_rfl h).2 rfl) v rfl hv'.1 fun b hb hbt =>
            ((hv'.2 b hb.le hbt).1 hb).trans (hr b hb hbt)
        | succ k =>
          have hk' := hβ k (by omega)
          refine he k (by omega) v ⟨hv'.1, fun b hb hbt => ?_⟩
          have h₂ := hv'.2 b hb hbt
          exact ⟨fun hy => (h₂.1 hy).trans (hr b (hy.trans hk') hbt),
            fun hy => (h₂.2 hy).trans_le (hr b (hy.trans_lt hk') hbt)⟩
  | nu φ ih =>
    rintro i j d β env w ⟨h, s₁⟩ hcl hβ hl he
    refine ⟨fun u => (lab u).live i ∧ ∀ b < i, S.tag b = 9 →
      (lab u).rank i b ≤ (lab w).rank i b, fun u hu => ?_, hl, fun _ _ _ => le_rfl⟩
    obtain ⟨hlu, hr⟩ := hu
    have h₁ := (hc u).fix i hlu (.inr h)
    refine ih s₁ hcl (fun k hk => ?_) h₁.1 fun k hk v hv => ?_
    · cases k with
      | zero => exact i.lt_succ_self
      | succ k => exact (hβ k (by omega)).trans i.lt_succ_self
    · have hv' := step_trans h₁ i.lt_succ_self hv
      cases k with
      | zero =>
        exact ⟨hv'.1, fun b hb hbt => ((hv'.2 b hb.le hbt).1 hb).trans (hr b hb hbt)⟩
      | succ k =>
        have hk' := hβ k (by omega)
        refine he k (by omega) v ⟨hv'.1, fun b hb hbt => ?_⟩
        have h₂ := hv'.2 b hb hbt
        exact ⟨fun hy => (h₂.1 hy).trans (hr b (hy.trans hk') hbt),
          fun hy => (h₂.2 hy).trans_le (hr b (hy.trans_lt hk') hbt)⟩

end MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal
