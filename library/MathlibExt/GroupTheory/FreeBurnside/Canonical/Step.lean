/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Canonical.InverseTurns
public import MathlibExt.GroupTheory.FreeBurnside.Canonical.Assembly
public import MathlibExt.GroupTheory.FreeBurnside.Canonical.Triangle
import Mathlib.Tactic

/-!
# The induction step from a choice of winner sides

`WinnerRule` lists the facts on the choice `win` of winner sides that Section 6 of Atkarskaya, Rips
and Tent (arXiv:2303.15997v5) needs. Two semicanonical words are related when they have the same
winner form. Since a single turn does not change the winner form, this relation is respected by
multiplication by a letter, and no analysis of sequences of turns is needed.

`WinnerData` collects all that the induction step needs at rank `r`: a choice of winner sides with
the facts of `WinnerRule`, IH 4, and the parts of IH 10–13 that are about the new canonical form.
The other induction hypotheses of rank `r` follow, so winner data in all ranks give the induction
step (`inductionStep_of_winnerData`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal.Data

variable {D : Data} {n r : ℕ}

/- The facts on the choice `win` of winner sides that the induction step uses. -/
structure WinnerRule (D : Data) (n r : ℕ) (κ₀ κ₁ μ : ℚ) (win : Word → Word) : Prop where
  /-- One turn does not change the winner form. -/
  const : ∀ A ∈ D.Scan r μ, ∀ B ∈ D.Scan r μ, D.TurnStep n r τ A B → win A = win B
  /-- The winner form is reached by turns. -/
  path : ∀ A ∈ D.Scan r (κ₀ + 4 * τ), D.TurnRel n r κ₁ A (win A)
  /-- The winner form is `κ₀`-semicanonical. -/
  short : ∀ A ∈ D.Scan r (κ₀ + 4 * τ), win A ∈ D.Scan r κ₀
  /-- The winner form commutes with inversion. -/
  win_inv : ∀ A ∈ D.Scan r (κ₀ + 4 * τ), win (FreeGroup.invRev A) = FreeGroup.invRev (win A)

/- The inequalities between `n` and the constants `κ₀`, `κ₁`, `μ` that the induction step uses. -/
structure WinnerConst (n : ℕ) (κ₀ κ₁ μ : ℚ) : Prop where
  n_le : 584 ≤ n
  low : (n : ℚ) / 2 + 2 * τ + 1 ≤ κ₀
  mid : κ₀ + 4 * τ ≤ κ₁
  high : κ₁ + τ ≤ μ
  top : κ₁ + 4 * τ + 1 ≤ n

variable {κ₀ κ₁ μ : ℚ} {win : Word → Word}

/- Words connected by turns in `Scan r κ₁` have the same winner form. -/
private theorem WinnerRule.const_of_turnRel (W : D.WinnerRule n r κ₀ κ₁ μ win) (hμ : κ₁ ≤ μ)
    {A B : Word} (h : D.TurnRel n r κ₁ A B) : win A = win B := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    exact ih.trans (W.const _ (scan_mono hμ h.2.1) _ (scan_mono hμ h.2.2) h.1)

/- The set of semicanonical words lies in the larger set used for the winner sides. -/
private theorem scan_subset_four : D.Scan r (κ₀ + τ + τ) ⊆ D.Scan r (κ₀ + 4 * τ) :=
  scan_mono (by have : (0 : ℚ) ≤ τ := by positivity
                linarith)

/- The winner form of a winner form is itself. -/
private theorem WinnerRule.idem (W : D.WinnerRule n r κ₀ κ₁ μ win) (hμ : κ₁ ≤ μ) {A : Word}
    (hA : A ∈ D.Scan r (κ₀ + 4 * τ)) : win (win A) = win A :=
  (W.const_of_turnRel hμ (W.path A hA)).symm

/- **The turn system with the relation "same winner form"**. -/
private theorem RootData.turnSystem_of_winner (H : D.RootData n r) (hr : 2 ≤ r)
    (hc : WinnerConst n κ₀ κ₁ μ) (W : D.WinnerRule n r κ₀ κ₁ μ win) :
    D.TurnSystem n r (D.Scan r κ₀) (D.Scan r (κ₀ + τ + τ)) (fun A B => win A = win B) := by
  have hr1 := H.ih (r - 1) (by omega) le_rfl
  have hR := H.roots r (by omega) le_rfl
  have he := equiv_can H.base H.ih hr1
  have hm := can_mem H.base (r - 1) H.ih
  obtain ⟨hn, hlow, hmid, hhigh, htop⟩ := hc
  have hnq : (584 : ℚ) ≤ n := by exact_mod_cast hn
  have hτq : (τ : ℚ) = 15 := by rw [show τ = 15 from rfl]; norm_num
  have hτ0 : (0 : ℚ) ≤ τ := by positivity
  have h0 : (0 : ℚ) ≤ κ₀ := by linarith
  have hμ : κ₁ ≤ μ := by linarith
  have h1 : κ₀ + τ ≤ κ₀ + τ + τ := by linarith
  have hsub : D.Scan r κ₀ ⊆ D.Scan r (κ₀ + τ + τ) := scan_mono (by linarith)
  have hletter := letter_mem_Can H.base (by omega) (r - 1) H.ih
  -- multiplication by a letter along a path of turns
  have hmul : ∀ {A B : Word} (z : Letter), D.TurnRel n r κ₁ A B →
      win (D.can (r - 1) (A ++ [z])) = win (D.can (r - 1) (B ++ [z])) := by
    intro A B z h
    induction h with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨t1, t2, t3⟩ := h
      refine ih.trans ?_
      have hb : ∀ {X : Word}, X ∈ D.Scan r κ₁ → D.can (r - 1) (X ++ [z]) ∈ D.Scan r μ :=
        fun hX => scan_mono hhigh
          ⟨hm _, bounded_can_mul_letter (by omega) hr1 hR.primitive hR.rotate hR.disjoint
            (by linarith) hX (hletter z)⟩
      refine W.const _ (hb t2) _ (hb t3) ?_
      obtain ⟨a, ha, L, u, R, e1, e2, e3, e4, e5⟩ := H.turnStep_mul_letter hn hr
        (q := n - κ₁ - 2 * τ) (by linarith) t2.1 (H.turnStep_measure hr (by linarith) t2 t3 t1) z
      exact ⟨a, ha, L, u, R, e1, e2, e3,
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans e4, e5⟩
  exact
    { subset := fun A hA => hA.1
      small_subset := hsub
      nil_mem := nil_mem_scan H.base H.ih hr h0 (0, true) (hletter _)
      inv_mem := fun A hA => invRev_mem_scan H.base H.ih hr hR hA
      refl := fun A _ => rfl
      symm := fun A _ B _ h => h.symm
      trans := fun A _ B _ C _ h h' => h.trans h'
      inv := fun A hA B hB h => by
        rw [W.win_inv A (scan_subset_four hA), W.win_inv B (scan_subset_four hB), h]
      equiv := fun A hA B hB h =>
        equiv_trans (equiv_of_turnRel (by omega) he (W.path A (scan_subset_four hA)))
          (h ▸ equiv_symm (equiv_of_turnRel (by omega) he (W.path B (scan_subset_four hB))))
      small := fun A hA =>
        ⟨win A, W.short A (scan_subset_four hA), (W.idem hμ (scan_subset_four hA)).symm⟩
      mul_right_mem := fun A hA z =>
        scan_mono h1 ((scan_mul_letter H.base (by omega) H.ih hr hR h0 hA).1 z)
      mul_left_mem := fun A hA y =>
        scan_mono h1 ((scan_mul_letter H.base (by omega) H.ih hr hR h0 hA).2.1 y)
      mul_both_mem := fun A hA y z =>
        (scan_mul_letter H.base (by omega) H.ih hr hR h0 hA).2.2 y z
      prefix_mem := fun A hA p hp => scan_mono h1 (scan_prefix H.base H.ih hr hR h0 hA hp)
      compat := fun A hA B hB h z _ _ =>
        (hmul z (W.path A (scan_subset_four hA))).trans
          (h ▸ (hmul z (W.path B (scan_subset_four hB))).symm)
      relator := by
        refine H.relator hn hr (by linarith) (E := fun A B => win A = win B) (fun A _ => rfl) ?_
        intro a ha
        have hmem : ∀ b ∈ D.Root r, ∀ M ≤ (n + 1) / 2,
            D.can (r - 1) (wpow b M) ∈ D.Scan r μ := by
          intro b hb M hM
          refine ⟨hm _, (H.bounded_can_rank hn hr (κ := ((n : ℚ) + 1) / 2) (by rw [hτq]; linarith)
            (by linarith) hb (List.infix_refl _) ?_).mono (by linarith)⟩
          rw [wpow_length]
          push_cast
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 2 * M ≤ n + 1 := by omega
          have : (2 : ℚ) * M ≤ n + 1 := by exact_mod_cast this
          linarith
        exact W.const _ (hmem a ha _ (by omega)) _ (hmem _ (hR.inv a ha) _ (by omega))
          (H.turnStep_half hn hr ha) }

/- Every word has a semicanonical form, by adding one letter at a time. -/
private theorem RootData.exists_form (H : D.RootData n r) (hr : 2 ≤ r) (hc : WinnerConst n κ₀ κ₁ μ)
    (W : D.WinnerRule n r κ₀ κ₁ μ win) (A : Word) :
    ∃ A' ∈ D.Scan r (κ₀ + τ + τ), D.Equiv n r A A' := by
  have T := H.turnSystem_of_winner hr hc W
  have he := equiv_can H.base H.ih (H.ih (r - 1) (by omega) le_rfl)
  induction A using List.reverseRecOn with
  | nil => exact ⟨[], T.small_subset T.nil_mem, equiv_of_mk_eq rfl⟩
  | append_singleton A z ih =>
    obtain ⟨A', hA', h1⟩ := ih
    obtain ⟨A'', hA'', h2⟩ := T.small A' hA'
    refine ⟨_, T.mul_right_mem A'' hA'' z, ?_⟩
    have h3 : D.Equiv n r A A'' :=
      equiv_trans h1 (T.equiv A' hA' A'' (T.small_subset hA'') h2)
    refine equiv_trans ?_ (equiv_mono (Nat.sub_le r 1) (equiv_symm (he _)))
    unfold Equiv at h3 ⊢
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
    convert h3 using 1
    group

/- The winner system of `Canonical.CanonicalForm`. -/
private theorem RootData.winnerSystem (H : D.RootData n r) (hr : 2 ≤ r) (hc : WinnerConst n κ₀ κ₁ μ)
    (W : D.WinnerRule n r κ₀ κ₁ μ win) :
    D.WinnerSystem n r (D.Scan r (κ₀ + τ + τ)) (fun A B => win A = win B) win where
  form := fun A _ => H.exists_form hr hc W A
  mem := fun A hA => (W.short A (scan_subset_four hA)).1
  coset := fun A hA => equiv_of_turnRel (by omega)
    (equiv_can H.base H.ih (H.ih (r - 1) (by omega) le_rfl)) (W.path A (scan_subset_four hA))
  const := fun _ _ _ _ h => h
  win_inv := fun A hA => W.win_inv A (scan_subset_four hA)

/- **IH 1, 2, 6, 7 and 8 of rank `r`** from the choice of winner sides. -/
private theorem RootData.step_of_winner (H : D.RootData n r) (hr : 2 ≤ r)
    (hc : WinnerConst n κ₀ κ₁ μ) (W : D.WinnerRule n r κ₀ κ₁ μ win) :
    let D' := D.setCan r (D.canForm n r (D.Scan r (κ₀ + τ + τ)) win)
    (∀ A, D'.can r A = D'.can r (D'.can (r - 1) A)) ∧ D'.Can r = D'.can r '' D'.Can (r - 1) ∧
      D'.Can r ⊆ D'.Can (r - 1) ∧ (∀ A ∈ D'.Can r, D'.can r A = A) ∧
      (∀ A, D'.can r (FreeGroup.invRev A) = FreeGroup.invRev (D'.can r A)) ∧
      ∀ A B, D'.Equiv n r A B ↔ D'.can r A = D'.can r B :=
  have hr1 := H.ih (r - 1) (by omega) le_rfl
  (H.winnerSystem hr hc W).step (H.turnSystem_of_winner hr hc W) hr1 (equiv_can H.base H.ih hr1)
    (can_mem H.base (r - 1) H.ih) hr

/- The canonical form of rank `r` of a word is the winner form of any semicanonical word that is
equal to it modulo the relators of ranks at most `r`, also with the larger bound `κ₀ + 4 τ`. -/
private theorem RootData.canForm_eq_win (H : D.RootData n r) (hr : 2 ≤ r)
    (hc : WinnerConst n κ₀ κ₁ μ)
    (W : D.WinnerRule n r κ₀ κ₁ μ win) {A B : Word} (hB : B ∈ D.Scan r (κ₀ + 4 * τ))
    (hAB : D.Equiv n r A B) : D.canForm n r (D.Scan r (κ₀ + τ + τ)) win A = win B := by
  have hr1 := H.ih (r - 1) (by omega) le_rfl
  have he := equiv_can H.base H.ih hr1
  have T := H.turnSystem_of_winner hr hc W
  have hμ : κ₁ ≤ μ := by
    have := hc.high
    have : (0 : ℚ) ≤ τ := by positivity
    linarith
  rw [← W.idem hμ hB]
  refine (H.winnerSystem hr hc W).canForm_eq T hr1 he (can_mem H.base (r - 1) H.ih)
    (T.small_subset (W.short B hB)) ?_
  exact equiv_trans hAB (equiv_of_turnRel (by omega) he (W.path B hB))

/- **IH 9 of rank `r`** from the choice of winner sides. -/
private theorem RootData.nontrivial_of_winner (H : D.RootData n r) (hr : 2 ≤ r)
    (hc : WinnerConst n κ₀ κ₁ μ) (W : D.WinnerRule n r κ₀ κ₁ μ win) :
    let D' := D.setCan r (D.canForm n r (D.Scan r (κ₀ + τ + τ)) win)
    ∀ A ∈ D'.Can r, ∀ u, u <:+: A → u ≠ [] → FreeGroup.mk u ∉ D'.N n r := by
  intro D' A hA u hu hu0 hN
  have hr1 := H.ih (r - 1) (by omega) le_rfl
  have hR := H.roots r (by omega) le_rfl
  have he := equiv_can H.base H.ih hr1
  have hm := can_mem H.base (r - 1) H.ih
  have hτ0 : (0 : ℚ) ≤ τ := by positivity
  have hnq : (584 : ℚ) ≤ n := by exact_mod_cast hc.n_le
  have h0 : (0 : ℚ) ≤ κ₀ := by have := hc.low; linarith
  have hS := H.winnerSystem hr hc W
  -- `A` is a winner form
  have hA' : A ∈ D.Scan r κ₀ := by
    rw [setCan_Can] at hA
    obtain ⟨B, -, rfl⟩ := hA
    exact W.short _ (scan_subset_four (hS.semiForm_spec hm B).1)
  -- the canonical form `X` of rank `r - 1` of `u` is equal to the empty word
  have hX : D.can (r - 1) u ∈ D.Scan r (κ₀ + 4 * τ) :=
    ⟨hm u, bounded_can_infix H.base H.ih hr1 (by omega) hR h0 hA'.1 hu (hA'.2.infix hu)⟩
  have hnil : ([] : Word) ∈ D.Scan r (κ₀ + 4 * τ) :=
    scan_mono (by linarith) (nil_mem_scan H.base H.ih hr h0 (0, true)
      (letter_mem_Can H.base (by have := hc.n_le; omega) (r - 1) H.ih _))
  have huN : D.Equiv n r u [] := by
    unfold Equiv
    rw [← FreeGroup.one_eq_mk, inv_one, mul_one]
    exact hN
  have hwin : win (D.can (r - 1) u) = win [] := by
    rw [← H.canForm_eq_win hr hc W hX (equiv_mono (Nat.sub_le r 1) (equiv_symm (he u))),
      ← H.canForm_eq_win hr hc W hnil huN]
  have hwnil : win [] = [] := H.eq_nil_of_turnRel (by omega) (W.path [] hnil)
  -- so turns lead from the empty word to `X`
  have hback : D.TurnRel n r κ₁ [] (D.can (r - 1) u) := by
    have h1 := W.path _ hX
    rw [hwin, hwnil] at h1
    refine reflTransGen_symm ?_ h1
    rintro B C ⟨h1, h2, h3⟩
    exact ⟨H.turnStep_symm hc.n_le hr (by have := hc.top; linarith) h2 h1, h3, h2⟩
  have hXnil := H.eq_nil_of_turnRel (by omega) hback
  refine hr1.nontrivial A hA'.1 u hu hu0 ?_
  have h2 := he u
  unfold Equiv at h2
  rw [hXnil, ← FreeGroup.one_eq_mk, one_mul] at h2
  simpa using (D.N n (r - 1)).inv_mem h2

end MathlibExt.GroupTheory.FreeBurnside.Internal.Data

/-!
### The induction step from a choice of winner sides

`WinnerData` collects what the induction step of Atkarskaya, Rips and Tent (arXiv:2303.15997v5)
needs at rank `r`: a choice of winner sides with the facts of `WinnerRule`, IH 4, and the parts of
IH 10–13 that are about the new canonical form. The other induction hypotheses of rank `r` follow,
so winner data in all ranks give the induction step (`inductionStep_of_winnerData`).
-/

namespace MathlibExt.GroupTheory.FreeBurnside.Internal.Data

variable {D : Data} {n r : ℕ}

/- The root data of rank `r` from the induction hypotheses of smaller ranks and the definition of
the roots. -/
private theorem rootData_of_spec (hn : 2 ≤ n) (hr : 2 ≤ r) (hb : D.Base)
    (hih : ∀ j, 1 ≤ j → j ≤ r - 1 → D.IH n j) (hspec : ∀ j, 1 ≤ j → j ≤ r → D.RootSpec j)
    (hcan : D.Can 1 = canOne n) : D.RootData n r := by
  have hroots : ∀ k, 1 ≤ k → k ≤ r → D.RootsOK k := by
    intro k hk1 hk2
    rcases Nat.lt_or_ge k r with h | h
    · have := hih k hk1 (by omega)
      exact ⟨this.root_primitive, this.root_rotate, this.root_inv, this.root_disjoint⟩
    · obtain rfl : k = r := by omega
      have hs := hspec k hk1 le_rfl
      exact ⟨root_primitive_of_spec hr hs, root_rotate_of_spec hr hih hs,
        root_inv_of_spec hb hr hih hs, root_disjoint_of_spec hb hr hih hs⟩
  refine ⟨hb, hih, hroots, hspec, fun k hk1 hk2 => ?_, hcan⟩
  exact smallCancellation_of_rootSpec hk1 hn (fun j hj1 hj2 => hspec j hj1 (hj2.trans hk2))
    (fun j hj1 hj2 => (hroots j hj1 (hj2.trans hk2)).primitive)
    (fun j hj1 hj2 => (hroots j hj1 (hj2.trans hk2)).disjoint)
    (fun j hj1 hj2 => (hih j hj1 (by omega)).Can_subset)

/- The data `D` with the canonical form of rank `r` given by the winner sides `win` on the
`(κ₀ + 2 τ)`-semicanonical words. -/
noncomputable def withWinner (D : Data) (n r : ℕ) (κ₀ : ℚ) (win : Word → Word) : Data :=
  D.setCan r (D.canForm n r (D.Scan r (κ₀ + τ + τ)) win)

variable {κ₀ κ₁ μ : ℚ} {win : Word → Word}

/- **The canonical words of rank `r`** are the semicanonical words all of whose present sides
win. -/
theorem RootData.mem_Can_iff (H : D.RootData n r) (hr : 2 ≤ r) (hc : WinnerConst n κ₀ κ₁ μ)
    (W : D.WinnerRule n r κ₀ κ₁ μ win) {A : Word} :
    A ∈ (D.withWinner n r κ₀ win).Can r ↔ A ∈ D.Scan r κ₀ ∧ win A = A := by
  have hS := H.winnerSystem hr hc W
  have hm := can_mem H.base (r - 1) H.ih
  have hτ0 : (0 : ℚ) ≤ τ := by positivity
  have hμ : κ₁ ≤ μ := by have := hc.high; linarith
  rw [withWinner, setCan_Can]
  constructor
  · rintro ⟨B, -, rfl⟩
    have h1 := scan_subset_four (hS.semiForm_spec hm B).1
    exact ⟨W.short _ h1, W.idem hμ h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨A, h1.1, ?_⟩
    rw [H.canForm_eq_win hr hc W (scan_mono (by linarith) h1) (equiv_of_mk_eq rfl), h2]

/- The canonical form of rank `r` of a semicanonical word is its winner form. -/
theorem RootData.can_eq_win (H : D.RootData n r) (hr : 2 ≤ r) (hc : WinnerConst n κ₀ κ₁ μ)
    (W : D.WinnerRule n r κ₀ κ₁ μ win) {A B : Word} (hB : B ∈ D.Scan r (κ₀ + 4 * τ))
    (hAB : D.Equiv n r A B) : (D.withWinner n r κ₀ win).can r A = win B := by
  rw [withWinner, setCan_can]
  exact H.canForm_eq_win hr hc W hB hAB

/- What the induction step needs at rank `r`: a choice `win` of winner sides with the facts of
`WinnerRule`, IH 4, and IH 10–13 for the canonical form that it gives (of IH 10 and IH 12 only the
new side). -/
structure WinnerData (D : Data) (n r : ℕ) (κ₀ κ₁ μ : ℚ) (win : Word → Word) : Prop where
  const : WinnerConst n κ₀ κ₁ μ
  rule : D.WinnerRule n r κ₀ κ₁ μ win
  /-- IH 4: no side changes in a word without long fractional powers of rank `r`. -/
  immediate : ∀ A ∈ D.Can (r - 1), D.Bounded r ((n : ℚ) / 2 - 5 * τ - 2) A → win A = A
  /-- IH 10: the new side of the triangle. -/
  product : (D.withWinner n r κ₀ win).ProductProperty r
  /-- IH 12: the new side of the triangle. -/
  newSide : ∀ A ∈ (D.withWinner n r κ₀ win).Can r, ∀ A₁, A₁ <+: A → ∃ A₁' M₁ M₃,
    D.FreeModRank τ r M₃ ∧ A₁ = A₁' ++ M₁ ∧ (D.withWinner n r κ₀ win).can r A₁ = A₁' ++ M₃
  /-- IH 11. -/
  periodic : ∀ A L₁ R₁ L₂ R₂, Primitive A → (∀ j, 1 ≤ j → j ≤ r → A ∉ D.Root j) →
    L₁ ++ wpow A τ ++ R₁ ∈ (D.withWinner n r κ₀ win).Can r →
    L₂ ++ wpow A τ ++ R₂ ∈ (D.withWinner n r κ₀ win).Can r →
    ∀ M, τ ≤ M → L₁ ++ wpow A M ++ R₂ ∈ (D.withWinner n r κ₀ win).Can r
  /-- IH 13. -/
  power : ∀ A, FreeGroup.mk (wpow A n) ∉ D.N n r → ∃ (K M₀ : ℕ) (W Z B : Word),
    (∀ M, M₀ ≤ M → (D.withWinner n r κ₀ win).can r (wpow A M) = W ++ wpow B (M - K) ++ Z) ∧
      ∃ g, FreeGroup.mk B * (g * FreeGroup.mk A * g⁻¹)⁻¹ ∈ D.N n r

/- If `D.RootData n r` holds with `r ≥ 2`, the constants satisfy `WinnerConst` and `win` satisfies
`WinnerRule`, then `D.withWinner n r κ₀ win` has the simple induction hypotheses of rank `r`. -/
theorem RootData.basic (H : D.RootData n r) (hr : 2 ≤ r) (hc : WinnerConst n κ₀ κ₁ μ)
    (W : D.WinnerRule n r κ₀ κ₁ μ win) : (D.withWinner n r κ₀ win).Basic n r := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H.step_of_winner hr hc W
  have hm := can_mem H.base (r - 1) H.ih
  refine ⟨fun A => ?_, fun A hA => ?_, h4, h5, h6, fun j hj1 hj2 => (H.roots j hj1 hj2).inv⟩
  · change (D.setCan r _).can r A ∈ (D.setCan r _).Can r
    rw [h1, h2, setCan_can_ne D (r := r) (i := r - 1) _ (by omega),
      setCan_Can_ne D (r := r) (i := r - 1) _ (by omega)]
    exact ⟨_, hm A, rfl⟩
  · exact reduced_of_mem_Can H.base (r - 1) H.ih A ((H.mem_Can_iff hr hc W).mp hA).1.1

/- **The induction hypotheses of rank `r`** from what is left. -/
private theorem RootData.IH_of_winnerData (H : D.RootData n r) (hr : 2 ≤ r)
    (W : D.WinnerData n r κ₀ κ₁ μ win) : (D.withWinner n r κ₀ win).IH n r := by
  have hc := W.const
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H.step_of_winner hr hc W.rule
  have hR := H.roots r (by omega) le_rfl
  have hB := H.basic hr hc W.rule
  have hnt := H.nontrivial_of_winner hr hc W.rule
  have hτ0 : (0 : ℚ) ≤ τ := by positivity
  exact
    { can_eq := h1
      Can_eq := h2
      Can_subset := h3
      root_primitive := hR.primitive
      root_rotate := hR.rotate
      root_inv := hR.inv
      root_disjoint := hR.disjoint
      immediate := by
        intro A hA hu
        have hA' : A ∈ D.Can (r - 1) := by
          rwa [withWinner, setCan_Can_ne D _ (by omega)] at hA
        have hbd : D.Bounded r ((n : ℚ) / 2 - 5 * τ - 2) A := bounded_iff.mpr hu
        refine (H.mem_Can_iff hr hc W.rule).mpr ⟨⟨hA', hbd.mono ?_⟩, W.immediate A hA' hbd⟩
        have := hc.low
        linarith
      small_cancellation := H.small r (by omega) le_rfl
      idempotent := h4
      can_inv := h5
      equiv_iff := h6
      nontrivial := hnt
      triangle := hB.triangle_of_product (by omega) W.product
      periodic := W.periodic
      prefix_triangle := hB.prefix_of_newSide (by omega) W.product hnt W.newSide
      power := W.power }

/- If `n ≥ 584` and, for every `r ≥ 2` and all data `D` with `D.RootData n r`, there are constants
`κ₀`, `κ₁`, `μ` and a choice `win` with `D.WinnerData n r κ₀ κ₁ μ win`, then the induction step
`InductionStep n` holds. -/
theorem inductionStep_of_winnerData (hn : 584 ≤ n)
    (h : ∀ (D : Data) (r : ℕ), 2 ≤ r → D.RootData n r →
      ∃ κ₀ κ₁ μ win, D.WinnerData n r κ₀ κ₁ μ win) : InductionStep n := by
  intro D r hr hb hih hspec hcan
  have H := rootData_of_spec (by omega) hr hb hih hspec hcan
  obtain ⟨κ₀, κ₁, μ, win, W⟩ := h D r hr H
  exact ⟨_, H.IH_of_winnerData hr W⟩

end MathlibExt.GroupTheory.FreeBurnside.Internal.Data
