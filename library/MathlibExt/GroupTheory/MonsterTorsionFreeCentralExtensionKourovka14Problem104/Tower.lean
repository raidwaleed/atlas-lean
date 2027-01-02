/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104.Slots
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Group

/-!
# A three-level tower for an element whose square is nontrivial

Choose a cylinder with three disjoint successive images, counting the cylinder itself.
The residual patch avoids these images and their first predecessor. It still meets its
own translate. No disjointness of the predecessor and the last level is required.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PrefixPerm

local notation "Sym" => Equiv.Perm ℕ
local notation "R" => Set.range

variable {a p q : Sym} {U B J : Set ℕ} {s : ℕ → ℕ ↪ ℕ} {g : ℕ → Sym}

/-- The base `U`, middle level `B`, and residual patch `J` for `a`. The three levels
are `U`, `B`, and `a B`. The four translates of `B` together with `J` cover the space. -/
structure Tower (a : Sym) (U B J : Set ℕ) : Prop where
  middle : a '' U = B
  ub : Disjoint U B
  uc : Disjoint U (a '' B)
  ju : Disjoint J U
  jb : Disjoint J B
  jc : Disjoint J (a '' B)
  forward : ∀ x ∈ J, a x ∉ U
  patch : Patch J
  overlap : ∃ x ∈ J, a x ∈ J
  cover : ∀ x, x ∈ J ∨ a (a x) ∈ B ∨ a x ∈ B ∨ x ∈ B ∨ a⁻¹ x ∈ B

private theorem shrink {x : ℕ} (h : Patch U) (hx : x ∈ U) :
    ∃ u, x ∈ R (put u) ∧ R (put u) ⊆ U := by
  obtain ⟨n, hn⟩ := h
  have atDepth (m y : ℕ) : ∃ w : List Bool, w.length = m ∧ y ∈ R (put w) := by
    induction m generalizing y with
    | zero => exact ⟨[], rfl, y, rfl⟩
    | succ m ih =>
      cases y using Nat.bitCasesOn
      rename_i b z
      obtain ⟨u, hu, t, rfl⟩ := ih z
      exact ⟨b :: u, by simp [hu], t, rfl⟩
  obtain ⟨u, hu, h⟩ := atDepth n x
  exact ⟨u, h, (hn u hu.ge).resolve_right fun hn ↦ hn h hx⟩

private theorem avoid {x : ℕ} {S : Set ℕ} (hs : S.Finite) (hx : x ∉ S) :
    ∃ W, Patch W ∧ x ∈ W ∧ Disjoint W S := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨_, patch_put [], ⟨x, rfl⟩, Set.disjoint_empty _⟩
  | @insert y S _ _ ih =>
    obtain ⟨W, hw, h, d⟩ := ih fun he ↦ hx (.inr he)
    obtain ⟨u, hu, hv⟩ := separate x y (fun he ↦ hx (.inl he))
    refine ⟨_, hw.inter (patch_put u), ⟨h, hu⟩, Set.disjoint_left.mpr ?_⟩
    rintro z hz (rfl | hz')
    · exact hv hz.2
    exact Set.disjoint_left.mp d hz.1 hz'

private theorem middle_disjoint (h : Tower a U B J) : Disjoint B (a '' B) := by
  have hd := (Set.disjoint_image_iff a.injective).mpr h.ub
  rw [h.middle] at hd
  exact hd

/-- A prefix group element with nonidentity square has a tower with cylindrical base. -/
theorem tower (ha : a ∈ groupV) (hne : a * a ≠ 1) :
    ∃ u J, Tower a (R (put u)) (a '' R (put u)) J := by
  have moved : ∃ x, a (a x) ≠ x := by
    by_contra! hn
    exact hne (Equiv.Perm.ext hn)
  obtain ⟨x, hx⟩ := moved
  have nx : x ≠ a x := fun e ↦ hx (by rw [← e, ← e])
  obtain ⟨v, hv, hv'⟩ := separate x (a x) nx
  obtain ⟨w, hw, hw'⟩ := separate x (a (a x)) (Ne.symm hx)
  obtain ⟨y, hy⟩ :=
    (show ({x, a x, a (a x), a⁻¹ x, a⁻¹ (a⁻¹ x)} : Set ℕ).Finite by simp).exists_notMem
  let S : Set ℕ := {y, a y, a (a y), a⁻¹ y, a⁻¹ (a⁻¹ y)}
  have out : x ∉ S := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
    rintro (e | e | e | e | e)
    · exact hy.1 e.symm
    · exact hy.2.2.2.1 (Equiv.Perm.inv_eq_iff_eq.mpr e).symm
    · exact hy.2.2.2.2 (Equiv.Perm.inv_eq_iff_eq.mpr (Equiv.Perm.inv_eq_iff_eq.mpr e)).symm
    · exact hy.2.1 (Equiv.Perm.inv_eq_iff_eq.mp e.symm)
    · exact hy.2.2.1 (Equiv.Perm.inv_eq_iff_eq.mp (Equiv.Perm.inv_eq_iff_eq.mp e.symm))
  obtain ⟨W, pw, xw, wd⟩ := avoid (show S.Finite by simp [S]) out
  have ta := table_of_mem ha
  have pr := (patch_put v).inter ((patch_put w).inter
    (((patch_put v).compl.preimage ta).inter
      ((((patch_put w).compl.preimage ta).preimage ta).inter pw)))
  obtain ⟨u, _, hu⟩ := shrink pr (x := x) ⟨hv, hw, hv', hw', xw⟩
  let A := R (put u)
  let B := a '' A
  let J := (A ∪ (B ∪ ((a '' B) ∪ (a ⁻¹' A))))ᶜ
  have ub : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨z, hz, rfl⟩
    exact (hu hz).2.2.1 (hu h).1
  have uc : Disjoint A (a '' B) := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact (hu hz).2.2.2.1 (hu h).2.1
  have pj : Patch J :=
    ((patch_put u).union (((patch_put u).image ha).union
      ((((patch_put u).image ha).image ha).union ((patch_put u).preimage ta)))).compl
  have miss {z : ℕ} (hz : z ∈ S) : z ∉ A :=
    fun h ↦ Set.disjoint_left.mp wd (hu h).2.2.2.2 hz
  have good (z : ℕ) (h₀ : z ∈ S) (h₁ : a⁻¹ z ∈ S) (h₂ : a⁻¹ (a⁻¹ z) ∈ S) (h₃ : a z ∈ S) :
      z ∈ J := by
    rintro (e | e | e | e)
    · exact miss h₀ e
    · exact miss h₁ (Set.mem_image_equiv.mp e)
    · exact miss h₂ (Set.mem_image_equiv.mp (Set.mem_image_equiv.mp e))
    · exact miss h₃ e
  refine ⟨u, J, rfl, ub, uc, Set.disjoint_left.mpr (fun _ h e ↦ h (.inl e)),
    Set.disjoint_left.mpr (fun _ h e ↦ h (.inr (.inl e))),
    Set.disjoint_left.mpr (fun _ h e ↦ h (.inr (.inr (.inl e)))),
    fun _ h e ↦ h (.inr (.inr (.inr e))), pj, ⟨y, ?_, ?_⟩, ?_⟩
  · apply good <;> simp [S]
  · apply good <;> simp [S]
  intro z
  by_cases hz : z ∈ J
  · exact .inl hz
  have h : z ∈ A ∪ (B ∪ ((a '' B) ∪ (a ⁻¹' A))) := not_not.mp hz
  rcases h with e | e | e | e
  · exact .inr (.inr (.inl ⟨z, e, rfl⟩))
  · exact .inr (.inr (.inr (.inl e)))
  · exact .inr (.inr (.inr (.inr (Set.mem_image_equiv.mp e))))
  · exact .inr (.inl ⟨a z, e, rfl⟩)

/-- In a tower with `a '' U = B`, if `p` fixes every point outside `U`, then `a * p * a⁻¹`
fixes every point outside `B`. -/
theorem Tower.conj_idle (t : Tower a U B J) (idle : ∀ x ∉ U, p x = x)
    (x : ℕ) (hx : x ∉ B) : (a * p * a⁻¹) x = x := by
  have hn : a⁻¹ x ∉ U := fun h ↦ hx (t.middle ▸ Set.mem_image_equiv.mpr h)
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, idle _ hn]
  simp

private theorem outside_action (row : Row s 1506 B)
    (enc : Encoding s B J g q) (x : ℕ) (hx : x ∈ B ∨ x ∈ J) :
    q x ∈ B ∨ q x ∈ J := by
  rcases hx with hx | hx
  · obtain ⟨i, hi, y, rfl⟩ := row.cover _ hx
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · rcases enc.last y with eq | h
      · rw [eq]; exact .inl hx
      exact .inr h
    by_cases h : i = 0
    · subst i; rw [enc.first]; exact .inl (row.sub _ (by decide) (Set.mem_range_self _))
    by_cases k : i = 5
    · subst i; rw [enc.fifth]; exact .inl (row.sub _ (by decide) (Set.mem_range_self _))
    rw [enc.act i lt h k]
    exact .inl (row.sub _ hi (Set.mem_range_self _))
  exact .inl (row.sub _ le_rfl (enc.enter _ hx))

/-- Let `p` fix the complement of the tower base and let its conjugate by `a` cyclically
shift the 1507 middle slots with coordinates unchanged. For an encoding `q` of 225 involutive
permutations on that row and the residual patch, the commutator of `p q` with `a` satisfies
the tour equations with exterior involution `a q a⁻¹`. It acts by `p` on the base and agrees
with `q` on the middle level after precomposition with the conjugate shift. -/
theorem Tower.orbits (t : Tower a U B J) (row : Row s 1506 B)
    (idle : ∀ x ∉ U, p x = x) (up : ∀ i < 1506, ∀ x, (a * p * a⁻¹) (s i x) = s (i + 1) x)
    (wrap : ∀ x, (a * p * a⁻¹) (s 1506 x) = s 0 x)
    (inv : ∀ i < 225, Function.Involutive (g i)) (enc : Encoding s B J g q) :
    let c := p * q * a * (p * q)⁻¹ * a⁻¹
    Tour g (fun i ↦ s i) c q (a * q * a⁻¹) (U ∪ B)ᶜ J ∧
      (∀ x ∈ U, c x = p x) ∧ ∀ x ∈ B, (c * (a * p * a⁻¹)) x = q x := by
  let c := p * q * a * (p * q)⁻¹ * a⁻¹
  let r := a * q * a⁻¹
  let b := a * p * a⁻¹
  have twice : Function.Involutive r := by
    intro x
    simp [r, enc.back _]
  have fixed (x : ℕ) (hx : x ∈ U ∪ B) : r x = x := by
    have h₁ : a⁻¹ x ∉ B := by
      intro h
      have hc : x ∈ a '' B := Set.mem_image_equiv.mpr h
      exact hx.elim (fun hu ↦ Set.disjoint_left.mp t.uc hu hc)
        (fun hb ↦ Set.disjoint_left.mp (middle_disjoint t) hb hc)
    have h₂ : a⁻¹ x ∉ J := by
      intro h
      rcases hx with hu | hb
      · exact t.forward _ h (by simpa using hu)
      exact Set.disjoint_left.mp t.ju h
        (Set.mem_image_equiv.mp (show x ∈ a '' U by rw [t.middle]; exact hb))
    unfold r
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, enc.idle _ h₁ h₂]
    simp
  have stable : Set.MapsTo r (U ∪ B)ᶜ (U ∪ B)ᶜ := by
    intro x hx h
    exact hx ((r.injective (fixed _ h)) ▸ h)
  have qe : q⁻¹ = q := inv_eq_of_mul_eq_one_right (Equiv.Perm.ext enc.back)
  have formula : c = p * q * r * b⁻¹ := by
    unfold c r b
    rw [mul_inv_rev, qe]
    group
  have post (x : ℕ) (hx : x ∈ B) : (c * b) x = q x := by
    have out : q x ∉ U :=
      (outside_action row enc x (.inl hx)).elim (fun h ↦ Set.disjoint_left.mp t.ub.symm h)
        (fun h ↦ Set.disjoint_left.mp t.ju h)
    rw [formula, inv_mul_cancel_right, Equiv.Perm.mul_apply, fixed x (.inr hx),
      Equiv.Perm.mul_apply, idle _ out]
  have run (x : ℕ) (hx : x ∉ B) : c x = p (q (r x)) := by
    have e : b⁻¹ x = x := Equiv.Perm.inv_eq_iff_eq.mpr (t.conj_idle idle x hx).symm
    rw [formula, Equiv.Perm.mul_apply, e, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  have move (x : ℕ) (hx : x ∈ B) : c (b x) = q x := post x hx
  refine ⟨⟨inv, ?_, ?_, enc.first, enc.fifth, enc.act, enc.last, enc.back, enc.enter,
    fun y hy ↦ enc.idle y (fun hb ↦ hy (.inr hb)), ?_, ?_, stable, twice, ?_⟩, ?_, post⟩
  · intro i hi x
    exact (congrArg c (up i hi x).symm).trans (move _ (row.sub i hi.le (Set.mem_range_self x)))
  · intro x
    exact (congrArg c (wrap x).symm).trans (move _ (row.sub _ le_rfl (Set.mem_range_self x)))
  · intro x hx h
    exact h.elim (Set.disjoint_left.mp t.ju hx) (Set.disjoint_left.mp t.jb hx)
  · intro y hy
    have hn : a⁻¹ y ∉ B := fun hb ↦ Set.disjoint_left.mp t.jc hy (Set.mem_image_equiv.mpr hb)
    by_cases h : a⁻¹ y ∈ J
    · right
      exact Set.disjoint_left.mp t.jc.symm
        ⟨_, row.sub _ le_rfl (enc.enter _ h), rfl⟩
    left
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, enc.idle _ hn h]
    simp
  · intro y hy
    have hs := stable hy
    have nb : r y ∉ B := fun hb ↦ hs (.inr hb)
    have out : q (r y) ∉ U := by
      by_cases h : r y ∈ J
      · exact Set.disjoint_left.mp t.ub.symm (row.sub _ le_rfl (enc.enter _ h))
      rw [enc.idle _ nb h]
      exact fun hu ↦ hs (.inl hu)
    rw [run _ (fun hb ↦ hy (.inr hb)), idle _ out]
  · intro x hx
    have hn := Set.disjoint_left.mp t.ub hx
    rw [run x hn, fixed x (.inl hx), enc.idle _ hn (Set.disjoint_left.mp t.ju.symm hx)]

end MathlibExt.GroupTheory.PrefixPerm
