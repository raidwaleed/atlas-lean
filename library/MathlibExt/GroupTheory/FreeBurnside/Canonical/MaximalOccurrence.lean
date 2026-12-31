/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Canonical.TurnRelation
import Mathlib.Tactic

/-!
# Maximal occurrences and the turn of a relator

Every occurrence of a fractional power of rank `r` extends to a maximal one, and the root of a long
one is unique (Corollary 4.18 of Atkarskaya, Rips and Tent, arXiv:2303.15997v5).
With this, the canonical forms of the two halves of a relator of rank `r` differ by one turn.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal

private theorem rotate_add_length (a : Word) (k : ℕ) : a.rotate (a.length + k) = a.rotate k := by
  rw [← List.rotate_rotate, List.rotate_length]

/- A power with one more period, added in front. -/
theorem wpow_succ' (a : Word) (m : ℕ) : wpow a (m + 1) = a ++ wpow a m := by
  rw [wpow, List.replicate_succ]; rfl

/- A prefix `s` of a power of `b` conjugates `b` to its cyclic shift by `|s|`. -/
theorem mk_mul_of_prefix_wpow {b : Word} : ∀ {N : ℕ} {s : Word}, s <+: wpow b N →
    FreeGroup.mk b * FreeGroup.mk s = FreeGroup.mk s * FreeGroup.mk (b.rotate s.length) := by
  intro N
  induction N with
  | zero =>
    intro s h
    have : s = [] := by simpa [wpow] using h
    subst this
    simp [← FreeGroup.one_eq_mk]
  | succ N ih =>
    intro s h
    rw [wpow_succ'] at h
    rcases le_total s.length b.length with hle | hle
    · obtain ⟨b₂, hb₂⟩ := List.prefix_of_prefix_length_le h (List.prefix_append _ _) hle
      rw [← hb₂, List.rotate_append_length_eq, FreeGroup.mul_mk, FreeGroup.mul_mk]
      simp only [List.append_assoc]
    · obtain ⟨s', rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append _ _) h hle
      have h' : s' <+: wpow b N := (List.prefix_append_right_inj b).mp h
      rw [List.length_append, rotate_add_length, ← FreeGroup.mul_mk, mul_assoc, ← ih h']

/- The part `u` of a power of `a` after a prefix `s` is a fractional power of the cyclic shift of
`a` by `|s|`. -/
theorem isFracPowOf_rotate_of_prefix {a : Word} : ∀ {m : ℕ} {s u : Word}, s ++ u <+: wpow a m →
    IsFracPowOf u (a.rotate s.length) := by
  intro m
  induction m with
  | zero =>
    intro s u h
    have : s ++ u = [] := by simpa [wpow] using h
    exact ⟨0, by rw [(List.append_eq_nil_iff.mp this).2]; exact List.nil_prefix⟩
  | succ m ih =>
    intro s u h
    have h0 := h
    rw [wpow_succ'] at h
    rcases le_total s.length a.length with hle | hle
    · obtain ⟨a₂, ha₂⟩ := List.prefix_of_prefix_length_le ((List.prefix_append s u).trans h)
        (List.prefix_append _ _) hle
      have hpow : ∀ k, a₂ ++ wpow (s ++ a₂) k ++ s = wpow (a₂ ++ s) (k + 1) := by
        intro k
        induction k with
        | zero => simp [wpow]
        | succ k ihk =>
          rw [wpow_succ' (a₂ ++ s), ← ihk, wpow_succ' (s ++ a₂)]
          simp only [List.append_assoc]
      refine ⟨m + 1, ?_⟩
      rw [← ha₂, List.rotate_append_length_eq, ← hpow m, ha₂]
      rw [← ha₂, List.append_assoc] at h
      have h1 := (List.prefix_append_right_inj s).mp h
      rw [ha₂] at h1
      exact h1.trans (List.prefix_append _ _)
    · obtain ⟨s', rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append _ _)
        ((List.prefix_append s u).trans h) hle
      rw [List.length_append, rotate_add_length]
      rw [List.append_assoc] at h
      exact ih ((List.prefix_append_right_inj a).mp h)

namespace Data

variable {D : Data} {n r : ℕ}

/- The root of a long fractional power is unique: two roots of rank `r` with a common fractional
power of length at least `(τ + 1) |a|` are equal. -/
theorem root_unique (hr : 1 ≤ r) (hn : τ + 1 ≤ n) (hsc : D.SmallCancellation n r) {a b w : Word}
    (ha : a ∈ D.Root r) (hb : b ∈ D.Root r) (hwa : IsFracPowOf w a) (hwb : IsFracPowOf w b)
    (hlen : (τ + 1) * a.length ≤ w.length) : a = b := by
  by_contra hne
  rcases le_total a.length b.length with h | h
  · have := (hsc r hr le_rfl a ha b hb hne (w.take ((τ + 1) * a.length))
      (IsFracPowOf.take hwa hlen (Nat.mul_le_mul_right _ hn))
      (IsFracPowOf.take hwb hlen (Nat.mul_le_mul hn h))).2 rfl h
    rw [List.length_take, lt_min_iff] at this
    omega
  · have h2 : (τ + 1) * b.length ≤ w.length := (Nat.mul_le_mul_left _ h).trans hlen
    have := (hsc r hr le_rfl b hb a ha (Ne.symm hne) (w.take ((τ + 1) * b.length))
      (IsFracPowOf.take hwb h2 (Nat.mul_le_mul_right _ hn))
      (IsFracPowOf.take hwa h2 (Nat.mul_le_mul hn h))).2 rfl h
    rw [List.length_take, lt_min_iff] at this
    omega

/- **Maximal prolongation.** Every occurrence of a fractional power of rank `r` is contained in a
maximal one. -/
theorem exists_maxOcc : ∀ (m : ℕ) (L w R : Word), L.length + R.length ≤ m →
    (∃ b ∈ D.Root r, IsFracPowOf w b) → ∃ L₁ L₂ R₂ R₁, L = L₁ ++ L₂ ∧ R = R₂ ++ R₁ ∧
      D.MaxOcc r L₁ (L₂ ++ w ++ R₂) R₁ := by
  intro m
  induction m with
  | zero =>
    intro L w R hm hw
    obtain rfl : L = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : R = [] := List.length_eq_zero_iff.mp (by omega)
    refine ⟨[], [], [], [], rfl, rfl, by simpa using hw, ?_⟩
    rintro L₁ L₂ R₁ R₂ h1 h2 h3
    simp only [List.nil_eq, List.append_eq_nil_iff] at h1 h2
    exact absurd h3 (by simp [h1.2, h2.1])
  | succ m ih =>
    intro L w R hm hw
    by_cases hmax : D.MaxOcc r L w R
    · exact ⟨L, [], [], R, by simp, by simp, by simpa using hmax⟩
    · have : ∃ L₁ L₂ R₁ R₂ : Word, L = L₁ ++ L₂ ∧ R = R₂ ++ R₁ ∧ (L₂ ≠ [] ∨ R₂ ≠ []) ∧
          ∃ b ∈ D.Root r, IsFracPowOf (L₂ ++ w ++ R₂) b := by
        by_contra hcon
        push Not at hcon
        refine hmax ⟨hw, fun L₁ L₂ R₁ R₂ h1 h2 h3 ⟨b, hb, h4⟩ => ?_⟩
        exact hcon L₁ L₂ R₁ R₂ h1 h2 h3 b hb h4
      obtain ⟨L₁, L₂, R₁, R₂, rfl, rfl, h3, hb⟩ := this
      have hlt : L₁.length + R₁.length ≤ m := by
        have : 1 ≤ L₂.length + R₂.length := by
          rcases h3 with h | h
          · have := List.length_pos_iff.mpr h; omega
          · have := List.length_pos_iff.mpr h; omega
        simp only [List.length_append] at hm
        omega
      obtain ⟨M₁, M₂, S₂, S₁, rfl, rfl, hM⟩ := ih L₁ (L₂ ++ w ++ R₂) R₁ hlt hb
      refine ⟨M₁, M₂ ++ L₂, R₂ ++ S₂, S₁, by simp, by simp, ?_⟩
      simpa only [List.append_assoc] using hM

/- **The turn of a relator.** For a root `a` of rank `r ≥ 2`, the canonical form of rank `r - 1` of
`a ^ (n / 2)` is turned into that of `a ^ (n / 2 - n)`. -/
theorem RootData.turnStep_half (H : D.RootData n r) (hn : 584 ≤ n) (hr : 2 ≤ r) {a : Word}
    (ha : a ∈ D.Root r) : D.TurnStep n r τ (D.can (r - 1) (wpow a (n / 2)))
      (D.can (r - 1) (wpow (FreeGroup.invRev a) (n - n / 2))) := by
  have hτ : τ = 15 := rfl
  have hr1 := H.ih (r - 1) (by omega) le_rfl
  have hR := H.roots r (by omega) le_rfl
  have hr' : r - 1 + 1 = r := by omega
  have hsc := H.small r (by omega) le_rfl
  have hnot : ∀ j, 1 ≤ j → j ≤ r - 1 → a ∉ D.Root j := fun j hj1 hj2 hj =>
    Set.disjoint_left.mp (hR.disjoint j (by omega)) hj ha
  set K := n / 2 with hK
  obtain ⟨W, hW, L, R, hLR⟩ := exists_mem_Can_wpow (i := r - 1) (by omega) hr1 (hr' ▸ hR)
    (hr' ▸ H.spec r (by omega) le_rfl) (a := a) (by rw [hr']; exact ha) K
  have hsplit : wpow a K = wpow a τ ++ [] ++ wpow a (K - τ) := by
    rw [List.append_nil, ← wpow_add, Nat.add_sub_cancel' (by omega)]
  obtain ⟨X, Y, hcan, hX, hY⟩ := exists_can_middle_wpow H.base H.ih hr1 (L := L) (A := []) (R := R)
    (N₁ := τ) (N₂ := K - τ) le_rfl (by omega) (hR.primitive a ha) hnot (by
      have : L ++ wpow a τ ++ [] ++ wpow a (K - τ) ++ R = L ++ wpow a K ++ R := by
        rw [hsplit]; simp only [List.append_assoc]
      rw [this, hLR]; exact hW)
  rw [← hsplit, Nat.sub_self, List.append_nil, show wpow a 0 = [] from rfl, List.append_nil] at hcan
  set w := wpow a (K - τ - τ) with hw
  have hwa : IsFracPowOf w a := ⟨_, List.prefix_refl _⟩
  obtain ⟨L₁, L₂, R₂, R₁, rfl, rfl, hmax⟩ := exists_maxOcc _ Y w X le_rfl ⟨a, ha, hwa⟩
  obtain ⟨b, hb, hub⟩ := hmax.1
  have hub' := hub
  obtain ⟨N, hN⟩ := hub
  have hpre : L₂ ++ w <+: wpow b N := (List.prefix_append _ R₂).trans hN
  have hab : a = b.rotate L₂.length :=
    root_unique (by omega) (by omega) hsc ha (hR.rotate b hb _) hwa
      (isFracPowOf_rotate_of_prefix hpre) (by
        rw [hw, wpow_length]; exact Nat.mul_le_mul_right _ (by omega))
  have hlab : b.length = a.length := by rw [hab, List.length_rotate]
  refine ⟨b, hb, L₁, L₂ ++ w ++ R₂, R₁, ?_, hmax, hub', ?_, ?_⟩
  · rw [hcan]; simp only [List.append_assoc]
  · have h1 : τ * b.length ≤ (L₂ ++ w ++ R₂).length := by
      have : τ * a.length ≤ (K - τ - τ) * a.length := Nat.mul_le_mul_right _ (by omega)
      simp only [List.length_append, hw, wpow_length, hlab]
      omega
    exact_mod_cast h1
  · refine (hr1.equiv_iff _ _).mp ?_
    have hc : FreeGroup.mk (complement n b (L₂ ++ w ++ R₂)) =
        (FreeGroup.mk b ^ n)⁻¹ * FreeGroup.mk (L₂ ++ w ++ R₂) := by
      rw [complement, wmul, ← mk_wpow, FreeGroup.inv_mk, FreeGroup.mul_mk]
      exact FreeGroup.reduce.self
    have hconj : FreeGroup.mk b ^ n * FreeGroup.mk L₂ = FreeGroup.mk L₂ * FreeGroup.mk a ^ n := by
      have h1 := mk_mul_of_prefix_wpow ((List.prefix_append L₂ w).trans hpre)
      rw [← hab] at h1
      have : SemiconjBy (FreeGroup.mk L₂) (FreeGroup.mk a) (FreeGroup.mk b) := h1.symm
      exact (this.pow_right n).symm
    have hconj' : (FreeGroup.mk b ^ n)⁻¹ * FreeGroup.mk L₂ =
        FreeGroup.mk L₂ * (FreeGroup.mk a ^ n)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hconj, mul_inv_cancel_right]
    unfold Equiv at hX hY ⊢
    rw [mk_wpow] at hX hY
    have e1 : FreeGroup.mk (L₁ ++ complement n b (L₂ ++ w ++ R₂) ++ R₁) =
        FreeGroup.mk (L₁ ++ L₂) * (FreeGroup.mk a ^ n)⁻¹ * FreeGroup.mk a ^ (K - τ - τ) *
          FreeGroup.mk (R₂ ++ R₁) := by
      rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hc]
      simp only [← FreeGroup.mul_mk, hw, mk_wpow]
      calc _ = FreeGroup.mk L₁ * ((FreeGroup.mk b ^ n)⁻¹ * FreeGroup.mk L₂) *
            FreeGroup.mk a ^ (K - τ - τ) * FreeGroup.mk R₂ * FreeGroup.mk R₁ := by group
        _ = _ := by rw [hconj']; group
    have e2 : FreeGroup.mk (wpow (FreeGroup.invRev a) (n - K)) =
        FreeGroup.mk a ^ τ * (FreeGroup.mk a ^ n)⁻¹ * FreeGroup.mk a ^ (K - τ - τ) *
          FreeGroup.mk a ^ τ := by
      rw [mk_wpow, ← FreeGroup.inv_mk]
      have h1 : n = (n - K) + ((K - τ - τ) + τ + τ) := by omega
      have h2 : FreeGroup.mk a ^ n = FreeGroup.mk a ^ (n - K) *
          (FreeGroup.mk a ^ (K - τ - τ) * FreeGroup.mk a ^ τ * FreeGroup.mk a ^ τ) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← h1]
      rw [h2]
      group
    obtain ⟨P, hP⟩ : ∃ P, P = (FreeGroup.mk a ^ n)⁻¹ * FreeGroup.mk a ^ (K - τ - τ) := ⟨_, rfl⟩
    rw [mul_assoc (FreeGroup.mk (L₁ ++ L₂)), ← hP] at e1
    rw [mul_assoc (FreeGroup.mk a ^ τ), ← hP] at e2
    rw [e1, e2]
    have h5 := (N_normal (n := n) (D := D) (r - 1)).conj_mem _ hX (FreeGroup.mk (L₁ ++ L₂) * P)
    have h6 := (D.N n (r - 1)).inv_mem ((D.N n (r - 1)).mul_mem h5 hY)
    convert h6 using 1
    group

end Data

end MathlibExt.GroupTheory.FreeBurnside.Internal
