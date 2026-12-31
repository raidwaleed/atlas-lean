/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Canonical.CanonicalForm
import Mathlib.Tactic

/-!
# Bounded words

A word is `κ`-bounded of rank `r` if its fractional powers of rank `r` have measure at most `κ`
(Atkarskaya, Rips and Tent, arXiv:2303.15997v5, Section 4.8). This file bounds the canonical forms
of rank `r - 1` of products with letters, of prefixes, and of the factors of canonical words, from
the induction hypotheses of ranks at most `r - 1`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal

/- A factor of a power of `a` is a fractional power of a cyclic shift of `a`. -/
theorem exists_rotate_of_infix_wpow {a u : Word} : ∀ {m : ℕ}, u <:+: wpow a m →
    ∃ k, IsFracPowOf u (a.rotate k) := by
  intro m
  induction m with
  | zero =>
    intro h
    have : u = [] := by simpa [wpow] using h
    exact ⟨0, 0, by rw [this]; exact List.nil_prefix⟩
  | succ m ih =>
    rintro ⟨s, t, hst⟩
    have e : wpow a (m + 1) = a ++ wpow a m := by rw [wpow, List.replicate_succ]; rfl
    rcases Nat.lt_or_ge s.length a.length with hlt | hle
    · obtain ⟨a₂, ha₂⟩ : s <+: a := by
        refine List.prefix_of_prefix_length_le (l₃ := wpow a (m + 1)) ?_ ?_ hlt.le
        · exact ⟨u ++ t, by rw [← hst, List.append_assoc]⟩
        · rw [e]; exact List.prefix_append _ _
      refine ⟨s.length, m + 1, ?_⟩
      have hrot : a.rotate s.length = a₂ ++ s := by rw [← ha₂, List.rotate_append_length_eq]
      have hpow : ∀ k, a₂ ++ wpow (s ++ a₂) k ++ s = wpow (a₂ ++ s) (k + 1) := by
        intro k
        induction k with
        | zero => simp [wpow]
        | succ k ihk =>
          rw [show wpow (a₂ ++ s) (k + 1 + 1) = (a₂ ++ s) ++ wpow (a₂ ++ s) (k + 1) by
            rw [wpow, List.replicate_succ]; rfl, ← ihk,
            show wpow (s ++ a₂) (k + 1) = (s ++ a₂) ++ wpow (s ++ a₂) k by
              rw [wpow, List.replicate_succ]; rfl]
          simp only [List.append_assoc]
      rw [hrot, ← hpow m, ha₂]
      have h2 : u ++ t = a₂ ++ wpow a m := by
        refine List.append_cancel_left (as := s) ?_
        rw [← List.append_assoc, hst, e, ← ha₂]
        simp only [List.append_assoc]
      exact (List.prefix_append u t).trans (h2 ▸ List.prefix_append _ _)
    · obtain ⟨s', hs'⟩ : a <+: s := by
        refine List.prefix_of_prefix_length_le (l₃ := wpow a (m + 1)) ?_ ?_ hle
        · rw [e]; exact List.prefix_append _ _
        · exact ⟨u ++ t, by rw [← hst, List.append_assoc]⟩
      refine ih ⟨s', t, List.append_cancel_left (as := a) ?_⟩
      rw [← e, ← hst, ← hs']
      simp only [List.append_assoc]

/- A beginning of a fractional power is one of the same word. -/
theorem IsFracPowOf.prefix {u v a : Word} (h : IsFracPowOf u a) (hv : v <+: u) :
    IsFracPowOf v a := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, hv.trans hN⟩

/- A factor of a fractional power of `a` is a fractional power of a rotation of `a`. -/
theorem IsFracPowOf.infix {u v a : Word} (h : IsFracPowOf u a) (hv : v <:+: u) :
    ∃ k, IsFracPowOf v (a.rotate k) := by
  obtain ⟨N, hN⟩ := h
  exact exists_rotate_of_infix_wpow (hv.trans hN.isInfix)

/- The formal inverse of a fractional power is one of a rotation of the inverse. -/
theorem IsFracPowOf.invRev {u a : Word} (h : IsFracPowOf u a) :
    ∃ k, IsFracPowOf (FreeGroup.invRev u) ((FreeGroup.invRev a).rotate k) := by
  obtain ⟨N, t, ht⟩ := h
  refine exists_rotate_of_infix_wpow (m := N) ⟨FreeGroup.invRev t, [], ?_⟩
  rw [← Data.invRev_wpow, ← ht, FreeGroup.invRev_append, List.append_nil]

namespace Data

variable {D : Data} {n r i : ℕ}

/- `A` is `κ`-bounded of rank `r`: a factor of `A` that is a fractional power of a root `a` of rank
`r` has length at most `κ |a|`. -/
def Bounded (D : Data) (r : ℕ) (κ : ℚ) (A : Word) : Prop :=
  ∀ a ∈ D.Root r, ∀ u, u <:+: A → IsFracPowOf u a → (u.length : ℚ) ≤ κ * a.length

/- The `κ`-semicanonical words of rank `r`. -/
def Scan (D : Data) (r : ℕ) (κ : ℚ) : Set Word := {A | A ∈ D.Can (r - 1) ∧ D.Bounded r κ A}

/- A word is `κ`-bounded if and only if no factor of it is a fractional power above `κ`. -/
theorem bounded_iff {κ : ℚ} {A : Word} :
    D.Bounded r κ A ↔ ∀ u, u <:+: A → ¬ D.FracPowAbove r κ u := by
  constructor
  · rintro h u hu ⟨a, ha, hua, hlt⟩
    exact absurd (h a ha u hu hua) (not_le.mpr hlt)
  · intro h a ha u hu hua
    by_contra hlt
    exact h u hu ⟨a, ha, hua, not_le.mp hlt⟩

/- A `κ`-bounded word is bounded for each larger constant. -/
theorem Bounded.mono {κ κ' : ℚ} (hκ : κ ≤ κ') {A : Word} (h : D.Bounded r κ A) :
    D.Bounded r κ' A :=
  fun a ha u hu hua => (h a ha u hu hua).trans (mul_le_mul_of_nonneg_right hκ (by positivity))

/- A factor of a `κ`-bounded word is `κ`-bounded. -/
theorem Bounded.infix {κ : ℚ} {A B : Word} (h : D.Bounded r κ A) (hB : B <:+: A) :
    D.Bounded r κ B :=
  fun a ha u hu hua => h a ha u (hu.trans hB) hua

/- Bounds add up under concatenation. -/
theorem Bounded.append (hrot : ∀ a ∈ D.Root r, ∀ k, a.rotate k ∈ D.Root r) {κ κ' : ℚ}
    (h0 : 0 ≤ κ) (h0' : 0 ≤ κ') {A B : Word} (hA : D.Bounded r κ A) (hB : D.Bounded r κ' B) :
    D.Bounded r (κ + κ') (A ++ B) := by
  intro a ha u hu hua
  rcases List.infix_append_iff.mp hu with h | h | ⟨u₁, u₂, rfl, h1, h2⟩
  · exact hA.mono (le_add_of_nonneg_right h0') a ha u h hua
  · exact hB.mono (le_add_of_nonneg_left h0) a ha u h hua
  · have e1 := hA a ha u₁ h1.isInfix (hua.prefix (List.prefix_append _ _))
    obtain ⟨k, hk⟩ := hua.infix (List.suffix_append u₁ u₂).isInfix
    have e2 := hB _ (hrot a ha k) u₂ h2.isInfix hk
    rw [List.length_rotate] at e2
    rw [List.length_append]
    push_cast
    linarith

private theorem Bounded.invRev (hrot : ∀ a ∈ D.Root r, ∀ k, a.rotate k ∈ D.Root r)
    (hinv : ∀ a ∈ D.Root r, FreeGroup.invRev a ∈ D.Root r) {κ : ℚ} {A : Word}
    (h : D.Bounded r κ A) : D.Bounded r κ (FreeGroup.invRev A) := by
  intro a ha u ⟨s, t, hst⟩ hua
  obtain ⟨k, hk⟩ := hua.invRev
  have h1 : FreeGroup.invRev u <:+: A := by
    refine ⟨FreeGroup.invRev t, FreeGroup.invRev s, ?_⟩
    have h2 := congrArg FreeGroup.invRev hst
    rw [FreeGroup.invRev_invRev] at h2
    rw [← h2]
    simp only [FreeGroup.invRev_append, List.append_assoc]
  have := h _ (hrot _ (hinv a ha) k) (FreeGroup.invRev u) h1 hk
  simpa [FreeGroup.invRev_length, List.length_rotate] using this

/- A word without `τ`-th powers of primitive words that are no roots of rank `≤ i`, followed by at
most one letter, is `τ`-bounded of every rank `r > i`. -/
theorem bounded_of_freeModRank (hi : i < r) (hprim : ∀ a ∈ D.Root r, Primitive a)
    (hdisj : ∀ j < r, Disjoint (D.Root j) (D.Root r)) {W s : Word}
    (hW : D.FreeModRank τ i W) (hs : s.length ≤ 1) : D.Bounded r τ (W ++ s) := by
  have key : ∀ a ∈ D.Root r, ∀ u, u <:+: W → IsFracPowOf u a → u.length < τ * a.length := by
    rintro a ha u hu ⟨N, hN⟩
    by_contra hle
    push Not at hle
    have ha0 : 0 < a.length := List.length_pos_iff.mpr (hprim a ha).2.1
    have hτN : τ ≤ N := by
      by_contra hc
      push Not at hc
      have h1 := hN.length_le
      rw [wpow_length] at h1
      have : N * a.length < τ * a.length := Nat.mul_lt_mul_of_pos_right hc ha0
      omega
    refine hW a (hprim a ha) (fun j hj1 hj2 hj => ?_) (List.IsInfix.trans ?_ hu)
    · exact Set.disjoint_left.mp (hdisj j (by omega)) hj ha
    · exact (List.prefix_of_prefix_length_le (wpow_prefix a hτN) hN
        (by rw [wpow_length]; exact hle)).isInfix
  intro a ha u hu hua
  have h3 : u.length ≤ τ * a.length := by
    have ha0 : 0 < τ * a.length :=
      Nat.mul_pos (by simp [τ]) (List.length_pos_iff.mpr (hprim a ha).2.1)
    rcases List.infix_append_iff.mp hu with h | h | ⟨u₁, u₂, rfl, h1, h2⟩
    · exact (key a ha u h hua).le
    · have := h.length_le
      omega
    · have e1 := key a ha u₁ h1.isInfix (hua.prefix (List.prefix_append _ _))
      have e2 := h2.length_le
      rw [List.length_append]
      omega
  exact_mod_cast h3

/- The canonical form of rank `i` of a product `A s` with at most one letter `s`: it is a prefix of
`A` followed by a side of a canonical triangle and at most one letter. -/
theorem exists_can_mul_letter (h : D.IH n i) {A : Word} (hA : A ∈ D.Can i) {z : Letter}
    (hz : [z] ∈ D.Can i) : ∃ A' W s, A' <+: A ∧ D.FreeModRank τ i W ∧ s.length ≤ 1 ∧
      D.can i (A ++ [z]) = A' ++ (W ++ s) := by
  obtain ⟨A', B', X, D₁, D₂, D₃, htri, hA', hB', -, hcan⟩ := h.triangle A hA [z] hz
  refine ⟨A', D₃, B', ⟨D₁ ++ X, by rw [hA', List.append_assoc]⟩, htri.2.2.1, ?_, ?_⟩
  · have := congrArg List.length hB'
    simp only [List.length_append, List.length_singleton] at this
    omega
  · rw [hcan, List.append_assoc]

/- **Multiplication by a letter raises the bound by at most `τ`** (Remark 6.10 (ii) of the
source). -/
theorem bounded_can_mul_letter (hr : 1 ≤ r) (h : D.IH n (r - 1))
    (hprim : ∀ a ∈ D.Root r, Primitive a)
    (hrot : ∀ a ∈ D.Root r, ∀ k, a.rotate k ∈ D.Root r)
    (hdisj : ∀ j < r, Disjoint (D.Root j) (D.Root r)) {κ : ℚ} (h0 : 0 ≤ κ) {A : Word}
    (hA : A ∈ D.Scan r κ) {z : Letter} (hz : [z] ∈ D.Can (r - 1)) :
    D.Bounded r (κ + τ) (D.can (r - 1) (A ++ [z])) := by
  obtain ⟨A', W, s, hA', hW, hs, hcan⟩ := exists_can_mul_letter h hA.1 hz
  rw [hcan]
  exact (hA.2.infix hA'.isInfix).append hrot h0 (by positivity)
    (bounded_of_freeModRank (by omega) hprim hdisj hW hs)

/- **The canonical form of a prefix raises the bound by at most `τ`** (Remark 6.10 (i) of the
source). -/
private theorem bounded_can_prefix (hr : 1 ≤ r) (h : D.IH n (r - 1))
    (hprim : ∀ a ∈ D.Root r, Primitive a) (hrot : ∀ a ∈ D.Root r, ∀ k, a.rotate k ∈ D.Root r)
    (hdisj : ∀ j < r, Disjoint (D.Root j) (D.Root r)) {κ : ℚ} (h0 : 0 ≤ κ) {A : Word}
    (hA : A ∈ D.Scan r κ) {p : Word} (hp : p <+: A) :
    D.Bounded r (κ + τ) (D.can (r - 1) p) := by
  obtain ⟨A₁', D₁, D₃, htri, hp', hcan⟩ := h.prefix_triangle A hA.1 p hp
  rw [hcan]
  have h1 := bounded_of_freeModRank (by omega) hprim hdisj (s := []) htri.2.2.1 (by simp)
  rw [List.append_nil] at h1
  exact (hA.2.infix ((show A₁' <+: p from ⟨D₁, hp'.symm⟩).trans hp).isInfix).append hrot h0
    (by positivity) h1

/- What the bounds need from the roots of rank `r`: they are primitive, closed under cyclic shifts
and inverses, and no roots of smaller rank (IH 3 of rank `r`). -/
structure RootsOK (D : Data) (r : ℕ) : Prop where
  primitive : ∀ a ∈ D.Root r, Primitive a
  rotate : ∀ a ∈ D.Root r, ∀ k, a.rotate k ∈ D.Root r
  inv : ∀ a ∈ D.Root r, FreeGroup.invRev a ∈ D.Root r
  disjoint : ∀ j < r, Disjoint (D.Root j) (D.Root r)

/- Single letters are canonical words of every rank. -/
theorem letter_mem_Can (hb : D.Base) (hn : 156 ≤ n) :
    ∀ i, (∀ j, 1 ≤ j → j ≤ i → D.IH n j) → ∀ z : Letter, [z] ∈ D.Can i := by
  intro i
  induction i with
  | zero => intro _ z; rw [hb.Can_zero]; exact FreeGroup.IsReduced.singleton
  | succ i ih =>
    intro hih z
    have h := hih (i + 1) (by omega) le_rfl
    refine h.immediate _ (ih (fun j hj1 hj2 => hih j hj1 (by omega)) z) ?_
    rintro u hu ⟨a, ha, -, hlt⟩
    have h1 : 1 ≤ a.length := List.length_pos_iff.mpr (h.root_primitive a ha).2.1
    have h2 : (u.length : ℚ) ≤ 1 := by exact_mod_cast hu.length_le
    have h3 : (1 : ℚ) ≤ (n : ℚ) / 2 - 5 * τ - 2 := by
      have : (156 : ℚ) ≤ n := by exact_mod_cast hn
      simp only [τ]; push_cast; linarith
    have h4 : (1 : ℚ) ≤ a.length := by exact_mod_cast h1
    nlinarith

/- **Multiplication by a letter on each side.** With `κ' = κ + τ` for one side and `κ + 2 τ` for
both. -/
theorem scan_mul_letter (hb : D.Base) (hn : 156 ≤ n) (hih : ∀ j, 1 ≤ j → j ≤ r - 1 → D.IH n j)
    (hr : 2 ≤ r) (hR : D.RootsOK r) {κ : ℚ} (h0 : 0 ≤ κ) {A : Word} (hA : A ∈ D.Scan r κ) :
    (∀ z : Letter, D.can (r - 1) (A ++ [z]) ∈ D.Scan r (κ + τ)) ∧
      (∀ y : Letter, D.can (r - 1) ([y] ++ A) ∈ D.Scan r (κ + τ)) ∧
      ∀ y z : Letter, D.can (r - 1) ([y] ++ A ++ [z]) ∈ D.Scan r (κ + τ + τ) := by
  have h := hih (r - 1) (by omega) le_rfl
  have hz := letter_mem_Can hb hn (r - 1) hih
  have hm := can_mem hb (r - 1) hih
  have hright : ∀ {κ : ℚ}, 0 ≤ κ → ∀ {A : Word}, A ∈ D.Scan r κ → ∀ z : Letter,
      D.can (r - 1) (A ++ [z]) ∈ D.Scan r (κ + τ) := fun {κ} h0 {A} hA z =>
    ⟨hm _, bounded_can_mul_letter (by omega) h hR.primitive hR.rotate hR.disjoint h0 hA (hz z)⟩
  have hleft : ∀ y : Letter, D.can (r - 1) ([y] ++ A) ∈ D.Scan r (κ + τ) := by
    intro y
    have hA' : FreeGroup.invRev A ∈ D.Scan r κ :=
      ⟨invRev_mem_Can hb hih h hA.1, hA.2.invRev hR.rotate hR.inv⟩
    have h1 := hright h0 hA' (invLetter y)
    have h2 : D.can (r - 1) ([y] ++ A) =
        FreeGroup.invRev (D.can (r - 1) (FreeGroup.invRev A ++ [invLetter y])) := by
      rw [← h.can_inv]
      rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev]
      simp [FreeGroup.invRev, invLetter]
    exact ⟨hm _, h2 ▸ h1.2.invRev hR.rotate hR.inv⟩
  refine ⟨hright h0 hA, hleft, fun y z => ?_⟩
  have h1 := hright (by positivity) (hleft y) z
  rwa [can_can_append h (equiv_can hb hih h)] at h1

/- The canonical forms of the prefixes of a semicanonical word. -/
theorem scan_prefix (hb : D.Base) (hih : ∀ j, 1 ≤ j → j ≤ r - 1 → D.IH n j) (hr : 2 ≤ r)
    (hR : D.RootsOK r) {κ : ℚ} (h0 : 0 ≤ κ) {A p : Word} (hA : A ∈ D.Scan r κ) (hp : p <+: A) :
    D.can (r - 1) p ∈ D.Scan r (κ + τ) :=
  ⟨can_mem hb (r - 1) hih p, bounded_can_prefix (by omega) (hih (r - 1) (by omega) le_rfl)
    hR.primitive hR.rotate hR.disjoint h0 hA hp⟩

/- The sets `Scan r κ` grow with `κ`. -/
theorem scan_mono {κ κ' : ℚ} (hκ : κ ≤ κ') : D.Scan r κ ⊆ D.Scan r κ' :=
  fun _ hA => ⟨hA.1, hA.2.mono hκ⟩

/- `Scan r κ` is closed under formal inverses. -/
theorem invRev_mem_scan (hb : D.Base) (hih : ∀ j, 1 ≤ j → j ≤ r - 1 → D.IH n j) (hr : 2 ≤ r)
    (hR : D.RootsOK r) {κ : ℚ} {A : Word} (hA : A ∈ D.Scan r κ) :
    FreeGroup.invRev A ∈ D.Scan r κ :=
  ⟨invRev_mem_Can hb hih (hih (r - 1) (by omega) le_rfl) hA.1, hA.2.invRev hR.rotate hR.inv⟩

/- The empty word lies in `Scan r κ`. -/
theorem nil_mem_scan (hb : D.Base) (hih : ∀ j, 1 ≤ j → j ≤ r - 1 → D.IH n j) (hr : 2 ≤ r)
    {κ : ℚ} (h0 : 0 ≤ κ) (z : Letter) (hz : [z] ∈ D.Can (r - 1)) : [] ∈ D.Scan r κ := by
  have h := hih (r - 1) (by omega) le_rfl
  refine ⟨?_, fun a _ u hu _ => ?_⟩
  · obtain ⟨A₁', D₁, D₃, htri, hsplit, hcan⟩ := h.prefix_triangle _ hz [] List.nil_prefix
    have : D.can (r - 1) [] ∈ D.Can (r - 1) := can_mem hb (r - 1) hih []
    have h1 : D.can (r - 1) [] = [] := by
      by_contra hne
      refine h.nontrivial _ this _ List.infix_rfl hne ?_
      have := equiv_can hb hih h []
      unfold Equiv at this
      rwa [← FreeGroup.one_eq_mk, inv_one, mul_one] at this
    rwa [h1] at this
  · have : u = [] := by simpa using hu
    rw [this]
    simp only [List.length_nil, Nat.cast_zero]
    positivity

/- A word without `τ`-th powers of primitive words that are no roots of rank `≤ i` is `τ`-bounded
of every rank `r > i`. -/
theorem RootsOK.bounded (hR : D.RootsOK r) (hi : i < r) {W : Word} (hW : D.FreeModRank τ i W) :
    D.Bounded r τ W := by
  have := bounded_of_freeModRank hi hR.primitive hR.disjoint (s := []) hW (by simp)
  rwa [List.append_nil] at this

/- The cancellation in a canonical triangle is at least any common part. -/
theorem length_le_of_triangle {A B A' B' X D₁ D₂ P Q Q' : Word} (hA : A = A' ++ D₁ ++ X)
    (hB : B = FreeGroup.invRev X ++ D₂ ++ B')
    (hred : FreeGroup.reduce (A ++ B) = A' ++ D₁ ++ D₂ ++ B')
    (hP : A = Q ++ FreeGroup.invRev P) (hP' : B = P ++ Q') : P.length ≤ X.length := by
  have h1 : FreeGroup.reduce (A ++ B) = FreeGroup.reduce (Q ++ Q') := by
    refine FreeGroup.reduce.sound (?_ : FreeGroup.mk (A ++ B) = FreeGroup.mk (Q ++ Q'))
    rw [hP, hP']
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  have h2 : (A' ++ D₁ ++ D₂ ++ B').length ≤ (Q ++ Q').length := by
    rw [← hred, h1]
    exact (FreeGroup.reduce.red (L := Q ++ Q')).length_le
  have h3 := congrArg List.length hA
  have h4 := congrArg List.length hB
  have h5 := congrArg List.length hP
  have h6 := congrArg List.length hP'
  simp only [List.length_append, FreeGroup.invRev_length] at h2 h3 h4 h5 h6
  omega

/- **The canonical form of a factor.** If `v` is a factor of a canonical word of rank `i` and is
`κ`-bounded of rank `r > i`, then its canonical form of rank `i` is `(κ + 4 τ)`-bounded of rank
`r`. -/
theorem bounded_can_infix (hb : D.Base) (hih : ∀ j, 1 ≤ j → j ≤ i → D.IH n j) (h : D.IH n i)
    (hi : i < r) (hR : D.RootsOK r) {κ : ℚ} (h0 : 0 ≤ κ) {W v : Word} (hW : W ∈ D.Can i)
    (hv : v <:+: W) (hκ : D.Bounded r κ v) : D.Bounded r (κ + 4 * τ) (D.can i v) := by
  obtain ⟨L, R, hLR⟩ := hv
  have hτ : (0 : ℚ) ≤ τ := by positivity
  have hrot := hR.rotate
  obtain ⟨P, D₁, D₃, htri, hP, hcanP⟩ := h.prefix_triangle W hW (L ++ v) ⟨R, hLR⟩
  obtain ⟨P₂, E₁, E₃, htri', hP₂, hcanP₂⟩ :=
    h.prefix_triangle W hW L ⟨v ++ R, by rw [← List.append_assoc]; exact hLR⟩
  have hmem1 := can_mem hb i hih (L ++ v)
  have hmem2 := invRev_mem_Can hb hih h (can_mem hb i hih L)
  rw [hcanP] at hmem1
  rw [hcanP₂] at hmem2
  obtain ⟨A', B', X, T₁, T₂, T₃, hT, hA, hB, hred, hcan⟩ := h.triangle _ hmem2 _ hmem1
  -- the canonical form of `v` is the product of those of `L⁻¹` and `L v`
  have hval : D.can i v = A' ++ T₃ ++ B' := by
    rw [← hcan, ← hcanP, ← hcanP₂, ← h.can_inv, can_append_can hb hih h]
    refine can_congr h ?_
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  have bE₃ := (hR.bounded hi htri'.2.2.1).invRev hrot hR.inv
  have bE₁ := hR.bounded hi htri'.1
  have bD₁ := hR.bounded hi htri.1
  have bD₃ := hR.bounded hi htri.2.2.1
  have bT₃ := hR.bounded hi hT.2.2.1
  rw [FreeGroup.invRev_append] at hA
  rw [hval]
  have hA'X : A' ++ T₁ ++ X = FreeGroup.invRev E₃ ++ FreeGroup.invRev P₂ := hA.symm
  have hB'X : FreeGroup.invRev X ++ T₂ ++ B' = P ++ D₃ := hB.symm
  have hcomp : P₂ <+: P ∨ P <+: P₂ := by
    have h1 : P₂ <+: L ++ v := ⟨E₁ ++ v, by rw [← List.append_assoc, ← hP₂]⟩
    have h2 : P <+: L ++ v := ⟨D₁, hP.symm⟩
    exact List.prefix_or_prefix_of_prefix h1 h2
  rcases hcomp with ⟨Y, rfl⟩ | ⟨Y, rfl⟩
  · have hX : P₂.length ≤ X.length :=
      length_le_of_triangle hA hB (by rw [← FreeGroup.invRev_append]; exact hred)
        (Q := FreeGroup.invRev E₃) (P := P₂) (Q' := Y ++ D₃) rfl (by rw [List.append_assoc])
    have hA' : A' <+: FreeGroup.invRev E₃ := by
      refine List.prefix_of_prefix_length_le (l₃ := A' ++ T₁ ++ X)
        ⟨T₁ ++ X, by rw [List.append_assoc]⟩ (hA'X ▸ List.prefix_append _ _) ?_
      have := congrArg List.length hA'X
      simp only [List.length_append, FreeGroup.invRev_length] at this ⊢
      omega
    have hB' : B' <:+ Y ++ D₃ := by
      refine List.suffix_of_suffix_length_le (l₃ := FreeGroup.invRev X ++ T₂ ++ B')
        (List.suffix_append _ _) ?_ ?_
      · rw [hB'X, List.append_assoc]; exact List.suffix_append _ _
      · have := congrArg List.length hB'X
        simp only [List.length_append, FreeGroup.invRev_length] at this ⊢
        omega
    have hY : Y <+: E₁ ++ v := by
      refine (List.prefix_append_right_inj P₂).mp ?_
      rw [← List.append_assoc, ← hP₂]
      exact ⟨D₁, hP.symm⟩
    have b1 := ((bE₃.infix hA'.isInfix).append hrot hτ hτ bT₃).append hrot (by positivity)
      (by positivity) ((((bE₁.append hrot hτ h0 hκ).infix hY.isInfix).append hrot (by positivity) hτ
        bD₃).infix hB'.isInfix)
    exact b1.mono (by linarith)
  · have hX : P.length ≤ X.length :=
      length_le_of_triangle hA hB (by rw [← FreeGroup.invRev_append]; exact hred)
        (Q := FreeGroup.invRev E₃ ++ FreeGroup.invRev Y) (P := P) (Q' := D₃)
        (by rw [FreeGroup.invRev_append, List.append_assoc]) rfl
    have hA' : A' <+: FreeGroup.invRev E₃ ++ FreeGroup.invRev Y := by
      refine List.prefix_of_prefix_length_le (l₃ := A' ++ T₁ ++ X)
        ⟨T₁ ++ X, by rw [List.append_assoc]⟩ ?_ ?_
      · rw [hA'X, FreeGroup.invRev_append, ← List.append_assoc]; exact List.prefix_append _ _
      · have := congrArg List.length hA'X
        simp only [List.length_append, FreeGroup.invRev_length] at this ⊢
        omega
    have hB' : B' <:+ D₃ := by
      refine List.suffix_of_suffix_length_le (l₃ := FreeGroup.invRev X ++ T₂ ++ B')
        (List.suffix_append _ _) (hB'X ▸ List.suffix_append _ _) ?_
      have := congrArg List.length hB'X
      simp only [List.length_append, FreeGroup.invRev_length] at this ⊢
      omega
    have hY : Y <+: D₁ := by
      refine (List.prefix_append_right_inj P).mp ?_
      rw [← hP, hP₂]
      exact ⟨E₁ ++ v, by simp only [List.append_assoc]⟩
    have b1 := (((bE₃.append hrot hτ hτ ((bD₁.infix hY.isInfix).invRev hrot hR.inv)).infix
      hA'.isInfix).append hrot (by positivity) hτ bT₃).append hrot (by positivity) hτ
        (bD₃.infix hB'.isInfix)
    exact b1.mono (by linarith)

end Data

end MathlibExt.GroupTheory.FreeBurnside.Internal
