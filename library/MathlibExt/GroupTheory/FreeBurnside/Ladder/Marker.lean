/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Canonical.InverseTurns
public import MathlibExt.GroupTheory.FreeBurnside.Canonical.RankOneInduction
import Mathlib.Tactic

/-!
# Markers of a period

A primitive word `c` that is no root of rank at most `r` has a marker: a factor `T` of a cyclic
shift of `c` that is contained in no side of a canonical triangle of rank `r - 1`, and at most once
per period in a fractional power of a root of rank `r`. So a word that is put together from few
such pieces contains no long power of `c`. The marker is a `τ`-th power of a root of rank `r` or,
in rank two, a `τ`-th power of a letter followed by another letter.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal

/- `W` does not contain `(T g) ^ a T`: it has no `a + 1` markers `T` in a row, each at distance
`|T g|` from the next one. -/
def Few (T g : Word) (a : ℕ) (W : Word) : Prop := ¬ (wpow (T ++ g) a ++ T <:+: W)

variable {T g : Word}

/- A factor of a word with few markers has few markers. -/
theorem Few.infix {a : ℕ} {W W' : Word} (h : Few T g a W) (hW : W' <:+: W) : Few T g a W' :=
  fun hc => h (hc.trans hW)

/- A larger bound for the number of markers. -/
theorem Few.mono {a a' : ℕ} (haa : a ≤ a') {W : Word} (h : Few T g a W) : Few T g a' W := by
  intro hc
  refine h (List.IsInfix.trans ?_ hc)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' haa
  rw [Data.wpow_add, List.append_assoc]
  exact (List.suffix_append _ _).isInfix

/- **Markers of two pieces**: at most one marker lies across the border. -/
theorem Few.append {a b : ℕ} {X Y : Word} (hX : Few T g a X) (hY : Few T g b Y) :
    Few T g (a + b + 1) (X ++ Y) := by
  intro hc
  have e : wpow (T ++ g) (a + b + 1) ++ T =
      wpow (T ++ g) a ++ T ++ (g ++ (wpow (T ++ g) b ++ T)) := by
    rw [show a + b + 1 = a + (1 + b) by omega, Data.wpow_add, Data.wpow_add,
      show wpow (T ++ g) 1 = T ++ g by simp [wpow]]
    simp only [List.append_assoc]
  rw [e] at hc
  rcases List.infix_append_iff.mp hc with h | h | ⟨u₁, u₂, hu, h1, h2⟩
  · exact hX ((List.prefix_append _ _).isInfix.trans h)
  · refine hY (List.IsInfix.trans ?_ h)
    rw [← List.append_assoc (wpow (T ++ g) a ++ T) g]
    exact (List.suffix_append _ _).isInfix
  · rcases le_total (wpow (T ++ g) a ++ T).length u₁.length with hle | hle
    · refine hX (List.IsInfix.trans (List.IsPrefix.isInfix ?_) h1.isInfix)
      exact List.prefix_of_prefix_length_le (l₃ := u₁ ++ u₂) (hu ▸ List.prefix_append _ _)
        (List.prefix_append _ _) hle
    · refine hY (List.IsInfix.trans (List.IsSuffix.isInfix ?_) h2.isInfix)
      refine List.suffix_of_suffix_length_le (l₃ := u₁ ++ u₂) (hu ▸ ?_)
        (List.suffix_append _ _) ?_
      · rw [← List.append_assoc (wpow (T ++ g) a ++ T) g]
        exact List.suffix_append _ _
      · have := congrArg List.length hu
        simp only [List.length_append] at this hle ⊢
        omega

namespace Data

variable {D : Data} {n r i : ℕ}

/- A thin word of rank `i`: it contains no `τ`-th power of a primitive word other than a root of
rank at most `i`, and in rank one it is a power of one letter. The sides of canonical triangles are
thin. -/
def Thin (D : Data) (i : ℕ) (W : Word) : Prop := D.FreeModRank τ i W ∧ (i = 1 → LetterPower W)

private theorem LetterPower.infix {W W' : Word} (h : LetterPower W) (hW : W' <:+: W) :
    LetterPower W' := by
  obtain ⟨k, l, rfl⟩ := h
  exact ⟨W'.length, l, List.eq_replicate_iff.mpr ⟨rfl, fun x hx =>
    List.eq_of_mem_replicate (hW.subset hx)⟩⟩

/- A factor of a thin word is thin. -/
theorem Thin.infix {W W' : Word} (h : D.Thin i W) (hW : W' <:+: W) : D.Thin i W' :=
  ⟨h.1.infix hW, fun hi => (h.2 hi).infix hW⟩

/- The first side of a canonical triangle is thin. -/
theorem CanTriangle.thin_one {D₁ D₂ D₃ : Word} (h : D.CanTriangle n i D₁ D₂ D₃) : D.Thin i D₁ :=
  ⟨h.1, fun hi => (h.2.2.2.2 hi).1⟩

/- The second side of a canonical triangle is thin. -/
theorem CanTriangle.thin_two {D₁ D₂ D₃ : Word} (h : D.CanTriangle n i D₁ D₂ D₃) : D.Thin i D₂ :=
  ⟨h.2.1, fun hi => (h.2.2.2.2 hi).2.1⟩

/- The third side of a canonical triangle is thin. -/
theorem CanTriangle.thin_three {D₁ D₂ D₃ : Word} (h : D.CanTriangle n i D₁ D₂ D₃) :
    D.Thin i D₃ :=
  ⟨h.2.2.1, fun hi => (h.2.2.2.2 hi).2.2⟩

/- A marker `T` of the period `c`, for rank `r`: `T g` is a cyclic shift of `c`, no thin word of
rank `r - 1` contains `T`, and no fractional power of a root of rank `r` contains `T g T`. -/
structure Marker (D : Data) (r : ℕ) (c T g : Word) : Prop where
  rotate : ∃ k, c.rotate k = T ++ g
  thin : ∀ W, D.Thin (r - 1) W → ¬ T <:+: W
  power : ∀ b ∈ D.Root r, ∀ v, IsFracPowOf v b → ¬ (T ++ g ++ T <:+: v)

/- A thin word holds no marker. -/
theorem Marker.few_thin {c : Word} (h : D.Marker r c T g) {W : Word} (hW : D.Thin (r - 1) W) :
    Few T g 0 W := by
  intro hc
  exact h.thin W hW (by simpa [wpow] using hc)

/- A fractional power of a root of rank `r` holds at most one marker. -/
theorem Marker.few_power {c b v : Word} (h : D.Marker r c T g) (hb : b ∈ D.Root r)
    (hv : IsFracPowOf v b) : Few T g 1 v := by
  intro hc
  exact h.power b hb v hv (by simpa [wpow] using hc)

/- **`K + 2` periods of `c` contain `K + 1` copies of a marker of `c` in a row.** -/
theorem Marker.not_few_of_pow {c : Word} (h : D.Marker r c T g) {W : Word} {K : ℕ}
    (hc : wpow c (K + 2) <:+: W) : ¬ Few T g K W := by
  intro hf
  obtain ⟨k, hk⟩ := h.rotate
  refine hf (List.IsInfix.trans ?_ ((wpow_rotate_infix c k (K + 1)).trans hc))
  rw [hk, wpow_add, show wpow (T ++ g) 1 = T ++ g by simp [wpow]]
  exact ⟨[], g, by simp only [List.nil_append, List.append_assoc]⟩

/- **Every period that is no root has a marker.** -/
theorem RootData.exists_marker (H : D.RootData n r) (hr : 2 ≤ r) {c W : Word} (hc : Primitive c)
    (hnot : ∀ j, 1 ≤ j → j ≤ r → c ∉ D.Root j) (hW : W ∈ D.Can (r - 1)) (hcW : wpow c τ <:+: W) :
    ∃ T g, D.Marker r c T g := by
  have hR := H.roots r (by omega) le_rfl
  have hcyc : c ∈ D.Cycl (r - 1) :=
    ⟨hc.1, Or.inr ⟨⟨W, hW, hcW⟩, c, 1, hc, fun j hj1 hj2 => hnot j hj1 (by omega),
      by simp [wpow]⟩⟩
  -- a marker that contains a power `a ^ τ` which roots of rank `r` do not contain
  have key : ∀ {T g : Word} (a : Word), (∃ k, c.rotate k = T ++ g) → wpow a τ <:+: T →
      (∀ b ∈ D.Root r, ¬ CyclContains b (wpow a τ)) →
      (∀ W, D.Thin (r - 1) W → ¬ T <:+: W) → D.Marker r c T g := by
    intro T g a hrot haT hab hthin
    refine ⟨hrot, hthin, fun b hb v hv hTv => ?_⟩
    obtain ⟨k, hk⟩ := hrot
    obtain ⟨k', N, hN⟩ := hv.infix hTv
    have hbk := hR.rotate b hb k'
    have hcp : Primitive (T ++ g) := by rw [← hk]; exact hc.rotate k
    have hne : T ++ g ≠ b.rotate k' := by
      intro he
      obtain ⟨l, hl⟩ : ∃ l, (c.rotate k).rotate l = c := by
        refine ⟨c.length - k % c.length, ?_⟩
        rw [← List.rotate_mod c k, List.rotate_rotate, Nat.add_sub_cancel'
          (Nat.mod_lt _ (List.length_pos_iff.mpr hc.2.1)).le, List.rotate_length]
      refine hnot r (by omega) le_rfl ?_
      rw [← hl, hk, he]
      exact hR.rotate _ hbk l
    have hlt := length_common_prefix_lt hcp (hR.primitive _ hbk) hne (c := T ++ g ++ T) (N := 2)
      ⟨g, by simp [wpow, List.append_assoc]⟩ hN
    have hTb : (wpow a τ).length ≤ b.length := by
      have := haT.length_le
      rw [List.length_append (as := T ++ g), List.length_rotate] at hlt
      omega
    obtain ⟨s, t, hst⟩ := (haT.trans
      ((List.suffix_append (T ++ g) T).isInfix.trans hN.isInfix)).trans (wpow_rotate_infix b k' N)
    exact hab b hb (cyclContains_of_infix_wpow hTb _ s t hst)
  -- a power of a root of rank `r`
  have hroot : ∀ d ∈ D.Root r, CyclContains c (wpow d τ) → ∃ T g, D.Marker r c T g := by
    rintro d hd ⟨k, s, t, hst⟩
    refine ⟨wpow d τ, t ++ s, key d ⟨k + s.length, ?_⟩ (List.infix_refl _) ?_ ?_⟩
    · rw [← List.rotate_rotate, ← hst, List.append_assoc, List.rotate_append_length_eq,
        List.append_assoc]
    · intro b hb
      exact not_cyclContains_of_root (by omega) (H.spec r (by omega) le_rfl) hR.primitive
        hR.disjoint hd hb
    · intro W hW
      exact hW.1 d (hR.primitive d hd) fun j hj1 hj2 hj =>
        Set.disjoint_left.mp (hR.disjoint j (by omega)) hj hd
  rcases Nat.lt_or_ge r 3 with h3 | h3
  · obtain rfl : r = 2 := by omega
    have hs1 := H.spec 1 le_rfl (by omega)
    have hs2 := H.spec 2 (by omega) le_rfl
    rcases root_or_cyclContains_two hs1 hs2 _ c le_rfl hcyc hc with h | ⟨a, ha | ha, hca⟩
    · exact absurd h (not_or.mpr ⟨hnot 1 le_rfl (by omega), hnot 2 (by omega) le_rfl⟩)
    · -- a power of a letter
      rw [hs1.1 rfl] at ha
      obtain ⟨l, rfl⟩ := ha
      obtain ⟨k, s, t, hst⟩ := hca
      rw [wpow_singleton] at hst
      -- the rest of the period starts with a run of the same letter
      obtain ⟨v, i, hv, hvl⟩ := exists_prefix_run l (t ++ s)
      have hrot : c.rotate (k + s.length) = List.replicate i l ++ (List.replicate τ l ++ v) := by
        rw [← List.rotate_rotate, ← hst, List.append_assoc, List.rotate_append_length_eq,
          List.append_assoc, hv, ← List.append_assoc, ← List.append_assoc, ← List.replicate_add,
          ← List.replicate_add, add_comm]
      cases v with
      | nil =>
        exfalso
        have hlen := congrArg List.length hrot
        simp only [List.append_nil, List.length_append, List.length_replicate] at hlen
        refine nonConst_of_primitive (hc.rotate (k + s.length)) ?_ l ?_
        · rintro ⟨l', hl'⟩
          rw [hl'] at hlen
          simp only [τ, List.length_singleton] at hlen
          omega
        · rw [hlen, hrot, List.append_nil, List.replicate_add]
      | cons w v =>
        have hwl : w ≠ l := hvl w (by simp)
        refine ⟨List.replicate τ l ++ [w], v ++ List.replicate i l, key [l] ⟨k + s.length + i, ?_⟩
          ?_ ?_ ?_⟩
        · rw [← List.rotate_rotate, hrot]
          have := List.rotate_append_length_eq (List.replicate i l) (List.replicate τ l ++ w :: v)
          rw [List.length_replicate] at this
          rw [this]; simp
        · rw [wpow_singleton]; exact (List.prefix_append _ _).isInfix
        · intro b hb
          rw [hs2.2.1 rfl] at hb
          exact hb.2.2.2 [l] ⟨(primitive_singleton l).1, Or.inl rfl⟩ (by simp)
        · intro W hW hT
          obtain ⟨m, l', rfl⟩ := hW.2 rfl
          have h1 := List.eq_of_mem_replicate (hT.subset (a := w) (by simp))
          have h2 := List.eq_of_mem_replicate (hT.subset (a := l) (by simp [τ]))
          exact hwl (h1.trans h2.symm)
    · exact hroot a ha hca
  · rcases root_or_cyclContains h3 (H.spec r (by omega) le_rfl) _ c le_rfl hcyc hc with
      ⟨j, hj1, hj2, hj⟩ | ⟨a, ha, hca⟩
    · exact absurd hj (hnot j hj1 hj2)
    · exact hroot a ha hca

/- **Words without long powers from markers**: a factor of a canonical word of rank `r - 1` in
which all markers are few contains no `τ`-th power of a primitive word other than roots. -/
theorem RootData.freeModRank_of_few (H : D.RootData n r) (hr : 2 ≤ r) {M W : Word}
    (hW : W ∈ D.Can (r - 1)) (hM : M <:+: W)
    (h : ∀ c T g, D.Marker r c T g → Few T g 13 M) : D.FreeModRank τ r M := by
  intro c hc hnot hcM
  obtain ⟨T, g, hT⟩ := H.exists_marker hr hc hnot hW (hcM.trans hM)
  exact hT.not_few_of_pow (K := 13) hcM (h c T g hT)

end MathlibExt.GroupTheory.FreeBurnside.Internal.Data
