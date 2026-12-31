/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Ladder.Local
public import MathlibExt.GroupTheory.FreeBurnside.Ladder.Seam
import Mathlib.Tactic

/-!
# The sites of words with a common prefix (ladders with the local cut rule)

Two maximal occurrences with a long common part are equal (`maxOcc_unique`). So the ladders with the
local cut rule of two words with a common prefix have the same first sites (`IsCut.same_site`) and
the same first blocks.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal.Data

variable {D : Data} {n r : ℕ}

/- One half of `maxOcc_unique`: the occurrence that starts later does not exist. -/
private theorem MaxOcc.eq_nil_of_common (hr : 1 ≤ r) (hn : τ + 1 ≤ n)
    (hsc : D.SmallCancellation n r)
    (hR : D.RootsOK r) {L x p u' z R' b b' : Word} (hb : b ∈ D.Root r) (hb' : b' ∈ D.Root r)
    (hu : IsFracPowOf (x ++ p) b) (hu' : IsFracPowOf u' b') (hmax : D.MaxOcc r (L ++ x) u' R')
    (hp : u' = p ++ z ∨ p = u' ++ z) (hlen : (τ + 1) * b'.length ≤ p.length)
    (hlen' : (τ + 1) * b'.length ≤ u'.length) : x = [] := by
  by_contra hx
  have hb0 := (hR.primitive b hb).2.1
  rcases hp with rfl | rfl
  · -- `x p` and `p z` join
    obtain ⟨k, hk⟩ := hu.infix (List.suffix_append x p).isInfix
    obtain ⟨j, hj⟩ := eq_rotate_of_common hr hn hsc hR hb hb' (v₁ := p) (k₁ := 0) (k₂ := k)
      (by rw [List.rotate_zero]; exact hu'.prefix (List.prefix_append _ _)) hk (Or.inr hlen)
    have hbl : b.length ≤ p.length := by
      have h1 : b'.length = b.length := by rw [hj, List.length_rotate]
      have h2 : 1 * b'.length ≤ (τ + 1) * b'.length := Nat.mul_le_mul_right _ (by omega)
      omega
    have h1 := join_frac hb0 hbl (x := x) (w := z) (k := 0) (k' := j)
      (by rw [List.rotate_zero]; exact hu) (by rw [← hj]; exact hu')
    rw [List.append_assoc] at h1
    exact hx (hmax.eq_nil_left hR hb ⟨L, rfl⟩ h1)
  · refine hx (hmax.eq_nil_left hR (k := 0) hb ⟨L, rfl⟩ ?_)
    rw [List.rotate_zero]
    exact hu.prefix ⟨z, by rw [List.append_assoc]⟩

/- `maxOcc_unique` for a common part that is long for both roots. -/
private theorem maxOcc_unique_aux (hr : 1 ≤ r) (hn : τ + 1 ≤ n) (hsc : D.SmallCancellation n r)
    (hR : D.RootsOK r) {L u R L' u' R' b b' : Word} (hW : L ++ u ++ R = L' ++ u' ++ R')
    (hb : b ∈ D.Root r) (hb' : b' ∈ D.Root r) (hu : IsFracPowOf u b) (hu' : IsFracPowOf u' b')
    (hmax : D.MaxOcc r L u R) (hmax' : D.MaxOcc r L' u' R')
    (h1 : max L.length L'.length + (τ + 1) * b.length ≤
      min (L.length + u.length) (L'.length + u'.length))
    (h2 : max L.length L'.length + (τ + 1) * b'.length ≤
      min (L.length + u.length) (L'.length + u'.length)) : L = L' ∧ u = u' := by
  have key : ∀ {L u R L' u' R' b b' : Word}, L ++ u ++ R = L' ++ u' ++ R' → b ∈ D.Root r →
      b' ∈ D.Root r → IsFracPowOf u b → IsFracPowOf u' b' → D.MaxOcc r L u R →
      D.MaxOcc r L' u' R' → L.length ≤ L'.length →
      L'.length + (τ + 1) * b'.length ≤ L.length + u.length →
      (τ + 1) * b'.length ≤ u'.length → L = L' ∧ u = u' := by
    intro L u R L' u' R' b b' hW hb hb' hu hu' hmax hmax' hle h1 h2
    obtain ⟨x, rfl⟩ : L <+: L' := by
      refine List.prefix_of_prefix_length_le (l₃ := L ++ u ++ R) ?_ ?_ hle
      · rw [List.append_assoc]; exact List.prefix_append _ _
      · rw [hW, List.append_assoc]; exact List.prefix_append _ _
    have hW' : u ++ R = x ++ (u' ++ R') := by
      refine List.append_cancel_left (as := L) ?_
      simpa only [List.append_assoc] using hW
    rw [List.length_append] at h1
    obtain ⟨m, rfl⟩ : x <+: u := by
      refine List.prefix_of_prefix_length_le (l₃ := u ++ R) (hW' ▸ List.prefix_append _ _)
        (List.prefix_append _ _) (by omega)
    have hm : m ++ R = u' ++ R' := by
      refine List.append_cancel_left (as := x) ?_
      simpa only [List.append_assoc] using hW'
    rw [List.length_append] at h1
    have hcomp : (∃ z, u' = m ++ z) ∨ ∃ z, m = u' ++ z := by
      rcases le_total m.length u'.length with h | h
      · left
        obtain ⟨z, hz⟩ := List.prefix_of_prefix_length_le (l₃ := m ++ R) (List.prefix_append _ _)
          (hm ▸ List.prefix_append _ _) h
        exact ⟨z, hz.symm⟩
      · right
        obtain ⟨z, hz⟩ := List.prefix_of_prefix_length_le (l₃ := m ++ R)
          (hm ▸ List.prefix_append _ _) (List.prefix_append _ _) h
        exact ⟨z, hz.symm⟩
    obtain rfl : x = [] := by
      rcases hcomp with ⟨z, hz⟩ | ⟨z, hz⟩
      · exact hmax'.eq_nil_of_common hr hn hsc hR hb hb' hu hu' (Or.inl hz) (by omega) h2
      · exact hmax'.eq_nil_of_common hr hn hsc hR hb hb' hu hu' (Or.inr hz) (by omega) h2
    simp only [List.nil_append, List.append_nil] at *
    refine ⟨trivial, ?_⟩
    rcases hcomp with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · have hz : z <+: R := ⟨R', by
        refine List.append_cancel_left (as := m) ?_
        rw [← List.append_assoc]; exact hm.symm⟩
      rw [hmax.eq_nil_right hR (k := 0) hb' hz (by rwa [List.rotate_zero]), List.append_nil]
    · have hz : z <+: R' := ⟨R, by
        refine List.append_cancel_left (as := u') ?_
        rw [← List.append_assoc]; exact hm⟩
      rw [hmax'.eq_nil_right hR (k := 0) hb hz (by rwa [List.rotate_zero]), List.append_nil]
  rcases le_total L.length L'.length with h | h
  · rw [max_eq_right h] at h1 h2
    exact key hW hb hb' hu hu' hmax hmax' h (h2.trans (min_le_left _ _))
      (by have := h2.trans (min_le_right _ _); omega)
  · rw [max_eq_left h] at h1 h2
    obtain ⟨e1, e2⟩ := key hW.symm hb' hb hu' hu hmax' hmax h (h1.trans (min_le_right _ _))
      (by have := h1.trans (min_le_left _ _); omega)
    exact ⟨e1.symm, e2.symm⟩

/- The part of `L u R` from position `M` on of length `m` lies in `u`. -/
theorem drop_take_infix {L u R : Word} {M m : ℕ} (h1 : L.length ≤ M)
    (h2 : M + m ≤ L.length + u.length) : ((L ++ u ++ R).drop M).take m <:+: u := by
  have : ((L ++ u ++ R).drop M).take m = (u.drop (M - L.length)).take m := by
    rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le h1, List.nil_append,
      List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
    rw [List.length_drop]; omega
  rw [this]
  exact infix_drop_take u _ _

/- A factor of a product of two words is a product of factors of them. -/
theorem infix_append_split {K X Y : Word} (h : K <:+: X ++ Y) :
    ∃ X' Y', K = X' ++ Y' ∧ X' <:+: X ∧ Y' <:+: Y := by
  obtain ⟨s, t, hst⟩ := h
  have hK : K = ((X ++ Y).drop s.length).take K.length := by
    rw [← hst, List.append_assoc, List.drop_left, List.take_left]
  rw [List.drop_append, List.take_append] at hK
  exact ⟨_, _, hK, (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix,
    (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix⟩

/- A suffix of `D T` is a suffix of `D` followed by `T`, or a suffix of `T`. -/
theorem exists_suffix_split {B D T : Word} (h : B <:+ D ++ T) :
    ∃ E T', B = E ++ T' ∧ E <:+ D ∧ T' <:+ T := by
  rcases le_total B.length T.length with hl | hl
  · exact ⟨[], B, by simp, List.nil_suffix,
      List.suffix_of_suffix_length_le h (List.suffix_append _ _) hl⟩
  · obtain ⟨E, hE⟩ := List.suffix_of_suffix_length_le (List.suffix_append D T) h hl
    refine ⟨E, T, hE.symm, ?_, List.suffix_refl _⟩
    obtain ⟨P, hP⟩ := h
    refine ⟨P, ?_⟩
    have h' : P ++ E ++ T = D ++ T := by rw [List.append_assoc, hE, hP]
    exact List.append_cancel_right h'

/- **Uniqueness of maximal occurrences**: two maximal occurrences `L u R` and `L' u' R'` of one
word that share a part of at least `τ + 1` periods of one of their roots are equal. -/
theorem maxOcc_unique (hr : 1 ≤ r) (hn : τ + 1 ≤ n) (hsc : D.SmallCancellation n r)
    (hR : D.RootsOK r) {L u R L' u' R' b b' : Word} (hW : L ++ u ++ R = L' ++ u' ++ R')
    (hb : b ∈ D.Root r) (hb' : b' ∈ D.Root r) (hu : IsFracPowOf u b) (hu' : IsFracPowOf u' b')
    (hmax : D.MaxOcc r L u R) (hmax' : D.MaxOcc r L' u' R')
    (h : max L.length L'.length + (τ + 1) * b'.length ≤
      min (L.length + u.length) (L'.length + u'.length)) : L = L' ∧ u = u' := by
  set p := ((L ++ u ++ R).drop (max L.length L'.length)).take ((τ + 1) * b'.length) with hp
  have h1 : p <:+: u := drop_take_infix (le_max_left _ _) (h.trans (min_le_left _ _))
  have h2 : p <:+: u' := by
    rw [hp, hW]; exact drop_take_infix (le_max_right _ _) (h.trans (min_le_right _ _))
  have hplen : p.length = (τ + 1) * b'.length := by
    rw [hp, List.length_take, List.length_drop, List.length_append, List.length_append]
    have := h.trans (min_le_left _ _)
    omega
  obtain ⟨k₁, hk₁⟩ := hu.infix h1
  obtain ⟨k₂, hk₂⟩ := hu'.infix h2
  obtain ⟨k, hk⟩ := eq_rotate_of_common hr hn hsc hR hb hb' hk₂ hk₁ (Or.inr hplen.ge)
  have hbl : b'.length = b.length := by rw [hk, List.length_rotate]
  exact maxOcc_unique_aux hr hn hsc hR hW hb hb' hu hu' hmax hmax' (by rwa [← hbl]) h

/- **A maximal occurrence is seen from its start**: if `u` is a maximal occurrence in `L u R` that
starts with `p`, at least `τ + 1` periods of its root, then every word that starts with `L p` has a
maximal occurrence at the same place. -/
theorem exists_occ_of_prefix (hr : 1 ≤ r) (hn : τ + 1 ≤ n) (hsc : D.SmallCancellation n r)
    (hR : D.RootsOK r) {L u R p T b : Word} (hb : b ∈ D.Root r) (hu : IsFracPowOf u b)
    (hmax : D.MaxOcc r L u R) (hp : p <+: u) (hplen : (τ + 1) * b.length ≤ p.length) :
    ∃ R₂ R₁, T = R₂ ++ R₁ ∧ D.MaxOcc r L (p ++ R₂) R₁ ∧ IsFracPowOf (p ++ R₂) b := by
  have hb0 := (hR.primitive b hb).2.1
  have hbp : b.length ≤ p.length := by
    have : 1 * b.length ≤ (τ + 1) * b.length := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨L₁, L₂, R₂, R₁, rfl, rfl, hmax'⟩ := exists_maxOcc _ L p T le_rfl ⟨b, hb, hu.prefix hp⟩
  obtain ⟨c, hc, hcu⟩ := hmax'.1
  obtain ⟨k, hk⟩ := hcu.infix (List.prefix_append (L₂ ++ p) R₂).isInfix
  obtain ⟨k', hk'⟩ := hcu.infix (v := p) ⟨L₂, R₂, rfl⟩
  obtain ⟨j, hj⟩ := eq_rotate_of_common hr hn hsc hR hb hc hk' (k₂ := 0)
    (by rw [List.rotate_zero]; exact hu.prefix hp) (Or.inl hplen)
  -- nothing is added on the left
  obtain rfl : L₂ = [] := by
    by_contra hne
    obtain ⟨z, rfl⟩ := hp
    rw [hj, List.rotate_rotate] at hk
    have h1 := join_frac hb0 hbp (w := z) (k' := 0) hk (by rw [List.rotate_zero]; exact hu)
    rw [List.append_assoc] at h1
    exact hne (hmax.eq_nil_left hR hb ⟨L₁, rfl⟩ h1)
  simp only [List.append_nil, List.nil_append] at *
  refine ⟨R₂, R₁, rfl, hmax', ?_⟩
  rwa [root_unique hr hn hsc hb hc (hu.prefix hp) (hcu.prefix (List.prefix_append _ _)) hplen]

namespace Ladder

variable {Λ Λ' : Ladder} {K₀ : ℕ} {A A' : Word}

/- The word up to the cut of site `j` and `3 τ + 2` periods of its root further. -/
def upTo (Λ : Ladder) (j : ℕ) : Word := Λ.pre present (j - 1) ++ wpow (Λ.b j) (3 * τ + 2)

/- The beginnings of the word at later sites are not shorter. -/
theorem pre_length_mono (s : ℕ → Bool) {i j : ℕ} (h : i ≤ j) :
    (Λ.pre s i).length ≤ (Λ.pre s j).length := (pre_prefix s h).length_le

/- What the local cut rule says about site `j`, with the start of the occurrence as a prefix. -/
theorem IsCut.site (C : Λ.IsCut D n r K₀ A) (hR : D.RootsOK r) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j ≤ Λ.t) : ∃ L u R, A = L ++ u ++ R ∧ D.MaxOcc r L u R ∧ IsFracPowOf u (Λ.b j) ∧
      (6 * τ + 4) * (Λ.b j).length ≤ u.length ∧
        Λ.pre present (j - 1) = L ++ wpow (Λ.b j) (3 * τ + 2) ∧
          Λ.upTo j = L ++ wpow (Λ.b j) (6 * τ + 4) ∧ wpow (Λ.b j) (6 * τ + 4) <+: u := by
  obtain ⟨L, u, R, h1, h2, h3, h4, h5⟩ := C.cut j hj1 hj
  refine ⟨L, _, R, h1, h2, h3, h4, h5, ?_, ?_⟩
  · rw [upTo, h5, List.append_assoc, ← wpow_add, show 3 * τ + 2 + (3 * τ + 2) = 6 * τ + 4 by omega]
  · obtain ⟨N, hN⟩ := h3
    refine List.prefix_of_prefix_length_le ?_ hN (by rw [wpow_length]; exact h4)
    refine wpow_prefix _ ?_
    by_contra hc
    push Not at hc
    have h7 := h4.trans hN.length_le
    rw [wpow_length] at h7
    have h8 : 0 < (Λ.b j).length :=
      List.length_pos_iff.mpr (hR.primitive _ (C.good.root j hj1 hj)).2.1
    exact absurd (Nat.le_of_mul_le_mul_right h7 h8) (by omega)

/- The sites are ordered by the end of their initial parts as well. -/
theorem IsCut.upTo_length_lt (C : Λ.IsCut D n r K₀ A) (H : D.RootData n r) (hr : 2 ≤ r)
    (hn : 584 ≤ n) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ Λ.t) :
    (Λ.upTo i).length < (Λ.upTo j).length := by
  have hR := H.roots r (by omega) le_rfl
  have hlt := C.good.toValid.pre_length_strictMono hR present (i := i - 1) (j := j - 1)
    (by omega) (by omega)
  by_contra hc
  push Not at hc
  obtain ⟨L, u, R, a1, a2, a3, a4, a5, a6, a7⟩ := C.site hR hi (by omega)
  obtain ⟨L', u', R', b1, b2, b3, b4, b5, b6, b7⟩ := C.site hR (by omega) hj
  rw [a6, b6, List.length_append, List.length_append, wpow_length, wpow_length] at hc
  have hlt' := hlt
  rw [a5, b5, List.length_append, List.length_append, wpow_length, wpow_length] at hlt'
  have e1 : (6 * τ + 4) * (Λ.b j).length =
      (3 * τ + 2) * (Λ.b j).length + (3 * τ + 2) * (Λ.b j).length := by
    rw [← add_mul, show 3 * τ + 2 + (3 * τ + 2) = 6 * τ + 4 by omega]
  have e2 : (τ + 1) * (Λ.b j).length ≤ (3 * τ + 2) * (Λ.b j).length :=
    Nat.mul_le_mul_right _ (by omega)
  obtain ⟨rfl, rfl⟩ := maxOcc_unique (by omega) (by simp only [τ]; omega) (H.small r (by omega)
    le_rfl) hR (a1.symm.trans b1) (C.good.root i hi (by omega)) (C.good.root j (by omega) hj) a3 b3
    a2 b2 (by
      refine Nat.add_le_of_le_sub ?_ ?_
      · refine le_min ?_ ?_ <;> omega
      · refine max_le ?_ ?_ <;> refine Nat.le_sub_of_add_le (le_min ?_ ?_) <;> omega)
  -- the same occurrence has only one cut
  have hbb : Λ.b i = Λ.b j := by
    refine root_unique (by omega) (by simp only [τ]; omega) (H.small r (by omega) le_rfl)
      (C.good.root i hi (by omega)) (C.good.root j (by omega) hj) a3 b3 ?_
    exact (Nat.mul_le_mul_right _ (by omega)).trans a4
  rw [hbb] at hlt'
  exact lt_irrefl _ hlt'

/- The initial part up to a site is a prefix of the word. -/
theorem IsCut.upTo_prefix (C : Λ.IsCut D n r K₀ A) (hR : D.RootsOK r) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j ≤ Λ.t) : Λ.upTo j <+: A := by
  obtain ⟨L, u, R, a1, -, -, -, -, a6, ⟨z, hz⟩⟩ := C.site hR hj1 hj
  exact ⟨z ++ R, by rw [a6, a1, ← hz]; simp only [List.append_assoc]⟩

/- A site that is seen in a common prefix `F` of two words is a site of both. -/
private theorem IsCut.exists_site (C : Λ.IsCut D n r K₀ A) (C' : Λ'.IsCut D n r K₀ A')
    (H : D.RootData n r) (hr : 2 ≤ r) (hn : 584 ≤ n) {F : Word} (hA' : F <+: A') {j : ℕ}
    (hj1 : 1 ≤ j) (hj : j ≤ Λ.t) (hF : Λ.upTo j <+: F) :
    ∃ j', 1 ≤ j' ∧ j' ≤ Λ'.t ∧ Λ'.b j' = Λ.b j ∧
      Λ'.pre present (j' - 1) = Λ.pre present (j - 1) := by
  have hR := H.roots r (by omega) le_rfl
  obtain ⟨L, u, R, a1, a2, a3, a4, a5, a6, a7⟩ := C.site hR hj1 hj
  have hbR := C.good.root j hj1 hj
  obtain ⟨T, hT⟩ := hF.trans hA'
  rw [a6] at hT
  obtain ⟨R₂, R₁, rfl, h1, h2⟩ := exists_occ_of_prefix (by omega) (by simp only [τ]; omega)
    (H.small r (by omega) le_rfl) hR (T := T) hbR a3 a2 a7
    (by rw [wpow_length]; exact Nat.mul_le_mul_right _ (by omega))
  obtain ⟨j', hj1', hj', hb', hp'⟩ := C'.all L _ R₁ (Λ.b j)
    (by rw [← hT]; simp only [List.append_assoc]) h1 hbR h2
    (by rw [List.length_append, wpow_length]; omega)
  exact ⟨j', hj1', hj', hb', by rw [hp', a5]⟩

/- **Words with a common prefix have the same first sites.** -/
theorem IsCut.same_site (C : Λ.IsCut D n r K₀ A) (C' : Λ'.IsCut D n r K₀ A') (H : D.RootData n r)
    (hr : 2 ≤ r) (hn : 584 ≤ n) {F : Word} (hA : F <+: A) (hA' : F <+: A') :
    ∀ j, 1 ≤ j → j ≤ Λ.t → Λ.upTo j <+: F →
      j ≤ Λ'.t ∧ Λ'.b j = Λ.b j ∧ Λ'.pre present (j - 1) = Λ.pre present (j - 1) := by
  have hR := H.roots r (by omega) le_rfl
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj1 hj hF
    have hup : ∀ i, 1 ≤ i → i < j → Λ.upTo i <+: F := fun i h1 h2 =>
      List.prefix_of_prefix_length_le (C.upTo_prefix hR h1 (by omega)) hA
        ((C.upTo_length_lt H hr hn h1 h2 hj).le.trans hF.length_le)
    have hmono : ∀ {i j : ℕ}, i < j → j ≤ Λ.t →
        (Λ.pre present i).length < (Λ.pre present j).length := fun h1 h2 =>
      C.good.toValid.pre_length_strictMono hR present h1 h2
    have hmono' : ∀ {i j : ℕ}, i < j → j ≤ Λ'.t →
        (Λ'.pre present i).length < (Λ'.pre present j).length := fun h1 h2 =>
      C'.good.toValid.pre_length_strictMono hR present h1 h2
    obtain ⟨j', hj1', hj', hb', hp'⟩ := C.exists_site C' H hr hn hA' hj1 hj hF
    have hlen := congrArg List.length hp'
    rcases lt_trichotomy j' j with h | h | h
    · -- too early
      obtain ⟨-, -, h3⟩ := ih j' h hj1' (by omega) (hup j' hj1' h)
      have h4 := hmono (i := j' - 1) (j := j - 1) (by omega) (by omega)
      rw [← h3] at h4
      omega
    · subst h; exact ⟨hj', hb', hp'⟩
    · -- a site of `A'` in between would be a site of `A`
      exfalso
      have hup' : Λ'.upTo j' = Λ.upTo j := by rw [upTo, upTo, hp', hb']
      have hF' : Λ'.upTo j <+: F := by
        refine List.prefix_of_prefix_length_le (C'.upTo_prefix hR hj1 (by omega)) hA' ?_
        have h1 := C'.upTo_length_lt H hr hn hj1 h hj'
        rw [hup'] at h1
        exact h1.le.trans hF.length_le
      obtain ⟨i, hi1, hi, hib, hip⟩ := C'.exists_site C H hr hn hA hj1 (by omega) hF'
      have h1 := hmono' (i := j - 1) (j := j' - 1) (by omega) (by omega)
      have h2 := congrArg List.length hip
      have hij : i < j := by
        by_contra hc
        push Not at hc
        have := pre_length_mono (Λ := Λ) present (i := j - 1) (j := i - 1) (by omega)
        omega
      obtain ⟨-, -, h3⟩ := ih i hij hi1 (by omega) (hup i hi1 hij)
      have h4 := hmono' (i := i - 1) (j := j - 1) (by omega) (by omega)
      have h5 := congrArg List.length h3
      omega

/- **Words with a common prefix have the same first blocks.** -/
theorem IsCut.same_block (C : Λ.IsCut D n r K₀ A) (C' : Λ'.IsCut D n r K₀ A') (H : D.RootData n r)
    (hr : 2 ≤ r) (hn : 584 ≤ n) {F : Word} (hA : F <+: A) (hA' : F <+: A') {j : ℕ}
    (hj : j < Λ.t) (hF : Λ.upTo (j + 1) <+: F) (s s' : Bool) : Λ.W j s s' = Λ'.W j s s' := by
  have hR := H.roots r (by omega) le_rfl
  obtain ⟨hj', hb', hp'⟩ := C.same_site C' H hr hn hA hA' (j + 1) (by omega) hj hF
  rw [Nat.add_sub_cancel] at hp'
  have hK := C.K_eq (j + 1) (by omega) hj
  have hK' := C'.K_eq (j + 1) (by omega) hj'
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · exact C.good.toValid.block_eq_zero C'.good.toValid H hr (by omega) (by omega) hb'.symm
      (hK.trans hK'.symm) hp'.symm s s'
  · have hFj : Λ.upTo j <+: F :=
      List.prefix_of_prefix_length_le (C.upTo_prefix hR hj1 hj.le) hA
        ((C.upTo_length_lt H hr hn hj1 (Nat.lt_succ_self j) hj).le.trans hF.length_le)
    obtain ⟨-, hb₀, hp₀⟩ := C.same_site C' H hr hn hA hA' j hj1 hj.le hFj
    refine C.good.toValid.block_eq C'.good.toValid H hr hj1 hj hj1 hj' hb₀.symm hb'.symm
      ((C.K_eq j hj1 hj.le).trans (C'.K_eq j hj1 (by omega)).symm) (hK.trans hK'.symm) ?_ s s'
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    rw [Nat.add_sub_cancel] at hp₀
    rw [pre, pre, hp₀] at hp'
    exact (List.append_cancel_left hp').symm

/- Words with a common prefix have the same measures at their first sites, as long as the next
site is seen as well. -/
theorem IsCut.same_measures (C : Λ.IsCut D n r K₀ A) (C' : Λ'.IsCut D n r K₀ A')
    (H : D.RootData n r) (hr : 2 ≤ r) (hn : 584 ≤ n) {F : Word} (hA : F <+: A) (hA' : F <+: A')
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j < Λ.t) (hF : Λ.upTo (j + 1) <+: F) : Λ.site j = Λ'.site j := by
  have hR := H.roots r (by omega) le_rfl
  have hFj : Λ.upTo j <+: F :=
    List.prefix_of_prefix_length_le (C.upTo_prefix hR hj1 hj.le) hA
      ((C.upTo_length_lt H hr hn hj1 (Nat.lt_succ_self j) hj).le.trans hF.length_le)
  obtain ⟨-, hb₀, -⟩ := C.same_site C' H hr hn hA hA' j hj1 hj.le hFj
  refine site_congr hb₀.symm ?_ (C.same_block C' H hr hn hA hA' hj hF)
  refine C.same_block C' H hr hn hA hA' (j := j - 1) (by omega) ?_
  rwa [show j - 1 + 1 = j by omega]

end Ladder

end MathlibExt.GroupTheory.FreeBurnside.Internal.Data
