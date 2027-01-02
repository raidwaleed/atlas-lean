/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Canonical.Bounded
import Mathlib.Tactic

/-!
# Canonical forms of parts of relators

For a root `a` of rank `j ≤ r` and a prefix `w` of `a ^ n` of measure at most `(n + 1) / 2`, the
canonical form of rank `r - 1` of `w` has small measure of rank `r`. This replaces Lemma 6.17 of
Atkarskaya, Rips and Tent (arXiv:2303.15997v5), which uses the definition of the canonical forms of
ranks below `r`; here the induction hypotheses are enough.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal.Data

variable {D : Data} {n r i j : ℕ}

/- The small cancellation hypothesis IH 5 of rank `i`. -/
def SmallCancellation (D : Data) (n i : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ i → ∀ a ∈ D.Root j, ∀ b ∈ D.Root i, a ≠ b →
    ∀ c, c <+: wpow a n → c <+: wpow b n →
      (j < i → c.length < 2 * b.length) ∧
      (j = i → a.length ≤ b.length → c.length < min ((τ + 1) * a.length) (2 * b.length))

/- A beginning of a fractional power of `a` is a beginning of a power of `a`. -/
theorem IsFracPowOf.take {u a : Word} (h : IsFracPowOf u a) {m : ℕ} (hm : m ≤ u.length) {k : ℕ}
    (hk : m ≤ k * a.length) : u.take m <+: wpow a k := by
  obtain ⟨N, hN⟩ := h
  rcases le_total k N with h1 | h1
  · exact List.prefix_of_prefix_length_le ((List.take_prefix _ _).trans hN) (wpow_prefix a h1)
      (by rw [List.length_take, wpow_length]; omega)
  · exact ((List.take_prefix _ _).trans hN).trans (wpow_prefix a h1)

/- A factor of `a ^ n`, `a` a root of rank `j < k`, is `2`-bounded of rank `k`. -/
private theorem bounded_two_of_infix_wpow (hj : 1 ≤ j) {k : ℕ} (hjk : j < k) (hn : 2 ≤ n)
    (hRj : D.RootsOK j) (hRk : D.RootsOK k) (hsc : D.SmallCancellation n k) {a v : Word} {m : ℕ}
    (ha : a ∈ D.Root j) (hv : v <:+: wpow a m) (hlen : v.length ≤ n * a.length) :
    D.Bounded k 2 v := by
  intro b hb u hu hub
  obtain ⟨l, hl⟩ := exists_rotate_of_infix_wpow (hu.trans hv)
  by_contra hlt
  push Not at hlt
  have h2 : 2 * b.length ≤ u.length := by exact_mod_cast hlt.le
  have hul := hu.length_le
  have hne : a.rotate l ≠ b := fun h =>
    Set.disjoint_left.mp (hRk.disjoint j hjk) (h ▸ hRj.rotate a ha l) hb
  have := (hsc j hj hjk.le _ (hRj.rotate a ha l) b hb hne (u.take (2 * b.length))
    (IsFracPowOf.take hl h2 (by rw [List.length_rotate]; omega))
    (IsFracPowOf.take hub h2 (Nat.mul_le_mul_right _ hn))).1 hjk
  rw [List.length_take] at this
  omega

/- A factor of measure at most `κ` of a power of a root `a` of rank `j` is `κ`-bounded of rank
`j`, for `τ + 1 ≤ κ`. -/
private theorem bounded_of_infix_wpow (hj : 1 ≤ j) (hn : τ + 1 ≤ n) (hRj : D.RootsOK j)
    (hsc : D.SmallCancellation n j) {a v : Word} {m : ℕ} {κ : ℚ} (hκ : (τ : ℚ) + 1 ≤ κ)
    (ha : a ∈ D.Root j) (hv : v <:+: wpow a m) (hvn : v.length ≤ n * a.length)
    (hlen : (v.length : ℚ) ≤ κ * a.length) : D.Bounded j κ v := by
  intro b hb u hu hub
  obtain ⟨l, hl⟩ := exists_rotate_of_infix_wpow (hu.trans hv)
  have hul := hu.length_le
  have hal := List.length_rotate a l
  have hrot := hRj.rotate a ha l
  have hτ : τ = 15 := rfl
  by_cases hne : a.rotate l = b
  · have h1 : b.length = a.length := by rw [← hne, hal]
    rw [h1]
    exact le_trans (by exact_mod_cast hul) hlen
  · suffices h : u.length ≤ (τ + 1) * b.length by
      have h1 : (u.length : ℚ) ≤ ((τ : ℚ) + 1) * b.length := by exact_mod_cast h
      exact h1.trans (mul_le_mul_of_nonneg_right hκ (by positivity))
    by_contra hlt
    push Not at hlt
    rcases le_total a.length b.length with hab | hab
    · have h2 : 2 * b.length ≤ u.length := by rw [hτ] at hlt; omega
      have := (hsc j hj le_rfl _ hrot b hb hne (u.take (2 * b.length))
        (IsFracPowOf.take hl h2 (by rw [hal]; omega))
        (IsFracPowOf.take hub h2 (Nat.mul_le_mul_right _ (by omega)))).2 rfl
        (by rw [hal]; exact hab)
      rw [List.length_take, lt_min_iff] at this
      omega
    · have := (hsc j hj le_rfl b hb _ hrot (Ne.symm hne) (u.take ((τ + 1) * b.length))
        (IsFracPowOf.take hub hlt.le (Nat.mul_le_mul_right _ hn))
        (IsFracPowOf.take hl hlt.le (by rw [hal]; omega))).2 rfl (by rw [hal]; exact hab)
      rw [List.length_take, lt_min_iff] at this
      omega

/- All powers of a root `a` of rank `i + 1 ≥ 2` occur in canonical words of rank `i`. -/
theorem exists_mem_Can_wpow (hi : 1 ≤ i) (h : D.IH n i) (hR : D.RootsOK (i + 1))
    (hspec : D.RootSpec (i + 1)) {a : Word} (ha : a ∈ D.Root (i + 1)) (N : ℕ) :
    ∃ W ∈ D.Can i, wpow a N <:+: W := by
  have hcyc : a ∈ D.Cycl i := by
    rcases Nat.lt_or_ge i 2 with h2 | h2
    · obtain rfl : i = 1 := by omega
      have := hspec.2.1 rfl ▸ ha
      exact this.1
    · have := hspec.2.2 (by omega) ▸ ha
      exact this.1
  obtain ⟨-, h0 | ⟨⟨W, hW, L, R, hLR⟩, -⟩⟩ := hcyc
  · omega
  have hW' : L ++ wpow a τ ++ R ∈ D.Can i := by rw [hLR]; exact hW
  refine ⟨_, h.periodic a L R L R (hR.primitive a ha) (fun j hj1 hj2 hj => ?_) hW' hW' (max τ N)
    (le_max_left _ _), ?_⟩
  · exact Set.disjoint_left.mp (hR.disjoint j (by omega)) hj ha
  · exact (wpow_prefix a (le_max_right τ N)).isInfix.trans ⟨L, R, rfl⟩

/- **Short powers of roots of smaller rank.** For a root `a` of rank `j < r` and a factor `v` of
`a ^ n` of measure at most `n / 2 - 9 τ - 2`, the canonical form of rank `r - 1` of `v` is
`(2 + 4 τ)`-bounded of rank `r`. -/
private theorem bounded_can_of_short (hb : D.Base) (hn : 584 ≤ n)
    (hih : ∀ k, 1 ≤ k → k ≤ r - 1 → D.IH n k) (hR : ∀ k, 1 ≤ k → k ≤ r → D.RootsOK k)
    (hspec : ∀ k, 1 ≤ k → k ≤ r → D.RootSpec k)
    (hsc : ∀ k, 1 ≤ k → k ≤ r → D.SmallCancellation n k) (hj : 1 ≤ j) (hjr : j < r) {a v : Word}
    {m : ℕ} (ha : a ∈ D.Root j) (hv : v <:+: wpow a m)
    (hlen : (v.length : ℚ) ≤ ((n : ℚ) / 2 - 9 * τ - 2) * a.length) :
    D.Bounded r (2 + 4 * τ) (D.can (r - 1) v) := by
  have hτ : τ = 15 := rfl
  have hnq : (584 : ℚ) ≤ n := by exact_mod_cast hn
  have hτq : (τ : ℚ) = 15 := by rw [hτ]; norm_num
  have hvn : v.length ≤ n * a.length := by
    have : (v.length : ℚ) ≤ n * a.length := by
      refine hlen.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [hτq]; linarith
    exact_mod_cast this
  set X := D.can (j - 1) v with hX
  -- `X` is bounded of every rank from `j` to `r`
  have hXj : D.Bounded j ((n : ℚ) / 2 - 5 * τ - 2) X ∧
      ∀ k, j < k → k ≤ r → D.Bounded k (2 + 4 * τ) X := by
    have b1 : D.Bounded j ((n : ℚ) / 2 - 9 * τ - 2) v :=
      bounded_of_infix_wpow hj (by omega) (hR j hj hjr.le) (hsc j hj hjr.le)
        (by rw [hτq]; linarith) ha hv hvn hlen
    have b2 : ∀ k, j < k → k ≤ r → D.Bounded k 2 v := fun k hjk hkr =>
      bounded_two_of_infix_wpow hj hjk (by omega) (hR j hj hjr.le) (hR k (by omega) hkr)
        (hsc k (by omega) hkr) ha hv hvn
    rcases Nat.lt_or_ge j 2 with h2 | h2
    · obtain rfl : j = 1 := by omega
      have hred : FreeGroup.IsReduced v := by
        obtain ⟨l, rfl⟩ := (hspec 1 le_rfl (by omega)).1 rfl ▸ ha
        rw [wpow_singleton] at hv
        have h1 : FreeGroup.IsReduced (List.replicate m l) :=
          List.isChain_replicate_of_rel m (fun _ => rfl)
        exact List.IsChain.infix h1 hv
      have hXv : X = v := by
        rw [hX, show (1 : ℕ) - 1 = 0 from rfl, hb.can_zero]
        exact hred.reduce_eq
      rw [hXv]
      exact ⟨b1.mono (by rw [hτq]; linarith), fun k h1 h3 => (b2 k h1 h3).mono (by
        rw [hτq]; norm_num)⟩
    · have hih' : ∀ k, 1 ≤ k → k ≤ j - 1 → D.IH n k := fun k h1 h3 => hih k h1 (by omega)
      have hj1 : j - 1 + 1 = j := by omega
      obtain ⟨W, hW, hWa⟩ := exists_mem_Can_wpow (D := D) (n := n) (i := j - 1) (by omega)
        (hih' _ (by omega) le_rfl) (hj1 ▸ hR j hj hjr.le) (hj1 ▸ hspec j hj hjr.le)
        (a := a) (by rw [hj1]; exact ha) m
      refine ⟨?_, fun k h1 h3 => ?_⟩
      · exact (bounded_can_infix hb hih' (hih' _ (by omega) le_rfl) (by omega) (hR j hj hjr.le)
          (by rw [hτq]; linarith) hW (hv.trans hWa) b1).mono (by rw [hτq]; linarith)
      · exact bounded_can_infix hb hih' (hih' _ (by omega) le_rfl) (by omega) (hR k (by omega) h3)
          (by norm_num) hW (hv.trans hWa) (b2 k h1 h3)
  -- so it is canonical of every rank up to `r - 1`
  have hmem : ∀ k, j - 1 ≤ k → k ≤ r - 1 → X ∈ D.Can k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => can_mem hb (j - 1) (fun k h1 h3 => hih k h1 (by omega)) v
    | succ k hk ihk =>
      intro hkr
      refine (hih (k + 1) (by omega) hkr).immediate X (ihk (by omega)) (bounded_iff.mp ?_)
      rcases Nat.eq_or_lt_of_le hk with h1 | h1
      · obtain rfl : j = k + 1 := by omega
        exact hXj.1
      · exact (hXj.2 (k + 1) (by omega) (by omega)).mono (by rw [hτq]; linarith)
  have hr1 := hih (r - 1) (by omega) le_rfl
  have hXv : D.Equiv n (r - 1) X v := by
    rcases Nat.lt_or_ge j 2 with h2 | h2
    · obtain rfl : j = 1 := by omega
      refine equiv_of_mk_eq ?_
      rw [hX, show (1 : ℕ) - 1 = 0 from rfl, hb.can_zero]
      exact FreeGroup.reduce.self
    · exact equiv_mono (by omega) (equiv_can hb (fun k h1 h3 => hih k h1 (by omega))
        (hih (j - 1) (by omega) (by omega)) v)
  rw [← (hr1.equiv_iff X v).mp hXv, hr1.idempotent X (hmem (r - 1) (by omega) le_rfl)]
  exact hXj.2 r hjr le_rfl

/- The induction hypotheses of ranks below `r`, with free reduction in rank `0` and `canOne n` in
rank one, and the facts on the roots of ranks at most `r`: IH 3, IH 5 and their definition in
Section 4.3 of the source. -/
structure RootData (D : Data) (n r : ℕ) : Prop where
  base : D.Base
  ih : ∀ k, 1 ≤ k → k ≤ r - 1 → D.IH n k
  roots : ∀ k, 1 ≤ k → k ≤ r → D.RootsOK k
  spec : ∀ k, 1 ≤ k → k ≤ r → D.RootSpec k
  small : ∀ k, 1 ≤ k → k ≤ r → D.SmallCancellation n k
  can_one : D.Can 1 = canOne n

/- **Halves of relators of smaller rank.** For a root `a` of rank `j < r` and `M ≤ (n + 1) / 2`,
the canonical form of rank `r - 1` of a prefix of `a ^ M` is `(9 τ + 4)`-bounded of rank `r`. -/
private theorem RootData.bounded_can_half (H : D.RootData n r) (hn : 584 ≤ n) (hj : 1 ≤ j)
    (hjr : j < r)
    {a w : Word} {M : ℕ} (hM : M ≤ (n + 1) / 2) (ha : a ∈ D.Root j) (hw : w <+: wpow a M) :
    D.Bounded r (9 * τ + 4) (D.can (r - 1) w) := by
  have hr1 := H.ih (r - 1) (by omega) le_rfl
  have hnq : (584 : ℚ) ≤ n := by exact_mod_cast hn
  have hτq : (τ : ℚ) = 15 := by rw [show τ = 15 from rfl]; norm_num
  set M' := (M + 1) / 2 with hM'
  have hwlen := hw.length_le
  rw [wpow_length] at hwlen
  have hM'q : (M' : ℚ) ≤ (n : ℚ) / 2 - 9 * τ - 2 := by
    have : 4 * M' ≤ n + 3 := by omega
    have : (4 : ℚ) * M' ≤ n + 3 := by exact_mod_cast this
    rw [hτq]; linarith
  have hshort : ∀ v : Word, v <:+: wpow a M → v.length ≤ M' * a.length →
      D.Bounded r (2 + 4 * τ) (D.can (r - 1) v) := fun v hv hvl =>
    bounded_can_of_short H.base hn H.ih H.roots H.spec H.small hj hjr ha hv (by
      have : (v.length : ℚ) ≤ M' * a.length := by exact_mod_cast hvl
      exact this.trans (mul_le_mul_of_nonneg_right hM'q (by positivity)))
  have b1 := hshort (w.take (M' * a.length)) ((List.take_prefix _ _).isInfix.trans hw.isInfix)
    (by rw [List.length_take]; omega)
  have b2 := hshort (w.drop (M' * a.length)) ((List.drop_suffix _ _).isInfix.trans hw.isInfix) (by
    rw [List.length_drop]
    have : M * a.length ≤ M' * a.length + M' * a.length := by
      rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega)
  have hm := can_mem H.base (r - 1) H.ih
  obtain ⟨A', B', X, D₁, D₂, D₃, htri, hA', hB', -, hcan⟩ :=
    hr1.triangle _ (hm (w.take (M' * a.length))) _ (hm (w.drop (M' * a.length)))
  rw [can_append_can H.base H.ih hr1, List.take_append_drop] at hcan
  have hR := H.roots r (by omega) le_rfl
  have hτ0 : (0 : ℚ) ≤ τ := by positivity
  rw [hcan]
  refine ((((b1.infix (List.IsPrefix.isInfix ⟨D₁ ++ X, ?_⟩)).append hR.rotate (by positivity) hτ0
    (hR.bounded (by omega) htri.2.2.1)).append hR.rotate (by positivity) (by positivity)
      (b2.infix (List.IsSuffix.isInfix ⟨FreeGroup.invRev X ++ D₂, ?_⟩)))).mono (by linarith)
  · rw [hA']; simp only [List.append_assoc]
  · exact hB'.symm

/- **Parts of relators of rank `r`.** For a root `a` of rank `r ≥ 2`, the canonical form of rank
`r - 1` of a factor of a power of `a` of measure at most `κ ≤ n` is `(κ + 4 τ)`-bounded of
rank `r`. -/
theorem RootData.bounded_can_rank (H : D.RootData n r) (hn : 584 ≤ n) (hr : 2 ≤ r) {a w : Word}
    {m : ℕ} {κ : ℚ} (hκ : (τ : ℚ) + 1 ≤ κ) (hκn : κ ≤ n) (ha : a ∈ D.Root r)
    (hw : w <:+: wpow a m) (hlen : (w.length : ℚ) ≤ κ * a.length) :
    D.Bounded r (κ + 4 * τ) (D.can (r - 1) w) := by
  have hr1 := H.ih (r - 1) (by omega) le_rfl
  have hR := H.roots r (by omega) le_rfl
  have hr' : r - 1 + 1 = r := by omega
  obtain ⟨W, hW, hWa⟩ := exists_mem_Can_wpow (i := r - 1) (by omega) hr1 (hr' ▸ hR)
    (hr' ▸ H.spec r (by omega) le_rfl) (a := a) (by rw [hr']; exact ha) m
  have hwn : w.length ≤ n * a.length := by
    have : (w.length : ℚ) ≤ n * a.length :=
      hlen.trans (mul_le_mul_of_nonneg_right hκn (by positivity))
    exact_mod_cast this
  exact bounded_can_infix H.base H.ih hr1 (by omega) hR (by
    have : (0 : ℚ) ≤ τ := by positivity
    linarith) hW (hw.trans hWa) (bounded_of_infix_wpow (by omega) (by
      have : τ = 15 := rfl
      omega) hR (H.small r (by omega) le_rfl) hκ ha hw hwn hlen)

/- **The field `relator` of `TurnSystem`** for `κ`-semicanonical words, `n / 2 + 4 τ + 1 ≤ κ`: only
the turn of a relator of rank `r` itself is left. -/
theorem RootData.relator (H : D.RootData n r) (hn : 584 ≤ n) (hr : 2 ≤ r) {κ : ℚ}
    (hκ : (n : ℚ) / 2 + 4 * τ + 1 ≤ κ) {E : Word → Word → Prop}
    (hrefl : ∀ A ∈ D.Scan r κ, E A A)
    (hturn : ∀ a ∈ D.Root r, E (D.can (r - 1) (wpow a (n / 2)))
      (D.can (r - 1) (wpow (FreeGroup.invRev a) (n - n / 2)))) :
    ∀ j, 1 ≤ j → j ≤ r → ∀ a ∈ D.Root j, ∃ p q, p ++ q = wpow a n ∧
      (∀ p', p' <+: p → D.can (r - 1) p' ∈ D.Scan r κ) ∧
        (∀ s, s <:+ q → D.can (r - 1) (FreeGroup.invRev s) ∈ D.Scan r κ) ∧
        E (D.can (r - 1) p) (D.can (r - 1) (FreeGroup.invRev q)) := by
  intro j hj hjr a ha
  have hr1 := H.ih (r - 1) (by omega) le_rfl
  have hm := can_mem H.base (r - 1) H.ih
  have hnq : (584 : ℚ) ≤ n := by exact_mod_cast hn
  have hτq : (τ : ℚ) = 15 := by rw [show τ = 15 from rfl]; norm_num
  -- prefixes of powers of measure at most `(n + 1) / 2`
  have key : ∀ b ∈ D.Root j, ∀ M ≤ (n + 1) / 2, ∀ w, w <+: wpow b M →
      D.can (r - 1) w ∈ D.Scan r κ := by
    intro b hb M hM w hw
    refine ⟨hm w, ?_⟩
    rcases Nat.lt_or_ge j r with h | h
    · exact (H.bounded_can_half hn hj h hM hb hw).mono (by rw [hτq] at hκ ⊢; linarith)
    · obtain rfl : j = r := by omega
      have h1 : (w.length : ℚ) ≤ (((n : ℚ) + 1) / 2) * b.length := by
        have h2 := hw.length_le
        rw [wpow_length] at h2
        have h3 : (w.length : ℚ) ≤ M * b.length := by exact_mod_cast h2
        refine h3.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        have : 2 * M ≤ n + 1 := by omega
        have : (2 : ℚ) * M ≤ n + 1 := by exact_mod_cast this
        linarith
      exact (H.bounded_can_rank hn hr (by rw [hτq]; linarith) (by linarith) hb hw.isInfix h1).mono
        (by linarith)
  refine ⟨wpow a (n / 2), wpow a (n - n / 2), ?_, key a ha _ (by omega), fun s hs => ?_, ?_⟩
  · rw [← wpow_add, Nat.add_sub_cancel' (Nat.div_le_self n 2)]
  · refine key _ ((H.roots j hj hjr).inv a ha) (n - n / 2) (by omega) _ ?_
    rw [← invRev_wpow]
    obtain ⟨t, ht⟩ := hs
    exact ⟨FreeGroup.invRev t, by rw [← FreeGroup.invRev_append, ht]⟩
  · rw [invRev_wpow]
    rcases Nat.lt_or_ge j r with h | h
    · have h1 : D.can (r - 1) (wpow a (n / 2)) =
          D.can (r - 1) (wpow (FreeGroup.invRev a) (n - n / 2)) := by
        refine (hr1.equiv_iff _ _).mp ?_
        unfold Equiv
        rw [← invRev_wpow, ← FreeGroup.inv_mk, inv_inv, FreeGroup.mul_mk, ← wpow_add,
          Nat.add_sub_cancel' (Nat.div_le_self n 2)]
        exact Subgroup.subset_normalClosure ⟨j, hj, by omega, a, ha, rfl⟩
      rw [← h1]
      exact hrefl _ (key a ha _ (by omega) _ (List.prefix_refl _))
    · obtain rfl : j = r := by omega
      exact hturn a ha

end MathlibExt.GroupTheory.FreeBurnside.Internal.Data
