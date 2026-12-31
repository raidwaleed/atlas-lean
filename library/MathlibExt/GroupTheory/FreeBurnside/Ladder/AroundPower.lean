/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Canonical.Covering
public import MathlibExt.GroupTheory.FreeBurnside.Canonical.InverseTurns
import Mathlib.Tactic

/-!
# Fractional powers around a long fractional power

In a word `X v Y` with a long fractional power `v` of rank `r`, a fractional power of rank `r`
either is a prolongation of `v` or overlaps `v` in fewer than `τ + 1` periods. So `X v Y` is bounded
if `X` and `Y` are and `v` has only short prolongations (`bounded_around`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal.Data

variable {D : Data} {n r : ℕ}

/- A fractional power of `a` with at least one period starts with `a`. -/
theorem prefix_of_frac {a v : Word} (h : IsFracPowOf v a) (hlen : a.length ≤ v.length) :
    a <+: v := by
  obtain ⟨N, hN⟩ := h
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · have h1 := hN.length_le
    simp only [wpow, List.replicate_zero, List.flatten_nil, List.length_nil] at h1
    rw [List.length_eq_zero_iff.mp (by omega : a.length = 0)]
    exact List.nil_prefix
  · exact List.prefix_of_prefix_length_le (by simpa [wpow] using wpow_prefix a hN0) hN hlen

/- Two fractional powers of cyclic shifts of `b` that overlap in at least one period join to
one. -/
theorem join_frac {b x v₁ w : Word} (hb : b ≠ []) (hv₁ : b.length ≤ v₁.length) {k k' : ℕ}
    (h1 : IsFracPowOf (x ++ v₁) (b.rotate k)) (h2 : IsFracPowOf (v₁ ++ w) (b.rotate k')) :
    IsFracPowOf (x ++ v₁ ++ w) (b.rotate k) := by
  have hb0 : 0 < b.length := List.length_pos_iff.mpr hb
  obtain ⟨N, hN⟩ := h1
  have e1 : IsFracPowOf v₁ ((b.rotate k).rotate x.length) := isFracPowOf_rotate_of_prefix hN
  -- the two cyclic shifts agree
  have e2 : (b.rotate k).rotate x.length = b.rotate k' := by
    have p1 := prefix_of_frac e1 (by simpa using hv₁)
    have p2 := (prefix_of_frac h2 (by simp only [List.length_rotate, List.length_append]; omega))
    refine (List.prefix_of_prefix_length_le (p1.trans (List.prefix_append v₁ w)) p2
      (by simp)).eq_of_length (by simp)
  obtain ⟨N', hN'⟩ := h2
  set M := N + (x ++ v₁ ++ w).length with hM
  obtain ⟨t, ht⟩ : x <+: wpow (b.rotate k) M :=
    ((List.prefix_append x v₁).trans hN).trans (wpow_prefix _ (Nat.le_add_right _ _))
  obtain ⟨N₂, hN₂⟩ := isFracPowOf_rotate_of_prefix (s := x) (u := t) (a := b.rotate k) (m := M)
    (by rw [ht])
  rw [e2] at hN₂
  have hlen : (v₁ ++ w).length ≤ t.length := by
    have h3 := congrArg List.length ht
    rw [List.length_append, wpow_length, List.length_rotate] at h3
    have h4 : M ≤ M * b.length := Nat.le_mul_of_pos_right _ hb0
    simp only [List.length_append] at hM ⊢
    omega
  refine ⟨M, ?_⟩
  rw [← ht, List.append_assoc]
  refine (List.prefix_append_right_inj x).mpr ?_
  exact List.prefix_of_prefix_length_le (hN'.trans (wpow_prefix _ (le_max_left N' N₂)))
    (hN₂.trans (wpow_prefix _ (le_max_right N' N₂))) hlen

/- A long common part of fractional powers of two roots `b` and `c`: then `c` is a cyclic shift of
`b`. -/
theorem eq_rotate_of_common (hr : 1 ≤ r) (hn : τ + 1 ≤ n) (hsc : D.SmallCancellation n r)
    (hR : D.RootsOK r) {b c v₁ : Word} {k₁ k₂ : ℕ} (hb : b ∈ D.Root r) (hc : c ∈ D.Root r)
    (h1 : IsFracPowOf v₁ (c.rotate k₁)) (h2 : IsFracPowOf v₁ (b.rotate k₂))
    (hlen : (τ + 1) * b.length ≤ v₁.length ∨ (τ + 1) * c.length ≤ v₁.length) :
    ∃ k, c = b.rotate k := by
  have h3 : c.rotate k₁ = b.rotate k₂ := by
    rcases hlen with h | h
    · exact (root_unique hr hn hsc (hR.rotate b hb _) (hR.rotate c hc _) h2 h1
        (by rwa [List.length_rotate])).symm
    · exact root_unique hr hn hsc (hR.rotate c hc _) (hR.rotate b hb _) h1 h2
        (by rwa [List.length_rotate])
  obtain ⟨l, hl⟩ := exists_rotate_rotate c k₁ 0
  refine ⟨k₂ + l, ?_⟩
  rw [List.rotate_zero] at hl
  rw [← List.rotate_rotate, ← h3, hl]

/- **Bounds around a long fractional power.** Let `v` be a fractional power of the root `b` with at
least `τ + 1` periods whose prolongations into `X` and `Y` have measure at most `t`. If `X` and `Y`
are `κ`-bounded, then `X v Y` is `K`-bounded for every `K ≥ κ + τ + 1` with
`|v| ≤ (K - 2 t) |b|`. -/
theorem bounded_around (hr : 1 ≤ r) (hn : τ + 1 ≤ n) (hsc : D.SmallCancellation n r)
    (hR : D.RootsOK r) {b X v Y : Word} {k₀ : ℕ} (hb : b ∈ D.Root r)
    (hv : IsFracPowOf v (b.rotate k₀)) (hvlen : (τ + 1) * b.length ≤ v.length) {κ t K : ℚ}
    (h0 : 0 ≤ κ) (ht : 0 ≤ t) (hX : D.Bounded r κ X) (hY : D.Bounded r κ Y)
    (hleft : ∀ x k, x <:+ X → IsFracPowOf (x ++ v) (b.rotate k) →
      (x.length : ℚ) ≤ t * b.length)
    (hright : ∀ y k, y <+: Y → IsFracPowOf (v ++ y) (b.rotate k) →
      (y.length : ℚ) ≤ t * b.length)
    (hK1 : κ + τ + 1 ≤ K) (hK2 : (v.length : ℚ) + 2 * t * b.length ≤ K * b.length) :
    D.Bounded r K (X ++ v ++ Y) := by
  have hb0 : b ≠ [] := (hR.primitive b hb).2.1
  have hblen : 0 < b.length := List.length_pos_iff.mpr hb0
  have hτ0 : (0 : ℚ) ≤ τ := by positivity
  have hbv : b.length ≤ v.length := by
    have : 1 * b.length ≤ (τ + 1) * b.length := Nat.mul_le_mul_right _ (by omega)
    omega
  have htb : (0 : ℚ) ≤ t * b.length := by positivity
  intro c hc u hu huc
  have hc0 : (0 : ℚ) ≤ c.length := by positivity
  -- parts of `u`
  have hfrac : ∀ {w : Word}, w <:+: u → ∃ k, IsFracPowOf w (c.rotate k) := fun hw => huc.infix hw
  have hvpart : ∀ {w : Word}, w <:+: v → ∃ k, IsFracPowOf w (b.rotate k) := fun hw => by
    obtain ⟨k, hk⟩ := hv.infix hw
    exact ⟨k₀ + k, by rwa [List.rotate_rotate] at hk⟩
  have hsmall : ∀ {w : Word} {Z : Word}, D.Bounded r κ Z → w <:+: Z → w <:+: u →
      (w.length : ℚ) ≤ κ * c.length := by
    intro w Z hZ hwZ hwu
    obtain ⟨k, hk⟩ := hfrac hwu
    have := hZ _ (hR.rotate c hc k) w hwZ hk
    rwa [List.length_rotate] at this
  -- a common part of `u` and `v` is short, or `c` is a cyclic shift of `b`
  have hdich : ∀ {w : Word}, w <:+: v → w <:+: u →
      (w.length : ℚ) ≤ (τ + 1) * c.length ∨ ∃ k, c = b.rotate k := by
    intro w hwv hwu
    rcases Nat.lt_or_ge w.length ((τ + 1) * c.length) with h | h
    · left; exact_mod_cast h.le
    · right
      obtain ⟨k₁, h1⟩ := hfrac hwu
      obtain ⟨k₂, h2⟩ := hvpart hwv
      exact eq_rotate_of_common hr hn hsc hR hb hc h1 h2 (Or.inr h)
  have hKc : ∀ {q : ℚ}, q ≤ (κ + τ + 1) * c.length → q ≤ K * c.length := fun h =>
    h.trans (mul_le_mul_of_nonneg_right hK1 hc0)
  rcases List.infix_append_iff.mp hu with hu | hu | ⟨u₁, y, rfl, hu₁, hy⟩
  · rcases List.infix_append_iff.mp hu with hu | hu | ⟨x, v₁, rfl, hx, hv₁⟩
    · refine hKc ((hsmall hX hu (List.infix_refl _)).trans ?_)
      exact mul_le_mul_of_nonneg_right (by linarith) hc0
    · rcases hdich hu (List.infix_refl _) with h | ⟨k, rfl⟩
      · exact hKc (h.trans (mul_le_mul_of_nonneg_right (by linarith) hc0))
      · rw [List.length_rotate]
        have : (u.length : ℚ) ≤ v.length := by exact_mod_cast hu.length_le
        linarith
    · have hxu : x <:+: x ++ v₁ := (List.prefix_append _ _).isInfix
      have hvu : v₁ <:+: x ++ v₁ := (List.suffix_append _ _).isInfix
      rw [List.length_append]; push_cast
      by_cases hshort : (v₁.length : ℚ) ≤ (τ + 1) * c.length
      · have := hsmall hX hx.isInfix hxu
        exact hKc (by linarith)
      · obtain ⟨k, rfl⟩ := (hdich hv₁.isInfix hvu).resolve_left hshort
        rw [List.length_rotate] at hshort ⊢
        obtain ⟨w, rfl⟩ := hv₁
        have h1 : b.length ≤ v₁.length := by
          have : (b.length : ℚ) ≤ v₁.length := by
            have : (b.length : ℚ) ≤ (τ + 1) * b.length := by nlinarith
            linarith [not_le.mp hshort]
          exact_mod_cast this
        have h2 := join_frac hb0 h1 huc hv
        have h3 := hleft x k hx (by rwa [List.append_assoc] at h2)
        rw [List.length_append] at hK2; push_cast at hK2
        have : (0 : ℚ) ≤ w.length := by positivity
        linarith
  · refine hKc ((hsmall hY hu (List.infix_refl _)).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) hc0
  · have hyu : y <:+: u₁ ++ y := (List.suffix_append _ _).isInfix
    have hu₁u : u₁ <:+: u₁ ++ y := (List.prefix_append _ _).isInfix
    have hylen := hsmall hY hy.isInfix hyu
    rw [List.length_append]; push_cast
    rcases le_total u₁.length v.length with hle | hle
    · -- `u₁` is a suffix of `v`
      have hsuf : u₁ <:+ v := List.suffix_of_suffix_length_le hu₁ (List.suffix_append _ _) hle
      by_cases hshort : (u₁.length : ℚ) ≤ (τ + 1) * c.length
      · exact hKc (by linarith)
      · obtain ⟨k, rfl⟩ := (hdich hsuf.isInfix hu₁u).resolve_left hshort
        rw [List.length_rotate] at hshort ⊢
        obtain ⟨w, rfl⟩ := hsuf
        have h1 : b.length ≤ u₁.length := by
          have : (b.length : ℚ) ≤ u₁.length := by
            have : (b.length : ℚ) ≤ (τ + 1) * b.length := by nlinarith
            linarith [not_le.mp hshort]
          exact_mod_cast this
        have h2 := join_frac hb0 h1 hv huc
        have h3 := hright y k₀ hy h2
        rw [List.length_append] at hK2; push_cast at hK2
        have : (0 : ℚ) ≤ w.length := by positivity
        linarith
    · -- `u₁` contains `v`
      obtain ⟨x, rfl⟩ := List.suffix_of_suffix_length_le (List.suffix_append X v) hu₁ hle
      have hx : x <:+ X := by
        obtain ⟨t', ht'⟩ := hu₁
        rw [← List.append_assoc] at ht'
        exact ⟨t', List.append_cancel_right ht'⟩
      have hvu : v <:+: x ++ v ++ y := ⟨x, y, rfl⟩
      obtain ⟨k₁, h1⟩ := hfrac hvu
      obtain ⟨k, rfl⟩ := eq_rotate_of_common hr hn hsc hR hb hc h1 hv (Or.inl hvlen)
      rw [List.length_rotate, List.length_append]; push_cast
      have h2 := hleft x k hx (huc.prefix (List.prefix_append _ _))
      obtain ⟨k₂, h3⟩ := hfrac (w := v ++ y) ⟨x, [], by simp only [List.append_assoc,
        List.append_nil]⟩
      rw [List.rotate_rotate] at h3
      have h4 := hright y _ hy h3
      linarith

/- Two continuations of a fractional power to the right are comparable. -/
private theorem comparable_right {b v y₁ y₂ : Word} {k₁ k₂ : ℕ} (hv : b.length ≤ v.length)
    (h1 : IsFracPowOf (v ++ y₁) (b.rotate k₁)) (h2 : IsFracPowOf (v ++ y₂) (b.rotate k₂))
    (hlen : y₁.length ≤ y₂.length) : y₁ <+: y₂ := by
  have e : b.rotate k₁ = b.rotate k₂ := by
    have p1 := prefix_of_frac (h1.prefix (List.prefix_append v y₁)) (by simpa using hv)
    have p2 := prefix_of_frac (h2.prefix (List.prefix_append v y₂)) (by simpa using hv)
    exact (List.prefix_of_prefix_length_le p1 p2 (by simp)).eq_of_length (by simp)
  obtain ⟨N₁, hN₁⟩ := h1
  obtain ⟨N₂, hN₂⟩ := h2
  rw [e] at hN₁
  refine (List.prefix_append_right_inj v).mp ?_
  exact List.prefix_of_prefix_length_le (hN₁.trans (wpow_prefix _ (le_max_left N₁ N₂)))
    (hN₂.trans (wpow_prefix _ (le_max_right N₁ N₂))) (by simp only [List.length_append]; omega)

/- The formal inverse of a rotation is a rotation of the formal inverse. -/
theorem exists_invRev_rotate (b : Word) (k : ℕ) :
    ∃ j, FreeGroup.invRev (b.rotate k) = (FreeGroup.invRev b).rotate j := by
  refine ⟨(FreeGroup.invRev (b.drop (k % b.length))).length, ?_⟩
  have h : FreeGroup.invRev b =
      FreeGroup.invRev (b.drop (k % b.length)) ++ FreeGroup.invRev (b.take (k % b.length)) := by
    rw [← FreeGroup.invRev_append, List.take_append_drop]
  rw [List.rotate_eq_drop_append_take_mod, FreeGroup.invRev_append, h,
    List.rotate_append_length_eq]

/- The inverse of a fractional power of a cyclic shift of `b` is one of a cyclic shift of
`b⁻¹`. -/
theorem frac_invRev {b u : Word} {k : ℕ} (h : IsFracPowOf u (b.rotate k)) :
    ∃ j, IsFracPowOf (FreeGroup.invRev u) ((FreeGroup.invRev b).rotate j) := by
  obtain ⟨j, hj⟩ := h.invRev
  obtain ⟨j', hj'⟩ := exists_invRev_rotate b k
  exact ⟨j' + j, by rw [← List.rotate_rotate, ← hj']; exact hj⟩

/- Two continuations of a fractional power to the left are comparable. -/
theorem comparable_left {b v x₁ x₂ : Word} {k₁ k₂ : ℕ} (hv : b.length ≤ v.length)
    (h1 : IsFracPowOf (x₁ ++ v) (b.rotate k₁)) (h2 : IsFracPowOf (x₂ ++ v) (b.rotate k₂))
    (hlen : x₁.length ≤ x₂.length) : x₁ <:+ x₂ := by
  obtain ⟨j₁, h1'⟩ := frac_invRev h1
  obtain ⟨j₂, h2'⟩ := frac_invRev h2
  rw [FreeGroup.invRev_append] at h1' h2'
  obtain ⟨t, ht⟩ := comparable_right (by simpa [FreeGroup.invRev_length] using hv) h1' h2'
    (by simpa [FreeGroup.invRev_length] using hlen)
  refine ⟨FreeGroup.invRev t, ?_⟩
  have := congrArg FreeGroup.invRev ht
  rwa [FreeGroup.invRev_append, FreeGroup.invRev_invRev, FreeGroup.invRev_invRev] at this

/- **The remainder has only short prolongations to the left**: in the situation of
`turn_of_maxOcc`, a prolongation of a remainder `v'` with at least one period into `L' D₃` has at
most `τ` periods. -/
theorem RootData.left_prolongation (H : D.RootData n r) (hr : 2 ≤ r) {a u L' R D₁ D₂ D₃ v' x : Word}
    {N m k : ℕ} (ha : a ∈ D.Root r) (hN : u <+: wpow a N) (h1 : τ * a.length ≤ u.length)
    (hA : L' ++ D₁ ++ u ++ R ∈ D.Can (r - 1)) (htri : D.CanTriangle n (r - 1) D₁ D₂ D₃)
    (hD : D₂ ++ v' <+: wpow (FreeGroup.invRev a) m) (hv' : a.length ≤ v'.length)
    (hx : x <:+ L' ++ D₃) (hxv : IsFracPowOf (x ++ v') ((FreeGroup.invRev a).rotate k)) :
    x.length ≤ τ * a.length := by
  have hr1 := H.ih (r - 1) (by omega) le_rfl
  have hR := H.roots r (by omega) le_rfl
  have hb := hR.inv a ha
  set b := FreeGroup.invRev a with hbdef
  have hblen : b.length = a.length := FreeGroup.invRev_length
  have hbp := hR.primitive b hb
  have hb0 : 0 < b.length := List.length_pos_iff.mpr hbp.2.1
  have hbnot : ∀ j, 1 ≤ j → j ≤ r - 1 → b ∉ D.Root j := fun j hj1 hj2 hj =>
    Set.disjoint_left.mp (hR.disjoint j (by omega)) hj hb
  set M := N + x.length with hM
  have hpat : x <:+ wpow b M ++ D₂ := by
    refine comparable_left (b := b) (k₂ := 0) (by omega) hxv ⟨M + m, ?_⟩ ?_
    · rw [List.rotate_zero, wpow_add b M m, List.append_assoc]
      exact (List.prefix_append_right_inj _).mpr hD
    · rw [List.length_append, wpow_length]
      have : M ≤ M * b.length := Nat.le_mul_of_pos_right _ hb0
      omega
  have hu : FreeGroup.invRev u <:+ wpow b M := by
    obtain ⟨t, ht⟩ := hN
    have h2 : FreeGroup.invRev u <:+ wpow b N := by
      refine ⟨FreeGroup.invRev t, ?_⟩
      rw [← FreeGroup.invRev_append, ht, invRev_wpow]
    refine h2.trans ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (Nat.le_add_right N x.length)
    rw [hM, hd, wpow_add]; exact List.suffix_append _ _
  have := length_lt_of_left_prolongation (fun j hj1 hj2 => H.ih j hj1 hj2) hr1 hA htri hbp hbnot hu
    (by rwa [hblen]) (M := M + m) (by
      rw [wpow_add b M m]
      exact ((List.prefix_append_right_inj _).mpr ((List.prefix_append D₂ v').trans hD)).isInfix)
    hx hpat
  rw [hblen] at this
  exact this.le

/- A fractional power `u` of `a` is a suffix of a power of the cyclic shift of `a` that starts
where `u` ends. -/
private theorem suffix_of_frac {a u : Word} (ha : a ≠ []) (h : IsFracPowOf u a) :
    ∃ m, u <:+ wpow (a.rotate u.length) m := by
  have ha0 : 0 < a.length := List.length_pos_iff.mpr ha
  obtain ⟨N, hN⟩ := h
  have h1 : u <+: a ++ u := by
    refine List.prefix_of_prefix_length_le (l₃ := wpow a (N + 1))
      (hN.trans (wpow_prefix a (Nat.le_succ N))) ?_ (by rw [List.length_append]; omega)
    rw [wpow_succ']; exact (List.prefix_append_right_inj a).mpr hN
  have h2 := append_eq_append_rotate ha h1
  have h3 : ∀ m, wpow a m ++ u = u ++ wpow (a.rotate u.length) m := by
    intro m
    induction m with
    | zero => simp [wpow]
    | succ m ih =>
      rw [wpow_succ', List.append_assoc, ih, ← List.append_assoc, h2, wpow_succ', List.append_assoc]
  refine ⟨u.length, List.suffix_of_suffix_length_le (h3 u.length ▸ List.suffix_append _ _)
    (List.suffix_append _ _) ?_⟩
  rw [wpow_length, List.length_rotate]
  exact Nat.le_mul_of_pos_right _ ha0

/- **The remainder has only short prolongations to the right**, from the left version for the
inverse word. -/
theorem RootData.right_prolongation (H : D.RootData n r) (hr : 2 ≤ r)
    {a u L R' E₁ E₂ E₃ v' y : Word} {k k' : ℕ} (ha : a ∈ D.Root r)
    (hu : IsFracPowOf (u ++ (FreeGroup.invRev E₁ ++ FreeGroup.invRev v')) (a.rotate k'))
    (h1 : τ * a.length ≤ u.length) (hA : L ++ u ++ E₂ ++ R' ∈ D.Can (r - 1))
    (htri : D.CanTriangle n (r - 1) E₁ E₂ E₃) (hv' : a.length ≤ v'.length)
    (hy : y <+: E₃ ++ R') (hvy : IsFracPowOf (v' ++ y) ((FreeGroup.invRev a).rotate k)) :
    y.length ≤ τ * a.length := by
  have hr1 := H.ih (r - 1) (by omega) le_rfl
  have hR := H.roots r (by omega) le_rfl
  have hinv : ∀ W : Word, FreeGroup.invRev (FreeGroup.invRev W) = W := fun W =>
    FreeGroup.invRev_invRev
  have ha' := hR.rotate a ha k'
  -- the cyclic shift `d` of `a` at the end of `u`
  set d := (a.rotate k').rotate u.length with hd
  have hdR : d ∈ D.Root r := hR.rotate _ ha' _
  have hdlen : d.length = a.length := by rw [hd, List.length_rotate, List.length_rotate]
  obtain ⟨N, hN⟩ := hu
  obtain ⟨m, hm⟩ := isFracPowOf_rotate_of_prefix hN
  obtain ⟨M, hM⟩ := suffix_of_frac (hR.primitive _ ha').2.1 ⟨N, (List.prefix_append u _).trans hN⟩
  have hu' : FreeGroup.invRev u <+: wpow (FreeGroup.invRev d) M := by
    obtain ⟨t, ht⟩ := hM
    refine ⟨FreeGroup.invRev t, ?_⟩
    rw [← FreeGroup.invRev_append, ht, invRev_wpow]
  obtain ⟨j, hj⟩ := frac_invRev hvy
  rw [hinv, FreeGroup.invRev_append] at hj
  obtain ⟨l, hl⟩ := exists_rotate_rotate a (k' + u.length) j
  rw [← List.rotate_rotate a k' u.length] at hl
  have hA' : FreeGroup.invRev R' ++ FreeGroup.invRev E₂ ++ FreeGroup.invRev u ++
      FreeGroup.invRev L ∈ D.Can (r - 1) := by
    have := invRev_mem_Can H.base H.ih hr1 hA
    simpa only [FreeGroup.invRev_append, List.append_assoc] using this
  have := H.left_prolongation hr (a := FreeGroup.invRev d) (u := FreeGroup.invRev u) (k := l)
    (m := m) (hR.inv d hdR) hu'
    (by rwa [FreeGroup.invRev_length, FreeGroup.invRev_length, hdlen]) hA'
    (canTriangle_invRev H.ih htri) (by rw [hinv]; exact hm)
    (by rwa [FreeGroup.invRev_length, FreeGroup.invRev_length, hdlen])
    (x := FreeGroup.invRev y) (by
      obtain ⟨t, ht⟩ := hy
      exact ⟨FreeGroup.invRev t, by rw [← FreeGroup.invRev_append, ht, FreeGroup.invRev_append]⟩)
    (by rw [hinv, ← hd] at *; rw [hl]; exact hj)
  rwa [FreeGroup.invRev_length, FreeGroup.invRev_length, hdlen] at this

end MathlibExt.GroupTheory.FreeBurnside.Internal.Data
