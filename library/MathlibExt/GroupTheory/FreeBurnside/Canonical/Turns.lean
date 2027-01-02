/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Canonical.Product
import Mathlib.Tactic

/-!
# Turns of rank `r`

Maximal occurrences of fractional powers of rank `r` in canonical words of rank `r - 1`, their
complements, and the turn that replaces an occurrence by its complement and takes the canonical
form of rank `r - 1` (Atkarskaya, Rips and Tent, arXiv:2303.15997v5, Section 4.4).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal

/- The join condition of `reduce_append_cancel` for a right factor `L⁻¹`: it holds when the last
letter of `P` differs from the last letter of `L` (the occurrence cannot be prolonged). -/
private theorem join_invRev_of_ne {P L : Word} (h : ∀ x ∈ P.getLast?, ∀ y ∈ L.getLast?, x ≠ y) :
    ∀ x ∈ P.getLast?, ∀ y ∈ (FreeGroup.invRev L).head?, x.1 = y.1 → x.2 = y.2 := by
  intro x hx y hy h1
  have hy' : y ∈ (L.getLast?).map fun l : Letter => (l.1, !l.2) := by
    rw [List.head?_eq_getLast?_reverse] at hy
    simpa [FreeGroup.invRev, List.getLast?_map] using hy
  obtain ⟨z, hz, rfl⟩ := Option.mem_map.mp hy'
  by_contra h2
  apply h x hx z hz
  refine Prod.ext h1 ?_
  revert h2
  cases x.2 <;> cases z.2 <;> simp

/- The complement of an occurrence `a ^ k a₁` with `k < n` and `a = a₁ a₂` is
`(a₂ a ^ (n - k - 1))⁻¹`. -/
theorem complement_of_lt (n : ℕ) {a a₁ a₂ : Word} (ha : FreeGroup.IsCyclicallyReduced a)
    (ha12 : a = a₁ ++ a₂) {k : ℕ} (hk : k < n) :
    Data.complement n a (wpow a k ++ a₁) = FreeGroup.invRev (a₂ ++ wpow a (n - k - 1)) := by
  have hred : FreeGroup.IsReduced (FreeGroup.invRev (a₂ ++ wpow a (n - k - 1))) := by
    have h1 : FreeGroup.IsReduced (wpow a (n - k)) :=
      (FreeGroup.IsCyclicallyReduced.flatten_replicate ha _).isReduced
    have h2 : FreeGroup.IsReduced (a₂ ++ wpow a (n - k - 1)) := by
      refine h1.infix ⟨a₁, [], ?_⟩
      rw [show n - k = 1 + (n - k - 1) by omega, Data.wpow_add,
        show wpow a 1 = a by simp [wpow], ha12]
      simp
    rw [FreeGroup.isReduced_iff_reduce_eq, FreeGroup.reduce_invRev,
      FreeGroup.isReduced_iff_reduce_eq.mp h2]
  rw [Data.complement, wmul, ← hred.reduce_eq]
  apply FreeGroup.reduce.sound
  have e : wpow a n = wpow a k ++ (a₁ ++ a₂) ++ wpow a (n - k - 1) := by
    rw [← ha12, show wpow a n = wpow a (k + 1 + (n - k - 1)) by congr 1; omega,
      Data.wpow_add, Data.wpow_add, show wpow a 1 = a by simp [wpow]]
  rw [e]
  simp only [FreeGroup.invRev_append, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
  group

/- The join condition of `reduce_append_cancel` for a left factor ending with `a₂⁻¹`: it holds
when the first letter of `R` differs from the first letter of `a₂`. -/
private theorem join_of_head_ne {P a₂ R : Word} (ha₂ : a₂ ≠ [])
    (h : ∀ x ∈ a₂.head?, ∀ y ∈ R.head?, x ≠ y) :
    ∀ x ∈ (P ++ FreeGroup.invRev a₂).getLast?, ∀ y ∈ R.head?, x.1 = y.1 → x.2 = y.2 := by
  intro x hx y hy h1
  obtain ⟨c, a₂', rfl⟩ := List.exists_cons_of_ne_nil ha₂
  have hx' : x = (c.1, !c.2) := by
    rw [FreeGroup.invRev_cons, ← List.append_assoc, List.getLast?_append_of_ne_nil _
      (by simp [FreeGroup.invRev])] at hx
    simpa [FreeGroup.invRev] using hx.symm
  subst hx'
  by_contra h2
  apply h c (by simp) y hy
  refine Prod.ext h1 ?_
  revert h2
  cases c.2 <;> cases y.2 <;> simp

/- A suffix of a power of `a` is a suffix of `a` followed by a power of `a`. -/
theorem exists_suffix_wpow {a w : Word} {m : ℕ} (hw : w <:+ wpow a m) :
    ∃ a₂ j, a₂ <:+ a ∧ w = a₂ ++ wpow a j := by
  induction m generalizing w with
  | zero =>
    have : w = [] := by simpa [wpow] using hw
    exact ⟨[], 0, List.nil_suffix, by simp [this, wpow]⟩
  | succ m ih =>
    have e : wpow a (m + 1) = a ++ wpow a m := by
      rw [wpow, List.replicate_succ, List.flatten_cons, ← wpow]
    rw [e] at hw
    rcases Nat.lt_or_ge (wpow a m).length w.length with hlt | hle
    · obtain ⟨t, ht⟩ := hw
      have hsplit := List.append_eq_append_iff.mp ht
      rcases hsplit with ⟨c, hac, hc⟩ | ⟨c, -, hc⟩
      · -- `w = c ++ wpow a m` with `c` a suffix of `a`
        exact ⟨c, m, ⟨t, hac.symm⟩, hc⟩
      · -- `t = a ++ c`: then `w` is a suffix of `wpow a m`, contradiction with the length
        have := congrArg List.length hc
        simp only [List.length_append] at this
        omega
    · obtain ⟨a₂, j, ha₂, hw'⟩ :=
        ih (List.suffix_of_suffix_length_le hw (List.suffix_append _ _) hle)
      exact ⟨a₂, j, ha₂, hw'⟩

namespace Data

variable {D : Data} {n : ℕ}

/- The canonical form of rank `i` of a power `a ^ m` (`m ≥ 4 τ`) inside a canonical word is
`Y a ^ (m - 2 τ) X`, and that of `a ^ (-m)` is `X⁻¹ a ^ (-(m - 2 τ)) Y⁻¹`. -/
private theorem can_wpow_eq (hb : D.Base) {i : ℕ} (hih : ∀ j, 1 ≤ j → j ≤ i → D.IH n j)
    (h : D.IH n i) {a L R X Y L₀ R₀ : Word} {N N' m : ℕ} (hN : 2 * τ ≤ N) (hN' : 2 * τ ≤ N')
    (hm : 4 * τ ≤ m) (ha : Primitive a) (hnot : ∀ j, 1 ≤ j → j ≤ i → a ∉ D.Root j)
    (hcanLN : D.can i (L ++ wpow a N) = L ++ wpow a (N - τ) ++ X) (hX : D.Equiv n i X (wpow a τ))
    (hcanNR : D.can i (wpow a N' ++ R) = Y ++ wpow a (N' - τ) ++ R)
    (hY : D.Equiv n i Y (wpow a τ)) (hW : L₀ ++ wpow a m ++ R₀ ∈ D.Can i) :
    D.can i (wpow a m) = Y ++ wpow a (m - 2 * τ) ++ X ∧
      D.can i (FreeGroup.invRev (wpow a m)) =
        FreeGroup.invRev X ++ wpow (FreeGroup.invRev a) (m - 2 * τ) ++ FreeGroup.invRev Y := by
  have e : wpow a m = wpow a (2 * τ) ++ [] ++ wpow a (m - 2 * τ) := by
    rw [List.append_nil, ← wpow_add, Nat.add_sub_cancel' (by omega)]
  have hW' : L₀ ++ wpow a (2 * τ) ++ [] ++ wpow a (m - 2 * τ) ++ R₀ ∈ D.Can i := by
    rw [e] at hW; simpa only [List.append_assoc] using hW
  have h1 := can_middle_wpow_eq hb hih h hN hN' le_rfl (by omega) ha hnot hcanLN hX hcanNR hY hW'
  have h2 : D.can i (wpow a m) = Y ++ wpow a (m - 2 * τ) ++ X := by
    rw [e, h1, List.append_nil, List.append_assoc Y, ← wpow_add]
    congr 3
    omega
  refine ⟨h2, ?_⟩
  rw [h.can_inv, h2]
  simp [FreeGroup.invRev_append, invRev_wpow, List.append_assoc]

/- First half of the turn computation (their proof of Lemma 4.25): the canonical form of rank
`r - 1` of `L a ^ (N + τ) · a ^ (-m)`, for `m ≥ N + 2 τ + 1` and an occurrence that cannot be
prolonged to the left of `L`, is `L̃ D₃ R'` with `L = L̃ D₁` and
`D₂ R' = (Y a ^ (m - 2 τ - N - 1) a)⁻¹` for a canonical triangle `(D₁, D₂, D₃)` of rank `r - 1`. -/
theorem can_mul_invRev_wpow (hb : D.Base) {r : ℕ} (hr : 2 ≤ r)
    (hih : ∀ j, 1 ≤ j → j ≤ r - 1 → D.IH n j)
    (hdisj : ∀ j < r, Disjoint (D.Root j) (D.Root r)) (hprim : ∀ a ∈ D.Root r, Primitive a)
    {a L X Y Rr T L₀ R₀ : Word} {N m : ℕ} (ha : a ∈ D.Root r) (hN : 2 * τ ≤ N)
    (hm : N + 2 * τ + 1 ≤ m)
    (hcanL : D.can (r - 1) (L ++ wpow a (N + τ)) = L ++ wpow a N ++ X)
    (hX : D.Equiv n (r - 1) X (wpow a τ))
    (hcanR : D.can (r - 1) (wpow a (N + τ) ++ Rr) = Y ++ wpow a N ++ Rr)
    (hY : D.Equiv n (r - 1) Y (wpow a τ))
    (hWL : L ++ wpow a (N + τ) ++ T ∈ D.Can (r - 1))
    (hWm : L₀ ++ wpow a m ++ R₀ ∈ D.Can (r - 1))
    (hmax : ∀ x ∈ a.getLast?, ∀ y ∈ L.getLast?, x ≠ y) :
    ∃ Lt D₁ D₂ D₃ R', D.CanTriangle n (r - 1) D₁ D₂ D₃ ∧ L = Lt ++ D₁ ∧
      D₂ ++ R' = FreeGroup.invRev (Y ++ wpow a (m - 2 * τ - N - 1) ++ a) ∧
      D.can (r - 1) (L ++ wpow a (N + τ) ++ FreeGroup.invRev (wpow a m)) = Lt ++ D₃ ++ R' := by
  have h := hih (r - 1) (by omega) le_rfl
  have hap := hprim a ha
  have hnot : ∀ j, 1 ≤ j → j ≤ r - 1 → a ∉ D.Root j := fun j _ hj haj =>
    Set.disjoint_left.mp (hdisj j (by omega)) haj ha
  have hcanL' : D.can (r - 1) (L ++ wpow a (N + τ)) = L ++ wpow a (N + τ - τ) ++ X := by
    rw [Nat.add_sub_cancel]; exact hcanL
  have hcanR' : D.can (r - 1) (wpow a (N + τ) ++ Rr) = Y ++ wpow a (N + τ - τ) ++ Rr := by
    rw [Nat.add_sub_cancel]; exact hcanR
  obtain ⟨-, hZ₂⟩ := can_wpow_eq hb hih h (by omega : 2 * τ ≤ N + τ) (by omega : 2 * τ ≤ N + τ)
    (by omega : 4 * τ ≤ m) hap hnot hcanL' hX hcanR' hY hWm
  -- the product of the two canonical factors
  have hprod : D.can (r - 1) (L ++ wpow a (N + τ) ++ FreeGroup.invRev (wpow a m)) =
      D.can (r - 1) (L ++ wpow a N ++
        (FreeGroup.invRev ([] ++ wpow a (m - 2 * τ)) ++ FreeGroup.invRev Y)) := by
    rw [← can_append_can hb hih h, hcanL, hZ₂]
    apply (h.equiv_iff _ _).mp
    unfold Equiv
    simp only [List.nil_append, invRev_wpow, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    rw [show FreeGroup.mk (wpow (FreeGroup.invRev a) (m - 2 * τ)) =
      (FreeGroup.mk (wpow a (m - 2 * τ)))⁻¹ by rw [FreeGroup.inv_mk, invRev_wpow]]
    convert (D.N n (r - 1)).one_mem using 1
    group
  -- the right factor's power lies in a canonical word
  have hWY : Y ++ [] ++ wpow a (m - 2 * τ) ++ Rr ∈ D.Can (r - 1) := by
    have h1 : Y ++ wpow a N ++ Rr ∈ D.Can (r - 1) := by
      rw [← hcanR]; exact can_mem hb _ hih _
    simpa using mem_Can_wpow h (by omega : τ ≤ N) (by omega : τ ≤ m - 2 * τ) hap hnot h1
  have hWL' : L ++ wpow a N ++ (wpow a τ ++ T) ∈ D.Can (r - 1) := by
    rw [wpow_add] at hWL; simpa only [List.append_assoc] using hWL
  have ha0 : a ≠ [] := hap.2.1
  have hlast : (Y ++ [] ++ wpow a (m - 2 * τ - N - 1) ++ a).getLast? = a.getLast? := by
    rw [List.getLast?_append_of_ne_nil _ ha0]
  obtain ⟨Lt, D₁, D₂, D₃, R', htri, hL, hD, hcan⟩ :=
    product_preparation_left hb hr hih hdisj hprim ha hN (by omega : N + 1 ≤ m - 2 * τ) hWL' hWY
      (join_invRev_of_ne (by rw [hlast]; exact hmax))
  refine ⟨Lt, D₁, D₂, D₃, R', htri, hL, ?_, ?_⟩
  · rw [hD, List.append_nil]
  · rw [hprod, hcan]

/- A prefix of a power of a primitive word `a` that is no root of rank `≤ i`, without `τ`-th
powers of such words, is shorter than `a ^ τ`. -/
theorem length_lt_of_prefix_wpow {i : ℕ} {a W : Word} {N : ℕ} (hW : D.FreeModRank τ i W)
    (ha : Primitive a) (hnot : ∀ j, 1 ≤ j → j ≤ i → a ∉ D.Root j) (hpre : W <+: wpow a N) :
    W.length < τ * a.length := by
  by_contra hle
  push Not at hle
  have hN : τ ≤ N := by
    have := hpre.length_le
    rw [wpow_length] at this
    by_contra h
    push Not at h
    have : N * a.length < τ * a.length :=
      Nat.mul_lt_mul_of_pos_right h (List.length_pos_iff.mpr ha.2.1)
    omega
  exact hW a ha hnot (List.prefix_of_prefix_length_le (wpow_prefix a hN) hpre
    (by rw [wpow_length]; exact hle)).isInfix

/- Words equal in the free group are equivalent modulo every rank. -/
theorem equiv_of_mk_eq {i : ℕ} {A B : Word} (h : FreeGroup.mk A = FreeGroup.mk B) :
    D.Equiv n i A B := by
  unfold Equiv
  rw [h, mul_inv_cancel]
  exact (D.N n i).one_mem

/- **Turns of type 2** (their Lemma 4.25 (ii), for `τ ≤ k`, `k + 2 τ + 1 ≤ n`): turning a maximal
occurrence `a ^ k a₁` (`a = a₁ a₂`, `a₂ ≠ []`) of rank `r` in a canonical word `L a ^ k a₁ R` of
rank `r - 1` gives `L' D₃ v' E₃ R'`, where `L = L' D₁`, `R = E₂ R'`, the complement is
`v = D₂ v' E₁`, `(D₁, D₂, D₃)` and `(E₁, E₂, E₃)` are canonical triangles of rank `r - 1`, and
`|v'| > |v| - 2 τ |a|`. -/
theorem turn_type_two (hb : D.Base) {r : ℕ} (hr : 2 ≤ r)
    (hih : ∀ j, 1 ≤ j → j ≤ r - 1 → D.IH n j)
    (hdisj : ∀ j < r, Disjoint (D.Root j) (D.Root r)) (hprim : ∀ a ∈ D.Root r, Primitive a)
    (hinv : ∀ a ∈ D.Root r, FreeGroup.invRev a ∈ D.Root r)
    {a a₁ a₂ L R : Word} {k : ℕ} (ha : a ∈ D.Root r) (ha12 : a = a₁ ++ a₂) (ha₂ : a₂ ≠ [])
    (hk : τ ≤ k) (hkn : k + 2 * τ + 1 ≤ n)
    (hA : L ++ (wpow a k ++ a₁) ++ R ∈ D.Can (r - 1))
    (hmaxL : ∀ x ∈ a.getLast?, ∀ y ∈ L.getLast?, x ≠ y)
    (hmaxR : ∀ x ∈ a₂.head?, ∀ y ∈ R.head?, x ≠ y) :
    ∃ L' R' D₁ D₂ D₃ E₁ E₂ E₃ v', D.CanTriangle n (r - 1) D₁ D₂ D₃ ∧
      D.CanTriangle n (r - 1) E₁ E₂ E₃ ∧ L = L' ++ D₁ ∧ R = E₂ ++ R' ∧
      Data.complement n a (wpow a k ++ a₁) = D₂ ++ v' ++ E₁ ∧
      D.turn n r a L (wpow a k ++ a₁) R = L' ++ D₃ ++ v' ++ E₃ ++ R' ∧
      (Data.complement n a (wpow a k ++ a₁)).length < v'.length + 2 * τ * a.length := by
  have h := hih (r - 1) (by omega) le_rfl
  have hap := hprim a ha
  have hnot : ∀ j, 1 ≤ j → j ≤ r - 1 → a ∉ D.Root j := fun j _ hj haj =>
    Set.disjoint_left.mp (hdisj j (by omega)) haj ha
  set b := FreeGroup.invRev a with hbdef
  have hbr : b ∈ D.Root r := hinv a ha
  have hbp : Primitive b := primitive_invRev hap
  have hbnot : ∀ j, 1 ≤ j → j ≤ r - 1 → b ∉ D.Root j := fun j _ hj hbj =>
    Set.disjoint_left.mp (hdisj j (by omega)) hbj hbr
  have hblen : b.length = a.length := by simp [hbdef, FreeGroup.invRev]
  have hτ : τ = 15 := rfl
  set N := 2 * τ with hNdef
  set m := 2 * N + 2 * τ + n - k with hmdef
  -- pumped canonical words
  have hAk : L ++ wpow a k ++ (a₁ ++ R) ∈ D.Can (r - 1) := by
    simpa only [List.append_assoc] using hA
  have hWL : L ++ wpow a (N + τ) ++ (a₁ ++ R) ∈ D.Can (r - 1) :=
    mem_Can_wpow h hk (by omega) hap hnot hAk
  have hWm : L ++ wpow a m ++ (a₁ ++ R) ∈ D.Can (r - 1) :=
    mem_Can_wpow h hk (by omega) hap hnot hAk
  -- the outer canonical factors
  obtain ⟨X, hX, hXeq⟩ := exists_can_prefix_wpow h (by omega : τ ≤ N + τ) hap hnot hWL
  rw [Nat.add_sub_cancel] at hX
  obtain ⟨Y, hY, hYeq⟩ := exists_can_suffix_wpow hb hih h (by omega : τ ≤ N + τ) hap hnot hWL
  rw [Nat.add_sub_cancel] at hY
  -- first half
  obtain ⟨Lt, D₁, D₂, D₃, R', htriD, hLD, hDR, hZ⟩ :=
    can_mul_invRev_wpow hb hr hih hdisj hprim ha (by omega : 2 * τ ≤ N)
      (by omega : N + 2 * τ + 1 ≤ m) hX hXeq hY hYeq hWL hWm hmaxL
  set P1 := m - 2 * τ - N with hP1
  have hP1v : P1 = N + n - k := by omega
  -- the right part of the first triangle
  have hDR' : D₂ ++ R' = wpow b P1 ++ FreeGroup.invRev Y := by
    rw [hDR]
    have e : wpow b P1 = b ++ wpow b (P1 - 1) := by
      rw [show P1 = 1 + (P1 - 1) by omega, wpow_add, show wpow b 1 = b by simp [wpow]]
      simp
    rw [e]
    simp only [FreeGroup.invRev_append, invRev_wpow, hbdef, List.append_assoc]
  have hD₂pre : D₂ <+: wpow b P1 := by
    have h1 : D₂ <+: wpow b P1 ++ FreeGroup.invRev Y := ⟨R', hDR'⟩
    rcases Nat.lt_or_ge (wpow b P1).length D₂.length with hlt | hle
    · exfalso
      have h2 : wpow b P1 <+: D₂ :=
        List.prefix_of_prefix_length_le (List.prefix_append _ _) h1 hlt.le
      exact htriD.2.1 b hbp hbnot ((wpow_prefix b (by omega : τ ≤ P1)).trans h2).isInfix
    · exact List.prefix_of_prefix_length_le h1 (List.prefix_append _ _) hle
  have hD₂len := length_lt_of_prefix_wpow htriD.2.1 hbp hbnot hD₂pre
  obtain ⟨v₀, hv₀⟩ := hD₂pre
  have hR' : R' = v₀ ++ FreeGroup.invRev Y := by
    have : D₂ ++ R' = D₂ ++ (v₀ ++ FreeGroup.invRev Y) := by
      rw [hDR', ← hv₀, List.append_assoc]
    exact List.append_cancel_left this
  obtain ⟨b₂, j, hb₂, hv₀j⟩ := exists_suffix_wpow (⟨D₂, hv₀⟩ : v₀ <:+ wpow b P1)
  have hjlen : P1 - τ ≤ j := by
    have h1 := congrArg List.length hv₀
    have h2 := congrArg List.length hv₀j
    rw [List.length_append, wpow_length] at h1
    rw [List.length_append, wpow_length] at h2
    have h3 := hb₂.length_le
    have h5 : P1 * b.length < (τ + 1 + j) * b.length := by
      rw [add_mul, add_mul, one_mul]
      omega
    have := Nat.lt_of_mul_lt_mul_right h5
    omega
  -- the second product: left factor
  set L₀' := Lt ++ D₃ ++ b₂ with hL₀'
  have hZmem : Lt ++ D₃ ++ R' ∈ D.Can (r - 1) := by rw [← hZ]; exact can_mem hb _ hih _
  have hW₁' : L₀' ++ wpow b j ++ FreeGroup.invRev Y ∈ D.Can (r - 1) := by
    rw [hR', hv₀j] at hZmem; simpa only [hL₀', List.append_assoc] using hZmem
  -- the second product: right factor, the inverse of `Z₃`
  have hZ₃mem : Y ++ wpow a N ++ (a₁ ++ R) ∈ D.Can (r - 1) := by
    rw [← hY]; exact can_mem hb _ hih _
  have hW₂' : FreeGroup.invRev R ++ FreeGroup.invRev a₁ ++ wpow b N ++ FreeGroup.invRev Y ∈
      D.Can (r - 1) := by
    have := invRev_mem_Can hb hih h hZ₃mem
    simpa [FreeGroup.invRev_append, invRev_wpow, hbdef, List.append_assoc] using this
  have hb12 : b = FreeGroup.invRev a₂ ++ FreeGroup.invRev a₁ := by
    rw [hbdef, ha12, FreeGroup.invRev_append]
  have hjoin2 := join_of_head_ne (P := L₀' ++ wpow b (j - N - 1)) ha₂ hmaxR
  obtain ⟨Lt'', E₁, E₂, E₃, R'', htriE, hLE, hRE, hcan2⟩ :=
    product_preparation (a := b) (a₁ := FreeGroup.invRev a₂) (a₃ := FreeGroup.invRev a₁)
      (L₀ := L₀') (Rinv := FreeGroup.invRev R) (M := j) (K := N) (T := FreeGroup.invRev Y)
      (T' := FreeGroup.invRev Y) hb hr hih hdisj hprim hbr hb12 (by omega : 2 * τ ≤ N)
      (by omega : N + 1 ≤ j) hW₁' hW₂' (by rw [FreeGroup.invRev_invRev]; exact hjoin2)
  rw [FreeGroup.invRev_invRev] at hRE hcan2
  -- the bound on what the second triangle eats
  set Q := b₂ ++ wpow b (j - N - 1) ++ FreeGroup.invRev a₂ with hQdef
  have hQ : Q <:+: wpow b (j - N + 1) := by
    obtain ⟨b', hb'⟩ := hb₂
    have e1 : wpow b (j - N + 1) = b ++ wpow b (j - N - 1) ++ b := by
      rw [show j - N + 1 = 1 + (j - N - 1) + 1 by omega, wpow_add, wpow_add,
        show wpow b 1 = b by simp [wpow]]
    have e2 : b' ++ Q ++ FreeGroup.invRev a₁ = b ++ wpow b (j - N - 1) ++ b := by
      calc b' ++ Q ++ FreeGroup.invRev a₁ = (b' ++ b₂) ++ wpow b (j - N - 1) ++
            (FreeGroup.invRev a₂ ++ FreeGroup.invRev a₁) := by
              simp only [hQdef, List.append_assoc]
        _ = b ++ wpow b (j - N - 1) ++ b := by rw [hb', ← hb12]
    exact ⟨b', FreeGroup.invRev a₁, e2.trans e1.symm⟩
  have hQlen : τ * b.length ≤ Q.length := by
    rw [hQdef, List.length_append, List.length_append, wpow_length]
    have : τ * b.length ≤ (j - N - 1) * b.length := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨w₀, hLt'', hw₀Q, hw₀len⟩ := exists_prefix_of_triangle (i := r - 1) (m := j - N + 1)
    hih hbp hbnot htriE (L₀ := Lt ++ D₃) (Q := Q)
    (by rw [hLE]; simp only [hL₀', hQdef, List.append_assoc]) hQ hQlen
  have hQw : Q = w₀ ++ E₁ := by
    have h1 : (Lt ++ D₃) ++ Q = Lt'' ++ E₁ := by
      rw [hLE]; simp only [hL₀', hQdef, List.append_assoc]
    rw [hLt''] at h1
    have h2 : (Lt ++ D₃) ++ Q = (Lt ++ D₃) ++ (w₀ ++ E₁) := by rw [h1, List.append_assoc]
    exact List.append_cancel_left h2
  -- the complement is `D₂ w₀ E₁`
  have hv : Data.complement n a (wpow a k ++ a₁) =
      wpow b (n - k - 1) ++ FreeGroup.invRev a₂ := by
    rw [complement_of_lt n hap.1 ha12 (by omega)]
    simp [FreeGroup.invRev_append, invRev_wpow, hbdef]
  have hD₂Q : D₂ ++ Q = wpow b (n - k - 1) ++ FreeGroup.invRev a₂ := by
    have e1 : wpow b j = wpow b (j - N - 1) ++ wpow b (N + 1) := by
      rw [← wpow_add]; congr 1; omega
    have e2 : wpow b P1 = wpow b (n - k - 1) ++ wpow b (N + 1) := by
      rw [← wpow_add]; congr 1; omega
    have e3 : (D₂ ++ b₂ ++ wpow b (j - N - 1)) ++ wpow b (N + 1) =
        wpow b (n - k - 1) ++ wpow b (N + 1) := by
      rw [← e2, ← hv₀, hv₀j, e1]
      simp only [List.append_assoc]
    have h3 := List.append_cancel_right e3
    rw [hQdef, ← h3]
    simp only [List.append_assoc]
  refine ⟨Lt, R'', D₁, D₂, D₃, E₁, E₂, E₃, w₀, htriD, htriE, hLD, hRE, ?_, ?_, ?_⟩
  · rw [hv, ← hD₂Q, hQw]
    simp only [List.append_assoc]
  · -- the turn, as a product of the canonical factors
    have hmk : FreeGroup.mk (L ++ Data.complement n a (wpow a k ++ a₁) ++ R) =
        FreeGroup.mk (L ++ wpow a (N + τ) ++ FreeGroup.invRev (wpow a m) ++
          (wpow a (N + τ) ++ (a₁ ++ R))) := by
      rw [Data.complement, wmul]
      simp only [← FreeGroup.mul_mk, FreeGroup.reduce.self, ← FreeGroup.inv_mk, mk_wpow]
      have hm' : (m : ℤ) = 2 * (N + τ) + n - k := by
        rw [hmdef]; push_cast [Nat.cast_sub (by omega : k ≤ 2 * N + 2 * τ + n)]; ring
      simp only [← zpow_natCast, ← zpow_neg]
      have hpow : (FreeGroup.mk a) ^ (-(n : ℤ)) * (FreeGroup.mk a) ^ (k : ℤ) =
          (FreeGroup.mk a) ^ ((N + τ : ℕ) : ℤ) * (FreeGroup.mk a) ^ (-(m : ℤ)) *
            (FreeGroup.mk a) ^ ((N + τ : ℕ) : ℤ) := by
        rw [← zpow_add, ← zpow_add, ← zpow_add]; congr 1; push_cast; rw [hm']; ring
      calc FreeGroup.mk L * ((FreeGroup.mk a) ^ (-(n : ℤ)) * ((FreeGroup.mk a) ^ (k : ℤ) *
            FreeGroup.mk a₁)) * FreeGroup.mk R =
          FreeGroup.mk L * ((FreeGroup.mk a) ^ (-(n : ℤ)) * (FreeGroup.mk a) ^ (k : ℤ)) *
            FreeGroup.mk a₁ * FreeGroup.mk R := by simp only [mul_assoc]
        _ = _ := by rw [hpow]; simp only [mul_assoc]
    have hmk2 : FreeGroup.mk ((Lt ++ D₃ ++ R') ++ (Y ++ wpow a N ++ (a₁ ++ R))) =
        FreeGroup.mk (L₀' ++ wpow b j ++
          (FreeGroup.invRev (FreeGroup.invRev a₁ ++ wpow b N) ++ R)) := by
      rw [hR', hv₀j, hL₀', FreeGroup.invRev_append, FreeGroup.invRev_invRev, invRev_wpow,
        hbdef, FreeGroup.invRev_invRev]
      simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
      group
    rw [Data.turn, show r - 1 = r - 1 from rfl,
      (h.equiv_iff _ _).mp (equiv_of_mk_eq hmk), ← can_append_can hb hih h,
      show L ++ wpow a (N + τ) ++ FreeGroup.invRev (wpow a m) =
        L ++ wpow a (N + τ) ++ FreeGroup.invRev (wpow a m) from rfl, hZ, hY,
      (h.equiv_iff _ _).mp (equiv_of_mk_eq hmk2), hcan2, hLt'']
  · rw [hv, ← hD₂Q, List.length_append]
    have h1 : D₂.length < τ * a.length := by rw [← hblen]; exact hD₂len
    have h2 : Q.length < w₀.length + τ * a.length := by rw [← hblen]; exact hw₀len
    have h3 : 2 * τ * a.length = τ * a.length + τ * a.length := by ring
    rw [h3]
    omega

/- **Inverse turns** (their Lemma 4.33): if a canonical word `A = L u R` of rank `i` has
`L = L' D₁`, `R = E₂ R'` for canonical triangles `(D₁, D₂, D₃)` and `(E₁, E₂, E₃)` of rank `i`,
then for any word `X` equal in the free group to `D₂⁻¹ u E₁⁻¹`, the canonical form of rank `i` of
`L' D₃ X E₃ R'` is `A`. (With `X = ã ^ n · v'`, this says that turning the remainder back gives
`A`.) -/
theorem can_inverse_turn {i : ℕ} (h : D.IH n i) {L u R L' R' D₁ D₂ D₃ E₁ E₂ E₃ X : Word}
    (hA : L ++ u ++ R ∈ D.Can i) (htriD : D.CanTriangle n i D₁ D₂ D₃)
    (htriE : D.CanTriangle n i E₁ E₂ E₃) (hL : L = L' ++ D₁) (hR : R = E₂ ++ R')
    (hX : FreeGroup.mk X = (FreeGroup.mk D₂)⁻¹ * FreeGroup.mk u * (FreeGroup.mk E₁)⁻¹) :
    D.can i (L' ++ D₃ ++ X ++ E₃ ++ R') = L ++ u ++ R := by
  rw [← h.idempotent _ hA]
  apply (h.equiv_iff _ _).mp
  have hD : FreeGroup.mk D₁ * FreeGroup.mk D₂ * (FreeGroup.mk D₃)⁻¹ ∈ D.N n i := by
    have := htriD.2.2.2.1
    unfold Equiv at this
    rwa [← FreeGroup.mul_mk] at this
  have hE : FreeGroup.mk E₁ * FreeGroup.mk E₂ * (FreeGroup.mk E₃)⁻¹ ∈ D.N n i := by
    have := htriE.2.2.2.1
    unfold Equiv at this
    rwa [← FreeGroup.mul_mk] at this
  unfold Equiv
  -- `β = D₃ D₂⁻¹ D₁⁻¹` and `α = E₁⁻¹ E₃ E₂⁻¹` are trivial modulo rank `i`
  have hβ : FreeGroup.mk D₃ * (FreeGroup.mk D₂)⁻¹ * (FreeGroup.mk D₁)⁻¹ ∈ D.N n i := by
    have := (D.N n i).inv_mem hD
    convert this using 1
    group
  have hα : (FreeGroup.mk E₁)⁻¹ * FreeGroup.mk E₃ * (FreeGroup.mk E₂)⁻¹ ∈ D.N n i := by
    have := (N_normal i).conj_mem _ ((D.N n i).inv_mem hE) (FreeGroup.mk E₁)⁻¹
    convert this using 1
    group
  have hα' := (N_normal i).conj_mem _ hα
    (FreeGroup.mk L' * FreeGroup.mk D₃ * (FreeGroup.mk D₂)⁻¹ * FreeGroup.mk u)
  have hβ' := (N_normal i).conj_mem _ hβ (FreeGroup.mk L')
  have hprod := (D.N n i).mul_mem hα' hβ'
  rw [hL, hR]
  simp only [← FreeGroup.mul_mk, hX]
  convert hprod using 1
  group

/- A factor of a power of a primitive word `b` that is no root of rank `≤ i`, without `τ`-th
powers of such words, is shorter than `τ |b|`. -/
theorem length_lt_of_infix_wpow {i M : ℕ} (hih : ∀ j, 1 ≤ j → j ≤ i → D.IH n j) {b W : Word}
    (hbp : Primitive b) (hbnot : ∀ j, 1 ≤ j → j ≤ i → b ∉ D.Root j) (hW : D.FreeModRank τ i W)
    (hinf : W <:+: wpow b M) : W.length < τ * b.length := by
  by_contra hle
  push Not at hle
  have hlen : (W.take (τ * b.length)).length = τ * b.length := by
    rw [List.length_take]; omega
  obtain ⟨k, hk⟩ := eq_wpow_rotate_of_infix (by simp [τ])
    ((List.take_prefix _ _).isInfix.trans hinf) hlen
  refine hW (b.rotate k) (hbp.rotate k) (fun j hj1 hj2 hjk => hbnot j hj1 hj2
    (mem_root_of_rotate_mem (hih j hj1 hj2) hjk)) ?_
  rw [← hk]
  exact (List.take_prefix _ _).isInfix

/- **The prolongation of the remainder to the left is short** (their Lemma 4.35, left part). Let
`A = L' D₁ u R''` be canonical of rank `i`, `(D₁, D₂, D₃)` a canonical triangle of rank `i`, `b` a
primitive word that is no root of rank `≤ i`, `u⁻¹` a suffix of `b ^ N` with `|u| ≥ τ |b|`, and
`b ^ N D₂` a factor of a power of `b`. If a suffix `v₁` of `L' D₃` continues the pattern, i.e. is a
suffix of `b ^ N D₂`, then `|v₁| ≤ max |D₂| |D₃|`. -/
theorem length_le_of_left_prolongation {i : ℕ} (hih : ∀ j, 1 ≤ j → j ≤ i → D.IH n j)
    (h : D.IH n i) {L' D₁ D₂ D₃ u R'' v₁ b : Word} {N M : ℕ}
    (hA : L' ++ D₁ ++ u ++ R'' ∈ D.Can i) (htri : D.CanTriangle n i D₁ D₂ D₃)
    (hbp : Primitive b) (hbnot : ∀ j, 1 ≤ j → j ≤ i → b ∉ D.Root j)
    (hu : FreeGroup.invRev u <:+ wpow b N) (hulen : τ * b.length ≤ u.length)
    (hpatM : wpow b N ++ D₂ <:+: wpow b M) (hv₁ : v₁ <:+ L' ++ D₃)
    (hpat : v₁ <:+ wpow b N ++ D₂) : v₁.length ≤ max D₂.length D₃.length := by
  by_contra hgt
  push Not at hgt
  obtain ⟨hgt2, hgt3⟩ := max_lt_iff.mp hgt
  -- `v₁ = z₀ D₂` with `z₀` a suffix of `b ^ N`
  have hD₂v₁ : D₂ <:+ v₁ :=
    List.suffix_of_suffix_length_le (List.suffix_append _ _) hpat hgt2.le
  obtain ⟨z₀, hz₀⟩ := hD₂v₁
  have hz₀N : z₀ <:+ wpow b N := by
    obtain ⟨t, ht⟩ := hpat
    rw [← hz₀, ← List.append_assoc] at ht
    exact ⟨t, List.append_cancel_right ht⟩
  -- `D₃` is short
  have hD₃v₁ : D₃ <:+ v₁ :=
    List.suffix_of_suffix_length_le (List.suffix_append _ _) hv₁ hgt3.le
  have hD₃len : D₃.length < τ * b.length :=
    length_lt_of_infix_wpow hih hbp hbnot htri.2.2.1
      (hD₃v₁.isInfix.trans (hpat.isInfix.trans hpatM))
  -- choose `z`, a suffix of `u⁻¹`, with `z D₂` a suffix of `v₁` longer than `D₃`
  obtain ⟨z, hzu, hzz₀, hzlen⟩ : ∃ z, z <:+ FreeGroup.invRev u ∧ z <:+ z₀ ∧
      D₃.length < (z ++ D₂).length := by
    have hulen' : (FreeGroup.invRev u).length = u.length := by simp [FreeGroup.invRev]
    rcases Nat.lt_or_ge (FreeGroup.invRev u).length z₀.length with hlt | hle
    · refine ⟨FreeGroup.invRev u, List.suffix_refl _,
        List.suffix_of_suffix_length_le hu hz₀N hlt.le, ?_⟩
      rw [List.length_append, hulen']
      omega
    · refine ⟨z₀, List.suffix_of_suffix_length_le hz₀N hu hle, List.suffix_refl _, ?_⟩
      rw [hz₀]
      exact hgt3
  have hzD₂ : z ++ D₂ <:+ L' ++ D₃ := by
    obtain ⟨t, ht⟩ := hzz₀
    exact List.IsSuffix.trans ⟨t, by rw [← List.append_assoc, ht]⟩ (hz₀ ▸ hv₁)
  obtain ⟨z', hz'⟩ : D₃ <:+ z ++ D₂ :=
    List.suffix_of_suffix_length_le (List.suffix_append _ _) hzD₂ hzlen.le
  obtain ⟨L'', hL''⟩ := hzD₂
  have hL' : L' = L'' ++ z' := by
    have : L' ++ D₃ = (L'' ++ z') ++ D₃ := by rw [← hL'', ← hz', List.append_assoc]
    exact List.append_cancel_right this
  obtain ⟨y, hy⟩ := hzu
  -- the factor `z' D₁ z⁻¹` of `A` is trivial modulo rank `i`
  have hfac : z' ++ D₁ ++ FreeGroup.invRev z <:+: L' ++ D₁ ++ u ++ R'' := by
    have hu' : u = FreeGroup.invRev z ++ FreeGroup.invRev y := by
      rw [← FreeGroup.invRev_append, hy, FreeGroup.invRev_invRev]
    refine ⟨L'', FreeGroup.invRev y ++ R'', ?_⟩
    rw [hL', hu']
    simp only [List.append_assoc]
  have hne : z' ++ D₁ ++ FreeGroup.invRev z ≠ [] := by
    intro h0
    have := congrArg List.length h0
    have h2 := congrArg List.length hz'
    have h3 := hzlen
    simp only [List.length_append, List.length_nil] at this h2 h3
    omega
  apply h.nontrivial _ hA _ hfac hne
  have hD : FreeGroup.mk D₁ * FreeGroup.mk D₂ * (FreeGroup.mk D₃)⁻¹ ∈ D.N n i := by
    have := htri.2.2.2.1
    unfold Equiv at this
    rwa [← FreeGroup.mul_mk] at this
  have hz'eq : FreeGroup.mk z' * FreeGroup.mk D₃ = FreeGroup.mk z * FreeGroup.mk D₂ := by
    rw [FreeGroup.mul_mk, FreeGroup.mul_mk, hz']
  have hconj := (N_normal i).conj_mem _ hD (FreeGroup.mk z')
  have hz : FreeGroup.mk z = FreeGroup.mk z' * FreeGroup.mk D₃ * (FreeGroup.mk D₂)⁻¹ := by
    rw [hz'eq]; group
  simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, hz]
  convert hconj using 1
  group

/- Freeness modulo a rank passes to factors. -/
theorem FreeModRank.infix {α i : ℕ} {W W' : Word} (hW : D.FreeModRank α i W) (h : W' <:+: W) :
    D.FreeModRank α i W' :=
  fun a ha hnot hsub => hW a ha hnot (hsub.trans h)

/- **The left prolongation of the remainder has measure `< τ`** (their Lemma 4.35). -/
theorem length_lt_of_left_prolongation {i : ℕ} (hih : ∀ j, 1 ≤ j → j ≤ i → D.IH n j)
    (h : D.IH n i) {L' D₁ D₂ D₃ u R'' v₁ b : Word} {N M : ℕ}
    (hA : L' ++ D₁ ++ u ++ R'' ∈ D.Can i) (htri : D.CanTriangle n i D₁ D₂ D₃)
    (hbp : Primitive b) (hbnot : ∀ j, 1 ≤ j → j ≤ i → b ∉ D.Root j)
    (hu : FreeGroup.invRev u <:+ wpow b N) (hulen : τ * b.length ≤ u.length)
    (hpatM : wpow b N ++ D₂ <:+: wpow b M) (hv₁ : v₁ <:+ L' ++ D₃)
    (hpat : v₁ <:+ wpow b N ++ D₂) : v₁.length < τ * b.length := by
  have hle := length_le_of_left_prolongation hih h hA htri hbp hbnot hu hulen hpatM hv₁ hpat
  rcases le_total D₂.length D₃.length with h23 | h23
  · rw [max_eq_right h23] at hle
    have hsuf : v₁ <:+ D₃ := List.suffix_of_suffix_length_le hv₁ (List.suffix_append _ _) hle
    exact length_lt_of_infix_wpow hih hbp hbnot (htri.2.2.1.infix hsuf.isInfix)
      (hpat.isInfix.trans hpatM)
  · rw [max_eq_left h23] at hle
    have hD₂ : D₂.length < τ * b.length :=
      length_lt_of_infix_wpow hih hbp hbnot htri.2.1
        ((List.suffix_append _ _).isInfix.trans hpatM)
    omega

/- The inverse of a cyclically reduced word is cyclically reduced. -/
private theorem isCyclicallyReduced_invRev {a : Word} (ha : FreeGroup.IsCyclicallyReduced a) :
    FreeGroup.IsCyclicallyReduced (FreeGroup.invRev a) := by
  rw [isCyclicallyReduced_iff_isReduced_append_self, ← FreeGroup.invRev_append]
  have := isCyclicallyReduced_iff_isReduced_append_self.mp ha
  rw [FreeGroup.isReduced_iff_reduce_eq, FreeGroup.reduce_invRev,
    FreeGroup.isReduced_iff_reduce_eq.mp this]

/- Cyclically canonical words of rank `i ≥ 1` are closed under cyclic shifts (their Lemma 4.3 (2),
for primitive words). -/
private theorem cycl_rotate {i : ℕ} (hi : 1 ≤ i) (hih : ∀ j, 1 ≤ j → j ≤ i → D.IH n j)
    {x : Word} (hx : x ∈ D.Cycl i) (hxp : Primitive x) (k : ℕ) : x.rotate k ∈ D.Cycl i := by
  have hnot : ∀ j, 1 ≤ j → j ≤ i → x ∉ D.Root j := fun j hj1 hj2 =>
    not_mem_root_of_mem_cycl hi (fun k hk1 hk2 => (hih k hk1 hk2).root_primitive) hx hj1 hj2
  rcases hx with ⟨hcr, h0 | ⟨⟨W, hW, hxW⟩, -⟩⟩
  · omega
  refine ⟨IsCyclicallyReduced.rotate hcr k, Or.inr ⟨?_, x.rotate k, 1, hxp.rotate k,
    fun j hj1 hj2 hjk => hnot j hj1 hj2 (mem_root_of_rotate_mem (hih j hj1 hj2) hjk),
    by simp [wpow]⟩⟩
  obtain ⟨L, R, hLR⟩ := hxW
  have hW' : L ++ wpow x (τ + 1) ++ R ∈ D.Can i :=
    mem_Can_wpow (hih i hi le_rfl) le_rfl (by omega) hxp hnot (by rw [hLR]; exact hW)
  exact ⟨_, hW', (wpow_rotate_infix x k τ).trans ⟨L, R, rfl⟩⟩

/- Cyclically canonical words of rank `i ≥ 1` are closed under inverses (their Lemma 4.3 (2),
for primitive words). -/
private theorem cycl_invRev (hb : D.Base) {i : ℕ} (hi : 1 ≤ i) (hih : ∀ j, 1 ≤ j → j ≤ i → D.IH n j)
    {x : Word} (hx : x ∈ D.Cycl i) (hxp : Primitive x) : FreeGroup.invRev x ∈ D.Cycl i := by
  have hnot : ∀ j, 1 ≤ j → j ≤ i → x ∉ D.Root j := fun j hj1 hj2 =>
    not_mem_root_of_mem_cycl hi (fun k hk1 hk2 => (hih k hk1 hk2).root_primitive) hx hj1 hj2
  rcases hx with ⟨-, h0 | ⟨⟨W, hW, hxW⟩, -⟩⟩
  · omega
  refine ⟨(primitive_invRev hxp).1, Or.inr ⟨⟨FreeGroup.invRev W,
    invRev_mem_Can hb hih (hih i hi le_rfl) hW, ?_⟩, FreeGroup.invRev x, 1, primitive_invRev hxp,
    fun j hj1 hj2 hj => hnot j hj1 hj2 (by
      have := (hih j hj1 hj2).root_inv _ hj
      rwa [FreeGroup.invRev_invRev] at this), by simp [wpow]⟩⟩
  obtain ⟨s, t, hst⟩ := hxW
  refine ⟨FreeGroup.invRev t, FreeGroup.invRev s, ?_⟩
  rw [← hst]
  simp [FreeGroup.invRev_append, invRev_wpow, List.append_assoc]

/- Roots of rank `r ≥ 2` defined as in their Section 4.3 are primitive. -/
theorem root_primitive_of_spec {r : ℕ} (hr : 2 ≤ r) (hspec : D.RootSpec r) :
    ∀ a ∈ D.Root r, Primitive a := by
  intro a ha
  rcases Nat.lt_or_ge r 3 with h3 | h3
  · obtain rfl : r = 2 := by omega
    rw [hspec.2.1 rfl] at ha; exact ha.2.1
  · rw [hspec.2.2 h3] at ha; exact ha.2.1

/- Roots of rank `r ≥ 2` defined as in their Section 4.3 are no roots of smaller rank. -/
theorem root_disjoint_of_spec (hb : D.Base) {r : ℕ} (hr : 2 ≤ r)
    (hih : ∀ k, 1 ≤ k → k ≤ r - 1 → D.IH n k) (hspec : D.RootSpec r) :
    ∀ j < r, Disjoint (D.Root j) (D.Root r) := by
  intro j hj
  rw [Set.disjoint_left]
  intro a haj har
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [hb.Root_zero] at haj; exact haj
  have hC : a ∈ D.Cycl (r - 1) := by
    rcases Nat.lt_or_ge r 3 with h3 | h3
    · obtain rfl : r = 2 := by omega
      rw [hspec.2.1 rfl] at har; exact har.1
    · rw [hspec.2.2 h3] at har; exact har.1
  exact not_mem_root_of_mem_cycl (by omega) (fun k hk1 hk2 => (hih k hk1 hk2).root_primitive)
    hC hj0 (by omega) haj

/- Roots of rank `r ≥ 2` defined as in their Section 4.3 are closed under cyclic shifts. -/
theorem root_rotate_of_spec {r : ℕ} (hr : 2 ≤ r)
    (hih : ∀ k, 1 ≤ k → k ≤ r - 1 → D.IH n k) (hspec : D.RootSpec r) :
    ∀ a ∈ D.Root r, ∀ k, a.rotate k ∈ D.Root r := by
  intro a ha k
  rcases Nat.lt_or_ge r 3 with h3 | h3
  · obtain rfl : r = 2 := by omega
    rw [hspec.2.1 rfl] at ha ⊢
    obtain ⟨hC, hp, hlen, hno⟩ := ha
    exact ⟨cycl_rotate le_rfl hih hC hp k, hp.rotate k, by rwa [List.length_rotate],
      fun b hb0 hbne hcc => hno b hb0 hbne (cyclContains_of_rotate hcc)⟩
  · rw [hspec.2.2 h3] at ha ⊢
    obtain ⟨hC, hp, hcond⟩ := ha
    exact ⟨cycl_rotate (by omega) hih hC hp k, hp.rotate k,
      fun b hb0 hbp hcc => hcond b hb0 hbp (cyclContains_of_rotate hcc)⟩

/- Roots of rank `r ≥ 2` defined as in their Section 4.3 are closed under inverses. -/
theorem root_inv_of_spec (hb : D.Base) {r : ℕ} (hr : 2 ≤ r)
    (hih : ∀ k, 1 ≤ k → k ≤ r - 1 → D.IH n k) (hspec : D.RootSpec r) :
    ∀ a ∈ D.Root r, FreeGroup.invRev a ∈ D.Root r := by
  intro a ha
  have hlen : (FreeGroup.invRev a).length = a.length := by simp [FreeGroup.invRev]
  rcases Nat.lt_or_ge r 3 with h3 | h3
  · obtain rfl : r = 2 := by omega
    rw [hspec.2.1 rfl] at ha ⊢
    obtain ⟨hC, hp, hl, hno⟩ := ha
    refine ⟨cycl_invRev hb le_rfl hih hC hp, primitive_invRev hp, by rwa [hlen], ?_⟩
    intro b hb0 hbne hcc
    have := cyclContains_invRev (FreeGroup.invRev_invRev (L₁ := a) ▸ hcc)
    rw [invRev_wpow] at this
    refine hno (FreeGroup.invRev b) ⟨isCyclicallyReduced_invRev hb0.1, Or.inl rfl⟩ ?_ ?_
    · intro h0; apply hbne
      rw [← FreeGroup.invRev_invRev (L₁ := b), h0]; rfl
    · simpa [FreeGroup.invRev_invRev] using this
  · rw [hspec.2.2 h3] at ha ⊢
    obtain ⟨hC, hp, hcond⟩ := ha
    refine ⟨cycl_invRev hb (by omega) hih hC hp, primitive_invRev hp, ?_⟩
    intro b hb0 hbp hcc
    have := cyclContains_invRev (FreeGroup.invRev_invRev (L₁ := a) ▸ hcc)
    rw [invRev_wpow] at this
    obtain ⟨j, hj1, hj2, hj⟩ := hcond (FreeGroup.invRev b)
      ⟨isCyclicallyReduced_invRev hb0.1, Or.inl rfl⟩ (primitive_invRev hbp)
      (by simpa [FreeGroup.invRev_invRev] using this)
    refine ⟨j, hj1, hj2, ?_⟩
    have := (hih j hj1 hj2).root_inv _ hj
    rwa [FreeGroup.invRev_invRev] at this

end Data

end MathlibExt.GroupTheory.FreeBurnside.Internal
