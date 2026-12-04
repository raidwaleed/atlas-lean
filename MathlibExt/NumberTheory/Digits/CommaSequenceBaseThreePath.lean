/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CommaSequence

/-!
# Unique infinite base-three comma-child path from 1

`MetaMathlibExt.existsUnique_commaChild_path_base_three` proves Theorem 10.1 of Angelini,
Branicky, Resta, Sloane, and Wilson (2024): there is a unique infinite path starting at `1` in
the base-`3` comma-child graph.

Every base-`3` comma-child of a positive integer adds `1` or `2` to `n + 3 * (n % 3)`, matching
the leading digit of the child. Outside the boundary windows `[3^k - 9, 3^k)` and
`[2 * 3^k - 9, 2 * 3^k)`, steps are deterministic with period-`3` increments of `12` in
`[3^k, 2 * 3^k)` and `15` in `[2 * 3^k, 3^(k + 1))`. Branching occurs only at `1` and at
`2 * 3^k - 5` (`k ≥ 2`), while terminal numbers `3^k - 5` (`k ≥ 2`) block infinite continuations.
Tracking the resulting transitions modulo `4` in the exponent `k ≥ 3` shows that every side
branch terminates, leaving a single infinite path cycling through `3^(4*m + 3) - 7`.
-/

namespace MetaMathlibExt

@[expose] public section

namespace CommaSequenceBaseThreePath

private def IsChild (n m : ℕ) : Prop :=
  ∃ y : Fin 3, IsCommaCandidate 3 n y ∧ m = n + 3 * (n % 3) + y.val

private def IsPath (a : ℕ → ℕ) : Prop :=
  ∀ i, IsChild (a i) (a (i + 1))

private def Dead (n : ℕ) : Prop :=
  ∀ a : ℕ → ℕ, IsPath a → a 0 = n → False

private def ExactSeg (x y t : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, f 0 = x ∧ f t = y ∧ (∀ j < t, IsChild (f j) (f (j + 1))) ∧
    (∀ a i, IsPath a → a i = x → ∀ j ≤ t, a (i + j) = f j)

private def Seg (x y : ℕ) : Prop :=
  ∃ t : ℕ, 0 < t ∧ ExactSeg x y t

private theorem exactSeg_refl (x : ℕ) : ExactSeg x x 0 :=
  ⟨fun _ => x, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ _ _ hx _ hj => by obtain rfl := Nat.eq_zero_of_le_zero hj; exact hx⟩

private theorem exactSeg_step {x y : ℕ} (h : ∀ m, IsChild x m ↔ m = y) :
    ExactSeg x y 1 := by
  refine ⟨fun j => if j = 0 then x else y, rfl, rfl, ?_, ?_⟩
  · intro j hj
    obtain rfl : j = 0 := by omega
    exact (h y).mpr rfl
  · intro a i ha hx j hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hx
    · exact (h (a (i + 1))).mp (hx ▸ ha i)

private theorem exactSeg_trans {x y z t₁ t₂ : ℕ}
    (h₁ : ExactSeg x y t₁) (h₂ : ExactSeg y z t₂) : ExactSeg x z (t₁ + t₂) := by
  obtain ⟨f₁, hf₁0, hf₁t, hf₁s, hf₁u⟩ := h₁
  obtain ⟨f₂, hf₂0, hf₂t, hf₂s, hf₂u⟩ := h₂
  refine ⟨fun j => if j < t₁ then f₁ j else f₂ (j - t₁), ?_, ?_, ?_, ?_⟩
  · dsimp only
    by_cases h : 0 < t₁
    · rw [ite_eq_left h, hf₁0]
    · have ht : t₁ = 0 := by omega
      subst ht
      rw [ite_eq_right h, Nat.zero_sub, hf₂0, ← hf₁t, hf₁0]
  · dsimp only
    rw [ite_eq_right (show ¬ (t₁ + t₂ < t₁) by omega), Nat.add_sub_cancel_left, hf₂t]
  · intro j hj
    dsimp only
    by_cases hj1 : j + 1 < t₁
    · have hj0 : j < t₁ := by omega
      rw [ite_eq_left hj0, ite_eq_left hj1]
      exact hf₁s j hj0
    · by_cases hj0 : j < t₁
      · have hjeq : j + 1 = t₁ := by omega
        rw [ite_eq_left hj0, ite_eq_right hj1, show j + 1 - t₁ = 0 by omega,
          hf₂0, ← hf₁t, ← hjeq]
        exact hf₁s j hj0
      · have hj' : j - t₁ < t₂ := by omega
        rw [ite_eq_right hj0, ite_eq_right hj1, show j + 1 - t₁ = j - t₁ + 1 by omega]
        exact hf₂s (j - t₁) hj'
  · intro a i ha hx j hj
    dsimp only
    have hmid : a (i + t₁) = y := (hf₁u a i ha hx t₁ le_rfl).trans hf₁t
    by_cases hj0 : j < t₁
    · rw [ite_eq_left hj0]
      exact hf₁u a i ha hx j hj0.le
    · rw [ite_eq_right hj0, show i + j = i + t₁ + (j - t₁) by omega]
      exact hf₂u a (i + t₁) ha hmid (j - t₁) (by omega)

private theorem seg_step {x y : ℕ} (h : ∀ m, IsChild x m ↔ m = y) : Seg x y :=
  ⟨1, by decide, exactSeg_step h⟩

private theorem seg_trans {x y z : ℕ} (h₁ : Seg x y) (h₂ : Seg y z) : Seg x z :=
  let ⟨t₁, _, hs₁⟩ := h₁
  let ⟨t₂, _, hs₂⟩ := h₂
  ⟨t₁ + t₂, by omega, exactSeg_trans hs₁ hs₂⟩

private theorem exactSeg_dead {x y t : ℕ} (hs : ExactSeg x y t) (hy : Dead y) : Dead x := by
  obtain ⟨_, _, hft, _, huniq⟩ := hs
  intro a ha hx
  have hay : a t = y := by
    rw [← Nat.zero_add t]
    exact (huniq a 0 ha hx t le_rfl).trans hft
  exact hy (fun k => a (t + k))
    (fun k => by dsimp only; rw [show t + (k + 1) = t + k + 1 by omega]; exact ha (t + k)) hay

private theorem seg_dead {x y : ℕ} (hs : Seg x y) (hy : Dead y) : Dead x :=
  let ⟨_, _, h⟩ := hs
  exactSeg_dead h hy

private theorem dead_branch {x y₁ y₂ : ℕ} (h : ∀ m, IsChild x m ↔ m = y₁ ∨ m = y₂)
    (h₁ : Dead y₁) (h₂ : Dead y₂) : Dead x := by
  intro a ha hx
  have ha1 : a 1 = y₁ ∨ a 1 = y₂ := (h (a 1)).mp (hx ▸ ha 0)
  have ha' : IsPath (fun k => a (1 + k)) := fun k => by
    dsimp only
    rw [show 1 + (k + 1) = 1 + k + 1 by omega]
    exact ha (1 + k)
  rcases ha1 with h' | h'
  · exact h₁ _ ha' h'
  · exact h₂ _ ha' h'

private theorem seg_branch_left {x y₁ y₂ z : ℕ}
    (h : ∀ m, IsChild x m ↔ m = y₁ ∨ m = y₂)
    (hdead : Dead y₁) (hseg : Seg y₂ z) : Seg x z := by
  obtain ⟨t, _, f₂, hf₂0, hf₂t, hf₂s, hf₂u⟩ := hseg
  refine ⟨t + 1, by omega, fun j => match j with | 0 => x | j + 1 => f₂ j, rfl, hf₂t, ?_, ?_⟩
  · intro j hj
    dsimp only
    cases j with
    | zero =>
      dsimp only
      rw [hf₂0]
      exact (h y₂).mpr (Or.inr rfl)
    | succ j => exact hf₂s j (by omega)
  · intro a i ha hx j hj
    have ha1 : a (i + 1) = y₂ := by
      rcases (h (a (i + 1))).mp (hx ▸ ha i) with h1 | h2
      · exfalso
        exact hdead (fun k => a (i + 1 + k))
          (fun k => by
            dsimp only
            rw [show i + 1 + (k + 1) = i + 1 + k + 1 by omega]
            exact ha (i + 1 + k)) h1
      · exact h2
    cases j with
    | zero => exact hx
    | succ j =>
      rw [show i + (j + 1) = i + 1 + j by omega]
      exact hf₂u a (i + 1) ha ha1 j (by omega)

private theorem seg_branch_right {x y₁ y₂ z : ℕ}
    (h : ∀ m, IsChild x m ↔ m = y₁ ∨ m = y₂)
    (hdead : Dead y₂) (hseg : Seg y₁ z) : Seg x z :=
  seg_branch_left (fun m => (h m).trans or_comm) hdead hseg

private noncomputable def evalSegAux (p : ℕ → ℕ) (hseg : ∀ m, Seg (p m) (p (m + 1))) :
    ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => p m
  | fuel + 1, m, n =>
    if n < (hseg m).choose then (hseg m).choose_spec.2.choose n
    else evalSegAux p hseg fuel (m + 1) (n - (hseg m).choose)

private theorem evalSegAux_zero (p : ℕ → ℕ) (hseg : ∀ m, Seg (p m) (p (m + 1)))
    (fuel m : ℕ) : evalSegAux p hseg (fuel + 1) m 0 = p m := by
  rw [evalSegAux, ite_eq_left (hseg m).choose_spec.1]
  exact (hseg m).choose_spec.2.choose_spec.1

private theorem evalSegAux_congr (p : ℕ → ℕ) (hseg : ∀ m, Seg (p m) (p (m + 1))) :
    ∀ fuel₁ fuel₂ m n, n < fuel₁ → n < fuel₂ →
      evalSegAux p hseg fuel₁ m n = evalSegAux p hseg fuel₂ m n := by
  intro fuel₁
  induction fuel₁ with
  | zero => intro _ _ _ h; omega
  | succ fuel₁ ih =>
    intro fuel₂ m n hn1 hn2
    cases fuel₂ with
    | zero => omega
    | succ fuel₂ =>
      conv_lhs => rw [evalSegAux]
      conv_rhs => rw [evalSegAux]
      by_cases hlt : n < (hseg m).choose
      · rw [ite_eq_left hlt, ite_eq_left hlt]
      · rw [ite_eq_right hlt, ite_eq_right hlt]
        have hpos : 0 < (hseg m).choose := (hseg m).choose_spec.1
        exact ih fuel₂ (m + 1) (n - (hseg m).choose) (by omega) (by omega)

private theorem evalSegAux_step (p : ℕ → ℕ) (hseg : ∀ m, Seg (p m) (p (m + 1))) :
    ∀ fuel m n, n + 1 ≤ fuel →
      IsChild (evalSegAux p hseg fuel m n) (evalSegAux p hseg (fuel + 1) m (n + 1)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; omega
  | succ fuel ih =>
    intro m n hn
    conv_lhs => rw [evalSegAux]
    conv_rhs => rw [evalSegAux]
    let len := (hseg m).choose
    have hpos : 0 < len := (hseg m).choose_spec.1
    let f := (hseg m).choose_spec.2.choose
    have hft : f len = p (m + 1) := (hseg m).choose_spec.2.choose_spec.2.1
    have hfs : ∀ j < len, IsChild (f j) (f (j + 1)) :=
      (hseg m).choose_spec.2.choose_spec.2.2.1
    by_cases h1 : n + 1 < len
    · have h0 : n < len := by omega
      rw [ite_eq_left h0, ite_eq_left h1]
      exact hfs n h0
    · by_cases h2 : n < len
      · have heq : n + 1 = len := by omega
        rw [ite_eq_left h2, ite_eq_right h1, show n + 1 - len = 0 by omega,
          evalSegAux_zero, ← hft, ← heq]
        exact hfs n h2
      · rw [ite_eq_right h2, ite_eq_right h1, show n + 1 - len = n - len + 1 by omega]
        exact ih (m + 1) (n - len) (by omega)

private theorem evalSegAux_uniq (p : ℕ → ℕ) (hseg : ∀ m, Seg (p m) (p (m + 1)))
    {a : ℕ → ℕ} (ha : IsPath a) :
    ∀ fuel m i n, n < fuel → a i = p m →
      a (i + n) = evalSegAux p hseg fuel m n := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; omega
  | succ fuel ih =>
    intro m i n hn him
    rw [evalSegAux]
    let len := (hseg m).choose
    have hpos : 0 < len := (hseg m).choose_spec.1
    let f := (hseg m).choose_spec.2.choose
    have hft : f len = p (m + 1) := (hseg m).choose_spec.2.choose_spec.2.1
    have hfu : ∀ b k, IsPath b → b k = p m → ∀ j ≤ len, b (k + j) = f j :=
      (hseg m).choose_spec.2.choose_spec.2.2.2
    by_cases hlt : n < len
    · rw [ite_eq_left hlt]
      exact hfu a i ha him n hlt.le
    · rw [ite_eq_right hlt]
      have hmid : a (i + len) = p (m + 1) := (hfu a i ha him len le_rfl).trans hft
      rw [show i + n = i + len + (n - len) by omega]
      exact ih (m + 1) (i + len) (n - len) (by omega) hmid

private theorem existsUnique_of_segChain (p : ℕ → ℕ) (hseg : ∀ m, Seg (p m) (p (m + 1))) :
    ∃! a : ℕ → ℕ, a 0 = p 0 ∧ IsPath a := by
  refine ⟨fun n => evalSegAux p hseg (n + 1) 0 n, ⟨evalSegAux_zero p hseg 0 0, ?_⟩, ?_⟩
  · intro n
    dsimp only
    have hcongr : evalSegAux p hseg (n + 1) 0 n = evalSegAux p hseg (n + 2) 0 n :=
      evalSegAux_congr p hseg (n + 1) (n + 2) 0 n (by omega) (by omega)
    rw [hcongr]
    exact evalSegAux_step p hseg (n + 2) 0 n (by omega)
  · rintro a ⟨ha0, hap⟩
    ext n
    rw [← Nat.zero_add n]
    exact evalSegAux_uniq p hseg hap (n + 1) 0 0 n (by omega) ha0

private theorem commaMsd_three_one {k m : ℕ} (hlo : 3 ^ k ≤ m) (hhi : m < 2 * 3 ^ k) :
    commaMsd 3 m = 1 :=
  commaMsd_eq_of_pow_bounds hlo (hhi.trans_le (by rw [Nat.pow_succ']; omega))
    (by simpa only [Nat.one_mul] using hlo) hhi

private theorem commaMsd_three_two {k m : ℕ} (hlo : 2 * 3 ^ k ≤ m) (hhi : m < 3 ^ (k + 1)) :
    commaMsd 3 m = 2 := by
  have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ']
  exact commaMsd_eq_of_pow_bounds (by omega) hhi hlo (by omega)

private theorem isChild_eq_one_of_bounds {k n : ℕ} (hn : 0 < n)
    (hlo : 3 ^ k ≤ n + 3 * (n % 3)) (hhi : n + 3 * (n % 3) + 2 < 2 * 3 ^ k) :
    ∀ m, IsChild n m ↔ m = n + 3 * (n % 3) + 1 := by
  intro m
  have hcand (y : Fin 3) : IsCommaCandidate 3 n y ↔ y.val = 1 := by
    rw [isCommaCandidate_iff_of_pos hn,
      commaMsd_three_one (k := k) (by omega) (by have := y.isLt; omega)]
    exact eq_comm
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [(hcand y).mp hy]
  · rintro rfl
    exact ⟨⟨1, by decide⟩, (hcand _).mpr rfl, rfl⟩

private theorem isChild_eq_two_of_bounds {k n : ℕ} (hn : 0 < n)
    (hlo : 2 * 3 ^ k ≤ n + 3 * (n % 3)) (hhi : n + 3 * (n % 3) + 2 < 3 ^ (k + 1)) :
    ∀ m, IsChild n m ↔ m = n + 3 * (n % 3) + 2 := by
  intro m
  have hcand (y : Fin 3) : IsCommaCandidate 3 n y ↔ y.val = 2 := by
    rw [isCommaCandidate_iff_of_pos hn,
      commaMsd_three_two (k := k) (by omega) (by have := y.isLt; omega)]
    exact eq_comm
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [(hcand y).mp hy]
  · rintro rfl
    exact ⟨⟨2, by decide⟩, (hcand _).mpr rfl, rfl⟩

private theorem isChild_of_cand_one {n a : ℕ}
    (h0 : ¬ IsCommaCandidate 3 n ⟨0, by decide⟩)
    (h1 : IsCommaCandidate 3 n ⟨1, by decide⟩)
    (h2 : ¬ IsCommaCandidate 3 n ⟨2, by decide⟩)
    (ha : a = n + 3 * (n % 3) + 1) :
    ∀ m, IsChild n m ↔ m = a := by
  intro m
  constructor
  · rintro ⟨⟨y, hy⟩, hc, rfl⟩
    rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl
    · exact absurd hc h0
    · exact ha.symm
    · exact absurd hc h2
  · rintro rfl
    exact ⟨⟨1, by decide⟩, h1, ha⟩

private theorem isChild_of_cand_two {n a : ℕ}
    (h0 : ¬ IsCommaCandidate 3 n ⟨0, by decide⟩)
    (h1 : ¬ IsCommaCandidate 3 n ⟨1, by decide⟩)
    (h2 : IsCommaCandidate 3 n ⟨2, by decide⟩)
    (ha : a = n + 3 * (n % 3) + 2) :
    ∀ m, IsChild n m ↔ m = a := by
  intro m
  constructor
  · rintro ⟨⟨y, hy⟩, hc, rfl⟩
    rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl
    · exact absurd hc h0
    · exact absurd hc h1
    · exact ha.symm
  · rintro rfl
    exact ⟨⟨2, by decide⟩, h2, ha⟩

private theorem isChild_of_cand_one_two {n a b : ℕ}
    (h0 : ¬ IsCommaCandidate 3 n ⟨0, by decide⟩)
    (h1 : IsCommaCandidate 3 n ⟨1, by decide⟩)
    (h2 : IsCommaCandidate 3 n ⟨2, by decide⟩)
    (ha : a = n + 3 * (n % 3) + 1) (hb : b = n + 3 * (n % 3) + 2) :
    ∀ m, IsChild n m ↔ m = a ∨ m = b := by
  intro m
  constructor
  · rintro ⟨⟨y, hy⟩, hc, rfl⟩
    rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl
    · exact absurd hc h0
    · exact Or.inl ha.symm
    · exact Or.inr hb.symm
  · rintro (rfl | rfl)
    · exact ⟨⟨1, by decide⟩, h1, ha⟩
    · exact ⟨⟨2, by decide⟩, h2, hb⟩

private theorem three_pow_ge_twentySeven {k : ℕ} (hk : 3 ≤ k) : 27 ≤ 3 ^ k :=
  le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide) hk)

private theorem pow_pred_ge_three {k : ℕ} (hk : 2 ≤ k) :
    3 ≤ 3 ^ (k - 1) ∧ 3 ^ k = 3 * 3 ^ (k - 1) ∧ 3 ^ (k - 1 + 1) = 3 ^ k := by
  have hidx : (k - 1).succ = k := by omega
  refine ⟨le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)),
    ?_, by rw [show k - 1 + 1 = k by omega]⟩
  rw [← Nat.pow_succ', hidx]

private theorem eq_mod_three_of_eq {n q r : ℕ} (hr : r < 3) (h : n = 3 * q + r) :
    n % 3 = r := by
  rw [h, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]

private theorem not_isChild_pow_sub_five {k m : ℕ} (hk : 2 ≤ k) :
    ¬ IsChild (3 ^ k - 5) m := by
  obtain ⟨hp, hpk, hpk'⟩ := pow_pred_ge_three hk
  have hmod : (3 ^ k - 5) % 3 = 1 :=
    eq_mod_three_of_eq (by decide) (q := 3 ^ (k - 1) - 2) (by omega)
  rintro ⟨⟨y, hy⟩, hc, -⟩
  rw [isCommaCandidate_iff_of_pos (by omega), hmod] at hc
  rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl
  · dsimp only at hc
    have hmsd : commaMsd 3 (3 ^ k - 5 + 3 * 1 + 0) = 2 :=
      commaMsd_three_two (k := k - 1) (by omega) (by rw [hpk']; omega)
    omega
  · dsimp only at hc
    have hmsd : commaMsd 3 (3 ^ k - 5 + 3 * 1 + 1) = 2 :=
      commaMsd_three_two (k := k - 1) (by omega) (by rw [hpk']; omega)
    omega
  · dsimp only at hc
    have hmsd : commaMsd 3 (3 ^ k - 5 + 3 * 1 + 2) = 1 :=
      commaMsd_three_one (k := k) (by omega) (by omega)
    omega

private theorem dead_pow_sub_five {k : ℕ} (hk : 2 ≤ k) : Dead (3 ^ k - 5) :=
  fun _ ha hx => not_isChild_pow_sub_five hk (hx ▸ ha 0)

private theorem isChild_two_mul_pow_sub_five {k : ℕ} (hk : 2 ≤ k) :
    ∀ m, IsChild (2 * 3 ^ k - 5) m ↔ m = 2 * 3 ^ k - 1 ∨ m = 2 * 3 ^ k := by
  intro m
  obtain ⟨hp, hpk, _⟩ := pow_pred_ge_three hk
  have hmod : (2 * 3 ^ k - 5) % 3 = 1 :=
    eq_mod_three_of_eq (by decide) (q := 2 * 3 ^ (k - 1) - 2) (by omega)
  have hpos : 0 < 2 * 3 ^ k - 5 := by omega
  have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ']
  constructor
  · rintro ⟨⟨y, hy⟩, hc, rfl⟩
    rw [isCommaCandidate_iff_of_pos hpos, hmod] at hc
    rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl
    · dsimp only at hc
      have hmsd : commaMsd 3 (2 * 3 ^ k - 5 + 3 * 1 + 0) = 1 :=
        commaMsd_three_one (k := k) (by omega) (by omega)
      omega
    · left; dsimp only; rw [hmod]; omega
    · right; dsimp only; rw [hmod]; omega
  · rintro (rfl | rfl)
    · refine ⟨⟨1, by decide⟩, ?_, by dsimp only; rw [hmod]; omega⟩
      rw [isCommaCandidate_iff_of_pos hpos, hmod]
      dsimp only
      exact commaMsd_three_one (k := k) (by omega) (by omega)
    · refine ⟨⟨2, by decide⟩, ?_, by dsimp only; rw [hmod]; omega⟩
      rw [isCommaCandidate_iff_of_pos hpos, hmod]
      dsimp only
      exact commaMsd_three_two (k := k) (by omega) (by rw [h3]; omega)

private theorem isChild_two_mul_pow_sub_seven {k : ℕ} (hk : 2 ≤ k) :
    ∀ m, IsChild (2 * 3 ^ k - 7) m ↔ m = 2 * 3 ^ k + 1 := by
  intro m
  obtain ⟨hp, hpk, _⟩ := pow_pred_ge_three hk
  have hmod : (2 * 3 ^ k - 7) % 3 = 2 :=
    eq_mod_three_of_eq (by decide) (q := 2 * 3 ^ (k - 1) - 3) (by omega)
  have hpos : 0 < 2 * 3 ^ k - 7 := by omega
  have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ']
  constructor
  · rintro ⟨⟨y, hy⟩, hc, rfl⟩
    rw [isCommaCandidate_iff_of_pos hpos, hmod] at hc
    rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl
    · dsimp only at hc
      have hmsd : commaMsd 3 (2 * 3 ^ k - 7 + 3 * 2 + 0) = 1 :=
        commaMsd_three_one (k := k) (by omega) (by omega)
      omega
    · dsimp only at hc
      have hmsd : commaMsd 3 (2 * 3 ^ k - 7 + 3 * 2 + 1) = 2 :=
        commaMsd_three_two (k := k) (by omega) (by rw [h3]; omega)
      omega
    · dsimp only; rw [hmod]; omega
  · rintro rfl
    refine ⟨⟨2, by decide⟩, ?_, by dsimp only; rw [hmod]; omega⟩
    rw [isCommaCandidate_iff_of_pos hpos, hmod]
    dsimp only
    exact commaMsd_three_two (k := k) (by omega) (by rw [h3]; omega)

private theorem isChild_pow_sub_seven {k : ℕ} (hk : 3 ≤ k) :
    ∀ m, IsChild (3 ^ k - 7) m ↔ m = 3 ^ k := by
  intro m
  obtain ⟨hp, hpk, hpk'⟩ := pow_pred_ge_three (by omega : 2 ≤ k)
  have h27 := three_pow_ge_twentySeven hk
  have hmod : (3 ^ k - 7) % 3 = 2 :=
    eq_mod_three_of_eq (by decide) (q := 3 ^ (k - 1) - 3) (by omega)
  have hpos : 0 < 3 ^ k - 7 := by omega
  constructor
  · rintro ⟨⟨y, hy⟩, hc, rfl⟩
    rw [isCommaCandidate_iff_of_pos hpos, hmod] at hc
    rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl
    · dsimp only at hc
      have hmsd : commaMsd 3 (3 ^ k - 7 + 3 * 2 + 0) = 2 :=
        commaMsd_three_two (k := k - 1) (by omega) (by rw [hpk']; omega)
      omega
    · dsimp only; rw [hmod]; omega
    · dsimp only at hc
      have hmsd : commaMsd 3 (3 ^ k - 7 + 3 * 2 + 2) = 1 :=
        commaMsd_three_one (k := k) (by omega) (by omega)
      omega
  · rintro rfl
    refine ⟨⟨1, by decide⟩, ?_, by dsimp only; rw [hmod]; omega⟩
    rw [isCommaCandidate_iff_of_pos hpos, hmod]
    dsimp only
    exact commaMsd_three_one (k := k) (by omega) (by omega)

private theorem exactSeg_d1_loop {k s : ℕ} (hk : 3 ≤ k) (hs : 3 ^ k ≤ s) (hm : s % 3 = 0)
    (T : ℕ) (hT : s + 12 * T + 2 ≤ 2 * 3 ^ k) :
    ExactSeg s (s + 12 * T) (3 * T) := by
  induction T with
  | zero => simpa only [Nat.mul_zero, Nat.add_zero] using exactSeg_refl s
  | succ T ih =>
    have h27 := three_pow_ge_twentySeven hk
    have ih' := ih (by omega)
    let x := s + 12 * T
    have hdiv := Nat.div_add_mod s 3
    have hx3 : x % 3 = 0 := eq_mod_three_of_eq (by decide) (q := s / 3 + 4 * T) (by omega)
    have hx13 : (x + 1) % 3 = 1 := eq_mod_three_of_eq (by decide) (q := s / 3 + 4 * T) (by omega)
    have hx53 : (x + 5) % 3 = 2 :=
      eq_mod_three_of_eq (by decide) (q := s / 3 + 4 * T + 1) (by omega)
    have hs1 : ExactSeg x (x + 1) 1 := exactSeg_step (fun m => by
      have h := isChild_eq_one_of_bounds (k := k) (by omega) (by rw [hx3]; omega)
        (by rw [hx3]; omega) m
      rw [hx3] at h
      exact h.trans (by constructor <;> omega))
    have hs2 : ExactSeg (x + 1) (x + 5) 1 := exactSeg_step (fun m => by
      have h := isChild_eq_one_of_bounds (k := k) (by omega) (by rw [hx13]; omega)
        (by rw [hx13]; omega) m
      rw [hx13] at h
      exact h.trans (by constructor <;> omega))
    have hs3 : ExactSeg (x + 5) (x + 12) 1 := exactSeg_step (fun m => by
      have h := isChild_eq_one_of_bounds (k := k) (by omega) (by rw [hx53]; omega)
        (by rw [hx53]; omega) m
      rw [hx53] at h
      exact h.trans (by constructor <;> omega))
    have hres := exactSeg_trans ih' (exactSeg_trans hs1 (exactSeg_trans hs2 hs3))
    rw [show x + 12 = s + 12 * (T + 1) by omega,
      show 3 * T + (1 + (1 + 1)) = 3 * (T + 1) by omega] at hres
    exact hres

private theorem exactSeg_d2_loop {k s : ℕ} (hk : 2 ≤ k) (hs : 2 * 3 ^ k ≤ s) (hm : s % 3 = 0)
    (T : ℕ) (hT : s + 15 * T < 3 ^ (k + 1)) :
    ExactSeg s (s + 15 * T) (3 * T) := by
  induction T with
  | zero => simpa only [Nat.mul_zero, Nat.add_zero] using exactSeg_refl s
  | succ T ih =>
    have h9 : 9 ≤ 3 ^ k :=
      le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) hk)
    have ih' := ih (by omega)
    let x := s + 15 * T
    have hdiv := Nat.div_add_mod s 3
    have hx3 : x % 3 = 0 := eq_mod_three_of_eq (by decide) (q := s / 3 + 5 * T) (by omega)
    have hx23 : (x + 2) % 3 = 2 := eq_mod_three_of_eq (by decide) (q := s / 3 + 5 * T) (by omega)
    have hx103 : (x + 10) % 3 = 1 :=
      eq_mod_three_of_eq (by decide) (q := s / 3 + 5 * T + 3) (by omega)
    have hs1 : ExactSeg x (x + 2) 1 := exactSeg_step (fun m => by
      have h := isChild_eq_two_of_bounds (k := k) (by omega) (by rw [hx3]; omega)
        (by rw [hx3]; omega) m
      rw [hx3] at h
      exact h.trans (by constructor <;> omega))
    have hs2 : ExactSeg (x + 2) (x + 10) 1 := exactSeg_step (fun m => by
      have h := isChild_eq_two_of_bounds (k := k) (by omega) (by rw [hx23]; omega)
        (by rw [hx23]; omega) m
      rw [hx23] at h
      exact h.trans (by constructor <;> omega))
    have hs3 : ExactSeg (x + 10) (x + 15) 1 := exactSeg_step (fun m => by
      have h := isChild_eq_two_of_bounds (k := k) (by omega) (by rw [hx103]; omega)
        (by rw [hx103]; omega) m
      rw [hx103] at h
      exact h.trans (by constructor <;> omega))
    have hres := exactSeg_trans ih' (exactSeg_trans hs1 (exactSeg_trans hs2 hs3))
    rw [show x + 15 = s + 15 * (T + 1) by omega,
      show 3 * T + (1 + (1 + 1)) = 3 * (T + 1) by omega] at hres
    exact hres

private theorem d1_exit_rem0 {k s : ℕ} (hk : 3 ≤ k) (hs : 3 ^ k ≤ s) (hm : s % 3 = 0)
    (hs_hi : s ≤ 3 ^ k + 9) (hrem : (2 * 3 ^ k - s) % 12 = 0) :
    Seg s (2 * 3 ^ k - 7) := by
  have h27 := three_pow_ge_twentySeven hk
  obtain ⟨_, hpk, _⟩ := pow_pred_ge_three (by omega : 2 ≤ k)
  let d := 2 * 3 ^ k - s
  have hd : 12 * (d / 12) + d % 12 = d := Nat.div_add_mod d 12
  have hq : 2 ≤ d / 12 := by omega
  have hloop := exactSeg_d1_loop hk hs hm (d / 12 - 1) (by omega)
  rw [show s + 12 * (d / 12 - 1) = 2 * 3 ^ k - 12 by omega] at hloop
  have hm12 : (2 * 3 ^ k - 12) % 3 = 0 :=
    eq_mod_three_of_eq (by decide) (q := 2 * 3 ^ (k - 1) - 4) (by omega)
  have hm11 : (2 * 3 ^ k - 11) % 3 = 1 :=
    eq_mod_three_of_eq (by decide) (q := 2 * 3 ^ (k - 1) - 4) (by omega)
  have hs1 : ExactSeg (2 * 3 ^ k - 12) (2 * 3 ^ k - 11) 1 := exactSeg_step (fun m => by
    rw [isChild_eq_one_of_bounds (k := k) (by omega) (by rw [hm12]; omega) (by rw [hm12]; omega),
      hm12]
    constructor <;> omega)
  have hs2 : ExactSeg (2 * 3 ^ k - 11) (2 * 3 ^ k - 7) 1 := exactSeg_step (fun m => by
    rw [isChild_eq_one_of_bounds (k := k) (by omega) (by rw [hm11]; omega) (by rw [hm11]; omega),
      hm11]
    constructor <;> omega)
  exact ⟨_, by omega, exactSeg_trans hloop (exactSeg_trans hs1 hs2)⟩

private theorem d1_exit_rem3 {k s : ℕ} (hk : 3 ≤ k) (hs : 3 ^ k ≤ s) (hm : s % 3 = 0)
    (_hs_hi : s ≤ 3 ^ k + 9) (hrem : (2 * 3 ^ k - s) % 12 = 3) :
    Seg s (2 * 3 ^ k - 2) := by
  have h27 := three_pow_ge_twentySeven hk
  obtain ⟨_, hpk, _⟩ := pow_pred_ge_three (by omega : 2 ≤ k)
  let d := 2 * 3 ^ k - s
  have hd : 12 * (d / 12) + d % 12 = d := Nat.div_add_mod d 12
  have hloop := exactSeg_d1_loop hk hs hm (d / 12) (by omega)
  rw [show s + 12 * (d / 12) = 2 * 3 ^ k - 3 by omega] at hloop
  have hm3 : (2 * 3 ^ k - 3) % 3 = 0 :=
    eq_mod_three_of_eq (by decide) (q := 2 * 3 ^ (k - 1) - 1) (by omega)
  have hs1 : ExactSeg (2 * 3 ^ k - 3) (2 * 3 ^ k - 2) 1 := exactSeg_step (fun m => by
    rw [isChild_eq_one_of_bounds (k := k) (by omega) (by rw [hm3]; omega) (by rw [hm3]; omega),
      hm3]
    constructor <;> omega)
  exact ⟨_, by omega, exactSeg_trans hloop hs1⟩

private theorem d1_exit_rem6 {k s : ℕ} (hk : 3 ≤ k) (hs : 3 ^ k ≤ s) (hm : s % 3 = 0)
    (_hs_hi : s ≤ 3 ^ k + 9) (hrem : (2 * 3 ^ k - s) % 12 = 6) :
    Seg s (2 * 3 ^ k - 5) := by
  have h27 := three_pow_ge_twentySeven hk
  obtain ⟨_, hpk, _⟩ := pow_pred_ge_three (by omega : 2 ≤ k)
  let d := 2 * 3 ^ k - s
  have hd : 12 * (d / 12) + d % 12 = d := Nat.div_add_mod d 12
  have hloop := exactSeg_d1_loop hk hs hm (d / 12) (by omega)
  rw [show s + 12 * (d / 12) = 2 * 3 ^ k - 6 by omega] at hloop
  have hm6 : (2 * 3 ^ k - 6) % 3 = 0 :=
    eq_mod_three_of_eq (by decide) (q := 2 * 3 ^ (k - 1) - 2) (by omega)
  have hs1 : ExactSeg (2 * 3 ^ k - 6) (2 * 3 ^ k - 5) 1 := exactSeg_step (fun m => by
    rw [isChild_eq_one_of_bounds (k := k) (by omega) (by rw [hm6]; omega) (by rw [hm6]; omega),
      hm6]
    constructor <;> omega)
  exact ⟨_, by omega, exactSeg_trans hloop hs1⟩

private theorem d1_exit_rem9 {k s : ℕ} (hk : 3 ≤ k) (hs : 3 ^ k ≤ s) (hm : s % 3 = 0)
    (_hs_hi : s ≤ 3 ^ k + 9) (hrem : (2 * 3 ^ k - s) % 12 = 9) :
    Seg s (2 * 3 ^ k - 4) := by
  have h27 := three_pow_ge_twentySeven hk
  obtain ⟨_, hpk, _⟩ := pow_pred_ge_three (by omega : 2 ≤ k)
  let d := 2 * 3 ^ k - s
  have hd : 12 * (d / 12) + d % 12 = d := Nat.div_add_mod d 12
  have hloop := exactSeg_d1_loop hk hs hm (d / 12) (by omega)
  rw [show s + 12 * (d / 12) = 2 * 3 ^ k - 9 by omega] at hloop
  have hm9 : (2 * 3 ^ k - 9) % 3 = 0 :=
    eq_mod_three_of_eq (by decide) (q := 2 * 3 ^ (k - 1) - 3) (by omega)
  have hm8 : (2 * 3 ^ k - 8) % 3 = 1 :=
    eq_mod_three_of_eq (by decide) (q := 2 * 3 ^ (k - 1) - 3) (by omega)
  have hs1 : ExactSeg (2 * 3 ^ k - 9) (2 * 3 ^ k - 8) 1 := exactSeg_step (fun m => by
    rw [isChild_eq_one_of_bounds (k := k) (by omega) (by rw [hm9]; omega) (by rw [hm9]; omega),
      hm9]
    constructor <;> omega)
  have hs2 : ExactSeg (2 * 3 ^ k - 8) (2 * 3 ^ k - 4) 1 := exactSeg_step (fun m => by
    rw [isChild_eq_one_of_bounds (k := k) (by omega) (by rw [hm8]; omega) (by rw [hm8]; omega),
      hm8]
    constructor <;> omega)
  exact ⟨_, by omega, exactSeg_trans hloop (exactSeg_trans hs1 hs2)⟩

private theorem d2_exit_rem0 {k s : ℕ} (hk : 3 ≤ k) (hs : 2 * 3 ^ k ≤ s) (hm : s % 3 = 0)
    (hs_hi : s ≤ 2 * 3 ^ k + 12) (hrem : (3 ^ (k + 1) - s) % 15 = 0) :
    Dead s := by
  have h27 := three_pow_ge_twentySeven hk
  obtain ⟨_, hpk, _⟩ := pow_pred_ge_three (by omega : 2 ≤ k)
  have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ']
  let d := 3 ^ (k + 1) - s
  have hd : 15 * (d / 15) + d % 15 = d := Nat.div_add_mod d 15
  have hq : 1 ≤ d / 15 := by omega
  have hloop := exactSeg_d2_loop (by omega) hs hm (d / 15 - 1) (by omega)
  rw [show s + 15 * (d / 15 - 1) = 3 ^ (k + 1) - 15 by omega] at hloop
  have hm15 : (3 ^ (k + 1) - 15) % 3 = 0 :=
    eq_mod_three_of_eq (by decide) (q := 3 ^ k - 5) (by omega)
  have hm13 : (3 ^ (k + 1) - 13) % 3 = 2 :=
    eq_mod_three_of_eq (by decide) (q := 3 ^ k - 5) (by omega)
  have hs1 : ExactSeg (3 ^ (k + 1) - 15) (3 ^ (k + 1) - 13) 1 := exactSeg_step (fun m => by
    rw [isChild_eq_two_of_bounds (k := k) (by omega) (by rw [hm15]; omega) (by rw [hm15]; omega),
      hm15]
    constructor <;> omega)
  have hs2 : ExactSeg (3 ^ (k + 1) - 13) (3 ^ (k + 1) - 5) 1 := exactSeg_step (fun m => by
    rw [isChild_eq_two_of_bounds (k := k) (by omega) (by rw [hm13]; omega) (by rw [hm13]; omega),
      hm13]
    constructor <;> omega)
  exact exactSeg_dead (exactSeg_trans hloop (exactSeg_trans hs1 hs2))
    (dead_pow_sub_five (by omega))

private theorem d2_exit_rem3 {k s : ℕ} (hk : 3 ≤ k) (hs : 2 * 3 ^ k ≤ s) (hm : s % 3 = 0)
    (_hs_hi : s ≤ 2 * 3 ^ k + 12) (hrem : (3 ^ (k + 1) - s) % 15 = 3) :
    Seg s (3 ^ (k + 1) - 1) := by
  have h27 := three_pow_ge_twentySeven hk
  have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ']
  let d := 3 ^ (k + 1) - s
  have hd : 15 * (d / 15) + d % 15 = d := Nat.div_add_mod d 15
  have hloop := exactSeg_d2_loop (by omega) hs hm (d / 15) (by omega)
  rw [show s + 15 * (d / 15) = 3 ^ (k + 1) - 3 by omega] at hloop
  have hm3 : (3 ^ (k + 1) - 3) % 3 = 0 :=
    eq_mod_three_of_eq (by decide) (q := 3 ^ k - 1) (by omega)
  have hs1 : ExactSeg (3 ^ (k + 1) - 3) (3 ^ (k + 1) - 1) 1 := exactSeg_step (fun m => by
    rw [isChild_eq_two_of_bounds (k := k) (by omega) (by rw [hm3]; omega) (by rw [hm3]; omega),
      hm3]
    constructor <;> omega)
  exact ⟨_, by omega, exactSeg_trans hloop hs1⟩

private theorem d2_exit_rem6 {k s : ℕ} (hk : 3 ≤ k) (hs : 2 * 3 ^ k ≤ s) (hm : s % 3 = 0)
    (_hs_hi : s ≤ 2 * 3 ^ k + 12) (hrem : (3 ^ (k + 1) - s) % 15 = 6) :
    Seg s (3 ^ (k + 1) - 4) := by
  have h27 := three_pow_ge_twentySeven hk
  have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ']
  let d := 3 ^ (k + 1) - s
  have hd : 15 * (d / 15) + d % 15 = d := Nat.div_add_mod d 15
  have hloop := exactSeg_d2_loop (by omega) hs hm (d / 15) (by omega)
  rw [show s + 15 * (d / 15) = 3 ^ (k + 1) - 6 by omega] at hloop
  have hm6 : (3 ^ (k + 1) - 6) % 3 = 0 :=
    eq_mod_three_of_eq (by decide) (q := 3 ^ k - 2) (by omega)
  have hs1 : ExactSeg (3 ^ (k + 1) - 6) (3 ^ (k + 1) - 4) 1 := exactSeg_step (fun m => by
    rw [isChild_eq_two_of_bounds (k := k) (by omega) (by rw [hm6]; omega) (by rw [hm6]; omega),
      hm6]
    constructor <;> omega)
  exact ⟨_, by omega, exactSeg_trans hloop hs1⟩

private theorem d2_exit_rem9 {k s : ℕ} (hk : 3 ≤ k) (hs : 2 * 3 ^ k ≤ s) (hm : s % 3 = 0)
    (_hs_hi : s ≤ 2 * 3 ^ k + 12) (hrem : (3 ^ (k + 1) - s) % 15 = 9) :
    Seg s (3 ^ (k + 1) - 7) := by
  have h27 := three_pow_ge_twentySeven hk
  have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ']
  let d := 3 ^ (k + 1) - s
  have hd : 15 * (d / 15) + d % 15 = d := Nat.div_add_mod d 15
  have hloop := exactSeg_d2_loop (by omega) hs hm (d / 15) (by omega)
  rw [show s + 15 * (d / 15) = 3 ^ (k + 1) - 9 by omega] at hloop
  have hm9 : (3 ^ (k + 1) - 9) % 3 = 0 :=
    eq_mod_three_of_eq (by decide) (q := 3 ^ k - 3) (by omega)
  have hs1 : ExactSeg (3 ^ (k + 1) - 9) (3 ^ (k + 1) - 7) 1 := exactSeg_step (fun m => by
    rw [isChild_eq_two_of_bounds (k := k) (by omega) (by rw [hm9]; omega) (by rw [hm9]; omega),
      hm9]
    constructor <;> omega)
  exact ⟨_, by omega, exactSeg_trans hloop hs1⟩

private theorem d2_exit_rem12 {k s : ℕ} (hk : 3 ≤ k) (hs : 2 * 3 ^ k ≤ s) (hm : s % 3 = 0)
    (_hs_hi : s ≤ 2 * 3 ^ k + 12) (hrem : (3 ^ (k + 1) - s) % 15 = 12) :
    Seg s (3 ^ (k + 1) - 2) := by
  have h27 := three_pow_ge_twentySeven hk
  have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ']
  let d := 3 ^ (k + 1) - s
  have hd : 15 * (d / 15) + d % 15 = d := Nat.div_add_mod d 15
  have hloop := exactSeg_d2_loop (by omega) hs hm (d / 15) (by omega)
  rw [show s + 15 * (d / 15) = 3 ^ (k + 1) - 12 by omega] at hloop
  have hm12 : (3 ^ (k + 1) - 12) % 3 = 0 :=
    eq_mod_three_of_eq (by decide) (q := 3 ^ k - 4) (by omega)
  have hm10 : (3 ^ (k + 1) - 10) % 3 = 2 :=
    eq_mod_three_of_eq (by decide) (q := 3 ^ k - 4) (by omega)
  have hs1 : ExactSeg (3 ^ (k + 1) - 12) (3 ^ (k + 1) - 10) 1 := exactSeg_step (fun m => by
    rw [isChild_eq_two_of_bounds (k := k) (by omega) (by rw [hm12]; omega) (by rw [hm12]; omega),
      hm12]
    constructor <;> omega)
  have hs2 : ExactSeg (3 ^ (k + 1) - 10) (3 ^ (k + 1) - 2) 1 := exactSeg_step (fun m => by
    rw [isChild_eq_two_of_bounds (k := k) (by omega) (by rw [hm10]; omega) (by rw [hm10]; omega),
      hm10]
    constructor <;> omega)
  exact ⟨_, by omega, exactSeg_trans hloop (exactSeg_trans hs1 hs2)⟩

private theorem three_pow_mod_twelve (k : ℕ) (hk : 1 ≤ k) :
    3 ^ k % 12 = if k % 2 = 1 then 3 else 9 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    have hodd : (k + 1) % 2 = 1 ↔ k % 2 = 0 := by omega
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h <;> simp [h, hodd]

private theorem three_pow_mod_fifteen (k : ℕ) (hk : 1 ≤ k) :
    3 ^ k % 15 = if k % 4 = 1 then 3 else if k % 4 = 2 then 9
      else if k % 4 = 3 then 12 else 6 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h
    · have h1 : (k + 1) % 4 = 1 := by omega
      simp [h, h1]
    · have h1 : (k + 1) % 4 = 2 := by omega
      simp [h, h1]
    · have h1 : (k + 1) % 4 = 3 := by omega
      simp [h, h1]
    · have h1 : (k + 1) % 4 = 0 := by omega
      simp [h, h1]

private theorem pow_sub_mod_twelve {k r : ℕ} (hk : 3 ≤ k) (hr : r ≤ 9) :
    (3 ^ k - r) % 12 = (12 + 3 ^ k % 12 - r) % 12 := by
  have h27 := three_pow_ge_twentySeven hk
  have hdiv := Nat.div_add_mod (3 ^ k) 12
  have hlt := Nat.mod_lt (3 ^ k) (by decide : 0 < 12)
  have h1 : 3 ^ k - r = 12 * (3 ^ k / 12 - 1) + (12 + 3 ^ k % 12 - r) := by omega
  rw [h1, Nat.mul_add_mod_self_left]

private theorem pow_sub_mod_fifteen {k r : ℕ} (hk : 3 ≤ k) (hr : r ≤ 12) :
    (3 ^ k - r) % 15 = (15 + 3 ^ k % 15 - r) % 15 := by
  have h27 := three_pow_ge_twentySeven hk
  have hdiv := Nat.div_add_mod (3 ^ k) 15
  have hlt := Nat.mod_lt (3 ^ k) (by decide : 0 < 15)
  have h1 : 3 ^ k - r = 15 * (3 ^ k / 15 - 1) + (15 + 3 ^ k % 15 - r) := by omega
  rw [h1, Nat.mul_add_mod_self_left]

private theorem seg_d1_entry_one {k : ℕ} (hk : 3 ≤ k) : Seg (3 ^ k - 1) (3 ^ k + 6) := by
  have h27 := three_pow_ge_twentySeven hk
  obtain ⟨hp, hpk, _⟩ := pow_pred_ge_three (by omega : 2 ≤ k)
  have hm : (3 ^ k - 1) % 3 = 2 := eq_mod_three_of_eq (by decide) (q := 3 ^ (k - 1) - 1) (by omega)
  exact seg_step (fun m => by
    rw [isChild_eq_one_of_bounds (k := k) (by omega) (by rw [hm]; omega) (by rw [hm]; omega), hm]
    constructor <;> omega)

private theorem seg_d1_entry_two {k : ℕ} (hk : 3 ≤ k) : Seg (3 ^ k - 2) (3 ^ k + 9) := by
  have h27 := three_pow_ge_twentySeven hk
  obtain ⟨hp, hpk, _⟩ := pow_pred_ge_three (by omega : 2 ≤ k)
  have hm1 : (3 ^ k - 2) % 3 = 1 :=
    eq_mod_three_of_eq (by decide) (q := 3 ^ (k - 1) - 1) (by omega)
  have hm2 : (3 ^ k + 2) % 3 = 2 := eq_mod_three_of_eq (by decide) (q := 3 ^ (k - 1)) (by omega)
  have s1 : Seg (3 ^ k - 2) (3 ^ k + 2) := seg_step (fun m => by
    have h := isChild_eq_one_of_bounds (k := k) (by omega) (by rw [hm1]; omega)
      (by rw [hm1]; omega) m
    rw [hm1] at h
    exact h.trans (by constructor <;> omega))
  have s2 : Seg (3 ^ k + 2) (3 ^ k + 9) := seg_step (fun m => by
    have h := isChild_eq_one_of_bounds (k := k) (by omega) (by rw [hm2]; omega)
      (by rw [hm2]; omega) m
    rw [hm2] at h
    exact h.trans (by constructor <;> omega))
  exact seg_trans s1 s2

private theorem seg_d1_entry_four {k : ℕ} (hk : 3 ≤ k) : Seg (3 ^ k - 4) (3 ^ k + 3) := by
  have h27 := three_pow_ge_twentySeven hk
  obtain ⟨hp, hpk, _⟩ := pow_pred_ge_three (by omega : 2 ≤ k)
  have hm : (3 ^ k - 4) % 3 = 2 := eq_mod_three_of_eq (by decide) (q := 3 ^ (k - 1) - 2) (by omega)
  exact seg_step (fun m => by
    rw [isChild_eq_one_of_bounds (k := k) (by omega) (by rw [hm]; omega) (by rw [hm]; omega), hm]
    constructor <;> omega)

private theorem seg_d1_entry_seven {k : ℕ} (hk : 3 ≤ k) : Seg (3 ^ k - 7) (3 ^ k) :=
  seg_step (isChild_pow_sub_seven hk)

private theorem seg_d2_entry_one {k : ℕ} (hk : 3 ≤ k) :
    Seg (2 * 3 ^ k - 1) (2 * 3 ^ k + 12) := by
  have h27 := three_pow_ge_twentySeven hk
  obtain ⟨hp, hpk, _⟩ := pow_pred_ge_three (by omega : 2 ≤ k)
  have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ']
  have hm1 : (2 * 3 ^ k - 1) % 3 = 2 :=
    eq_mod_three_of_eq (by decide) (q := 2 * 3 ^ (k - 1) - 1) (by omega)
  have hm2 : (2 * 3 ^ k + 7) % 3 = 1 :=
    eq_mod_three_of_eq (by decide) (q := 2 * 3 ^ (k - 1) + 2) (by omega)
  have s1 : Seg (2 * 3 ^ k - 1) (2 * 3 ^ k + 7) := seg_step (fun m => by
    have h := isChild_eq_two_of_bounds (k := k) (by omega) (by rw [hm1]; omega)
      (by rw [hm1]; omega) m
    rw [hm1] at h
    exact h.trans (by constructor <;> omega))
  have s2 : Seg (2 * 3 ^ k + 7) (2 * 3 ^ k + 12) := seg_step (fun m => by
    have h := isChild_eq_two_of_bounds (k := k) (by omega) (by rw [hm2]; omega)
      (by rw [hm2]; omega) m
    rw [hm2] at h
    exact h.trans (by constructor <;> omega))
  exact seg_trans s1 s2

private theorem seg_d2_entry_two {k : ℕ} (hk : 3 ≤ k) :
    Seg (2 * 3 ^ k - 2) (2 * 3 ^ k + 3) := by
  have h27 := three_pow_ge_twentySeven hk
  obtain ⟨hp, hpk, _⟩ := pow_pred_ge_three (by omega : 2 ≤ k)
  have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ']
  have hm : (2 * 3 ^ k - 2) % 3 = 1 :=
    eq_mod_three_of_eq (by decide) (q := 2 * 3 ^ (k - 1) - 1) (by omega)
  exact seg_step (fun m => by
    rw [isChild_eq_two_of_bounds (k := k) (by omega) (by rw [hm]; omega) (by rw [hm]; omega), hm]
    constructor <;> omega)

private theorem seg_d2_entry_four {k : ℕ} (hk : 3 ≤ k) :
    Seg (2 * 3 ^ k - 4) (2 * 3 ^ k + 9) := by
  have h27 := three_pow_ge_twentySeven hk
  obtain ⟨hp, hpk, _⟩ := pow_pred_ge_three (by omega : 2 ≤ k)
  have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ']
  have hm1 : (2 * 3 ^ k - 4) % 3 = 2 :=
    eq_mod_three_of_eq (by decide) (q := 2 * 3 ^ (k - 1) - 2) (by omega)
  have hm2 : (2 * 3 ^ k + 4) % 3 = 1 :=
    eq_mod_three_of_eq (by decide) (q := 2 * 3 ^ (k - 1) + 1) (by omega)
  have s1 : Seg (2 * 3 ^ k - 4) (2 * 3 ^ k + 4) := seg_step (fun m => by
    have h := isChild_eq_two_of_bounds (k := k) (by omega) (by rw [hm1]; omega)
      (by rw [hm1]; omega) m
    rw [hm1] at h
    exact h.trans (by constructor <;> omega))
  have s2 : Seg (2 * 3 ^ k + 4) (2 * 3 ^ k + 9) := seg_step (fun m => by
    have h := isChild_eq_two_of_bounds (k := k) (by omega) (by rw [hm2]; omega)
      (by rw [hm2]; omega) m
    rw [hm2] at h
    exact h.trans (by constructor <;> omega))
  exact seg_trans s1 s2

private theorem seg_d2_entry_seven {k : ℕ} (hk : 3 ≤ k) :
    Seg (2 * 3 ^ k - 7) (2 * 3 ^ k + 6) := by
  have h27 := three_pow_ge_twentySeven hk
  obtain ⟨hp, hpk, _⟩ := pow_pred_ge_three (by omega : 2 ≤ k)
  have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ']
  have hm : (2 * 3 ^ k + 1) % 3 = 1 :=
    eq_mod_three_of_eq (by decide) (q := 2 * 3 ^ (k - 1)) (by omega)
  have s1 : Seg (2 * 3 ^ k - 7) (2 * 3 ^ k + 1) :=
    seg_step (isChild_two_mul_pow_sub_seven (k := k) (by omega))
  have s2 : Seg (2 * 3 ^ k + 1) (2 * 3 ^ k + 6) := seg_step (fun m => by
    have h := isChild_eq_two_of_bounds (k := k) (by omega) (by rw [hm]; omega)
      (by rw [hm]; omega) m
    rw [hm] at h
    exact h.trans (by constructor <;> omega))
  exact seg_trans s1 s2

private theorem d1_mod3_zero {k : ℕ} (hk : 2 ≤ k) : 3 ^ k % 3 = 0 := by
  obtain ⟨_, hpk, _⟩ := pow_pred_ge_three hk
  exact eq_mod_three_of_eq (by decide) (q := 3 ^ (k - 1)) (by omega)

private theorem d1_add_mod3 {k r : ℕ} (hk : 2 ≤ k) (hr : r % 3 = 0) : (3 ^ k + r) % 3 = 0 := by
  obtain ⟨_, hpk, _⟩ := pow_pred_ge_three hk
  have hdiv := Nat.div_add_mod r 3
  exact eq_mod_three_of_eq (by decide) (q := 3 ^ (k - 1) + r / 3) (by omega)

private theorem d2_add_mod3 {k r : ℕ} (hk : 2 ≤ k) (hr : r % 3 = 0) :
    (2 * 3 ^ k + r) % 3 = 0 := by
  obtain ⟨_, hpk, _⟩ := pow_pred_ge_three hk
  have hdiv := Nat.div_add_mod r 3
  exact eq_mod_three_of_eq (by decide) (q := 2 * 3 ^ (k - 1) + r / 3) (by omega)

private theorem d2_mod3_zero {k : ℕ} (hk : 2 ≤ k) : (2 * 3 ^ k) % 3 = 0 := by
  obtain ⟨_, hpk, _⟩ := pow_pred_ge_three hk
  exact eq_mod_three_of_eq (by decide) (q := 2 * 3 ^ (k - 1)) (by omega)

private theorem d1_rem_eval {k r : ℕ} (hk : 3 ≤ k) (hr : r ≤ 9) :
    (2 * 3 ^ k - (3 ^ k + r)) % 12 = (12 + 3 ^ k % 12 - r) % 12 := by
  rw [show 2 * 3 ^ k - (3 ^ k + r) = 3 ^ k - r by omega]
  exact pow_sub_mod_twelve hk hr

private theorem d2_rem_eval {k r : ℕ} (hk : 3 ≤ k) (hr : r ≤ 12) :
    (3 ^ (k + 1) - (2 * 3 ^ k + r)) % 15 = (15 + 3 ^ k % 15 - r) % 15 := by
  have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ']
  rw [show 3 ^ (k + 1) - (2 * 3 ^ k + r) = 3 ^ k - r by omega]
  exact pow_sub_mod_fifteen hk hr

-- Macro-like helper transitions for d1 (odd/even k) and d2 (k % 4)
private theorem seg_d1_sub_one_odd {k : ℕ} (hk : 3 ≤ k) (ho : k % 2 = 1) :
    Seg (3 ^ k - 1) (2 * 3 ^ k - 4) := by
  refine seg_trans (seg_d1_entry_one hk)
    (d1_exit_rem9 hk (by omega) (d1_add_mod3 (by omega) rfl) (by omega) ?_)
  rw [d1_rem_eval hk (by decide), three_pow_mod_twelve k (by omega), ite_eq_left ho]

private theorem seg_d1_sub_one_even {k : ℕ} (hk : 3 ≤ k) (he : k % 2 = 0) :
    Seg (3 ^ k - 1) (2 * 3 ^ k - 2) := by
  refine seg_trans (seg_d1_entry_one hk)
    (d1_exit_rem3 hk (by omega) (d1_add_mod3 (by omega) rfl) (by omega) ?_)
  rw [d1_rem_eval hk (by decide), three_pow_mod_twelve k (by omega), ite_eq_right (by omega)]

private theorem seg_d1_sub_two_odd {k : ℕ} (hk : 3 ≤ k) (ho : k % 2 = 1) :
    Seg (3 ^ k - 2) (2 * 3 ^ k - 5) := by
  refine seg_trans (seg_d1_entry_two hk)
    (d1_exit_rem6 hk (by omega) (d1_add_mod3 (by omega) rfl) (by omega) ?_)
  rw [d1_rem_eval hk (by decide), three_pow_mod_twelve k (by omega), ite_eq_left ho]

private theorem seg_d1_sub_two_even {k : ℕ} (hk : 3 ≤ k) (he : k % 2 = 0) :
    Seg (3 ^ k - 2) (2 * 3 ^ k - 7) := by
  refine seg_trans (seg_d1_entry_two hk)
    (d1_exit_rem0 hk (by omega) (d1_add_mod3 (by omega) rfl) (by omega) ?_)
  rw [d1_rem_eval hk (by decide), three_pow_mod_twelve k (by omega), ite_eq_right (by omega)]

private theorem seg_d1_sub_four_odd {k : ℕ} (hk : 3 ≤ k) (ho : k % 2 = 1) :
    Seg (3 ^ k - 4) (2 * 3 ^ k - 7) := by
  refine seg_trans (seg_d1_entry_four hk)
    (d1_exit_rem0 hk (by omega) (d1_add_mod3 (by omega) rfl) (by omega) ?_)
  rw [d1_rem_eval hk (by decide), three_pow_mod_twelve k (by omega), ite_eq_left ho]

private theorem seg_d1_sub_four_even {k : ℕ} (hk : 3 ≤ k) (he : k % 2 = 0) :
    Seg (3 ^ k - 4) (2 * 3 ^ k - 5) := by
  refine seg_trans (seg_d1_entry_four hk)
    (d1_exit_rem6 hk (by omega) (d1_add_mod3 (by omega) rfl) (by omega) ?_)
  rw [d1_rem_eval hk (by decide), three_pow_mod_twelve k (by omega), ite_eq_right (by omega)]

private theorem seg_d1_sub_seven_odd {k : ℕ} (hk : 3 ≤ k) (ho : k % 2 = 1) :
    Seg (3 ^ k - 7) (2 * 3 ^ k - 2) := by
  refine seg_trans (seg_d1_entry_seven hk)
    (d1_exit_rem3 hk (by omega) (d1_mod3_zero (by omega)) (by omega) ?_)
  rw [show 2 * 3 ^ k - 3 ^ k = 3 ^ k by omega, three_pow_mod_twelve k (by omega), ite_eq_left ho]

private theorem seg_d1_sub_seven_even {k : ℕ} (hk : 3 ≤ k) (he : k % 2 = 0) :
    Seg (3 ^ k - 7) (2 * 3 ^ k - 4) := by
  refine seg_trans (seg_d1_entry_seven hk)
    (d1_exit_rem9 hk (by omega) (d1_mod3_zero (by omega)) (by omega) ?_)
  rw [show 2 * 3 ^ k - 3 ^ k = 3 ^ k by omega,
    three_pow_mod_twelve k (by omega), ite_eq_right (by omega)]

-- d2 transitions (k % 4 = 0, 1, 2, 3)
private theorem dead_d2_sub_two_mod1 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 1) :
    Dead (2 * 3 ^ k - 2) := by
  refine seg_dead (seg_d2_entry_two hk)
    (d2_exit_rem0 hk (by omega) (d2_add_mod3 (by omega) rfl) (by omega) ?_)
  rw [d2_rem_eval hk (by decide), three_pow_mod_fifteen k (by omega), ite_eq_left hm]

private theorem dead_d2_sub_four_mod2 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 2) :
    Dead (2 * 3 ^ k - 4) := by
  refine seg_dead (seg_d2_entry_four hk)
    (d2_exit_rem0 hk (by omega) (d2_add_mod3 (by omega) rfl) (by omega) ?_)
  rw [d2_rem_eval hk (by decide), three_pow_mod_fifteen k (by omega),
    ite_eq_right (by omega), ite_eq_left hm]

private theorem dead_d2_sub_one_mod3 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 3) :
    Dead (2 * 3 ^ k - 1) := by
  refine seg_dead (seg_d2_entry_one hk)
    (d2_exit_rem0 hk (by omega) (d2_add_mod3 (by omega) rfl) (by omega) ?_)
  rw [d2_rem_eval hk (by decide), three_pow_mod_fifteen k (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hm]

private theorem dead_d2_sub_seven_mod0 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 0) :
    Dead (2 * 3 ^ k - 7) := by
  refine seg_dead (seg_d2_entry_seven hk)
    (d2_exit_rem0 hk (by omega) (d2_add_mod3 (by omega) rfl) (by omega) ?_)
  rw [d2_rem_eval hk (by decide), three_pow_mod_fifteen k (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem seg_d2_sub_two_mod3 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 3) :
    Seg (2 * 3 ^ k - 2) (3 ^ (k + 1) - 7) := by
  refine seg_trans (seg_d2_entry_two hk)
    (d2_exit_rem9 hk (by omega) (d2_add_mod3 (by omega) rfl) (by omega) ?_)
  rw [d2_rem_eval hk (by decide), three_pow_mod_fifteen k (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hm]

private theorem seg_d2_sub_four_mod3 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 3) :
    Seg (2 * 3 ^ k - 4) (3 ^ (k + 1) - 1) := by
  refine seg_trans (seg_d2_entry_four hk)
    (d2_exit_rem3 hk (by omega) (d2_add_mod3 (by omega) rfl) (by omega) ?_)
  rw [d2_rem_eval hk (by decide), three_pow_mod_fifteen k (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hm]

private theorem seg_d2_sub_seven_mod3 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 3) :
    Seg (2 * 3 ^ k - 7) (3 ^ (k + 1) - 4) := by
  refine seg_trans (seg_d2_entry_seven hk)
    (d2_exit_rem6 hk (by omega) (d2_add_mod3 (by omega) rfl) (by omega) ?_)
  rw [d2_rem_eval hk (by decide), three_pow_mod_fifteen k (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hm]

private theorem seg_d2_zero_mod3 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 3) :
    Seg (2 * 3 ^ k) (3 ^ (k + 1) - 2) := by
  refine d2_exit_rem12 hk (by omega) (d2_mod3_zero (by omega)) (by omega) ?_
  have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ']
  rw [show 3 ^ (k + 1) - 2 * 3 ^ k = 3 ^ k by omega, three_pow_mod_fifteen k (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hm]

private theorem seg_d2_sub_one_mod0 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 0) :
    Seg (2 * 3 ^ k - 1) (3 ^ (k + 1) - 7) := by
  refine seg_trans (seg_d2_entry_one hk)
    (d2_exit_rem9 hk (by omega) (d2_add_mod3 (by omega) rfl) (by omega) ?_)
  rw [d2_rem_eval hk (by decide), three_pow_mod_fifteen k (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem seg_d2_sub_two_mod0 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 0) :
    Seg (2 * 3 ^ k - 2) (3 ^ (k + 1) - 1) := by
  refine seg_trans (seg_d2_entry_two hk)
    (d2_exit_rem3 hk (by omega) (d2_add_mod3 (by omega) rfl) (by omega) ?_)
  rw [d2_rem_eval hk (by decide), three_pow_mod_fifteen k (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem seg_d2_sub_four_mod0 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 0) :
    Seg (2 * 3 ^ k - 4) (3 ^ (k + 1) - 2) := by
  refine seg_trans (seg_d2_entry_four hk)
    (d2_exit_rem12 hk (by omega) (d2_add_mod3 (by omega) rfl) (by omega) ?_)
  rw [d2_rem_eval hk (by decide), three_pow_mod_fifteen k (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem seg_d2_zero_mod0 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 0) :
    Seg (2 * 3 ^ k) (3 ^ (k + 1) - 4) := by
  refine d2_exit_rem6 hk (by omega) (d2_mod3_zero (by omega)) (by omega) ?_
  have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ']
  rw [show 3 ^ (k + 1) - 2 * 3 ^ k = 3 ^ k by omega, three_pow_mod_fifteen k (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem seg_d2_sub_one_mod1 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 1) :
    Seg (2 * 3 ^ k - 1) (3 ^ (k + 1) - 4) := by
  refine seg_trans (seg_d2_entry_one hk)
    (d2_exit_rem6 hk (by omega) (d2_add_mod3 (by omega) rfl) (by omega) ?_)
  rw [d2_rem_eval hk (by decide), three_pow_mod_fifteen k (by omega), ite_eq_left hm]

private theorem seg_d2_sub_four_mod1 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 1) :
    Seg (2 * 3 ^ k - 4) (3 ^ (k + 1) - 7) := by
  refine seg_trans (seg_d2_entry_four hk)
    (d2_exit_rem9 hk (by omega) (d2_add_mod3 (by omega) rfl) (by omega) ?_)
  rw [d2_rem_eval hk (by decide), three_pow_mod_fifteen k (by omega), ite_eq_left hm]

private theorem seg_d2_sub_seven_mod1 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 1) :
    Seg (2 * 3 ^ k - 7) (3 ^ (k + 1) - 2) := by
  refine seg_trans (seg_d2_entry_seven hk)
    (d2_exit_rem12 hk (by omega) (d2_add_mod3 (by omega) rfl) (by omega) ?_)
  rw [d2_rem_eval hk (by decide), three_pow_mod_fifteen k (by omega), ite_eq_left hm]

private theorem seg_d2_zero_mod1 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 1) :
    Seg (2 * 3 ^ k) (3 ^ (k + 1) - 1) := by
  refine d2_exit_rem3 hk (by omega) (d2_mod3_zero (by omega)) (by omega) ?_
  have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ']
  rw [show 3 ^ (k + 1) - 2 * 3 ^ k = 3 ^ k by omega, three_pow_mod_fifteen k (by omega),
    ite_eq_left hm]

private theorem seg_d2_sub_one_mod2 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 2) :
    Seg (2 * 3 ^ k - 1) (3 ^ (k + 1) - 2) := by
  refine seg_trans (seg_d2_entry_one hk)
    (d2_exit_rem12 hk (by omega) (d2_add_mod3 (by omega) rfl) (by omega) ?_)
  rw [d2_rem_eval hk (by decide), three_pow_mod_fifteen k (by omega),
    ite_eq_right (by omega), ite_eq_left hm]

private theorem seg_d2_sub_two_mod2 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 2) :
    Seg (2 * 3 ^ k - 2) (3 ^ (k + 1) - 4) := by
  refine seg_trans (seg_d2_entry_two hk)
    (d2_exit_rem6 hk (by omega) (d2_add_mod3 (by omega) rfl) (by omega) ?_)
  rw [d2_rem_eval hk (by decide), three_pow_mod_fifteen k (by omega),
    ite_eq_right (by omega), ite_eq_left hm]

private theorem seg_d2_sub_seven_mod2 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 2) :
    Seg (2 * 3 ^ k - 7) (3 ^ (k + 1) - 1) := by
  refine seg_trans (seg_d2_entry_seven hk)
    (d2_exit_rem3 hk (by omega) (d2_add_mod3 (by omega) rfl) (by omega) ?_)
  rw [d2_rem_eval hk (by decide), three_pow_mod_fifteen k (by omega),
    ite_eq_right (by omega), ite_eq_left hm]

private theorem seg_d2_zero_mod2 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 2) :
    Seg (2 * 3 ^ k) (3 ^ (k + 1) - 7) := by
  refine d2_exit_rem9 hk (by omega) (d2_mod3_zero (by omega)) (by omega) ?_
  have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ']
  rw [show 3 ^ (k + 1) - 2 * 3 ^ k = 3 ^ k by omega, three_pow_mod_fifteen k (by omega),
    ite_eq_right (by omega), ite_eq_left hm]

-- Climbing the dead tree for k >= 3
private theorem dead_d1_sub_two_mod0 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 0) :
    Dead (3 ^ k - 2) :=
  seg_dead (seg_d1_sub_two_even hk (by omega)) (dead_d2_sub_seven_mod0 hk hm)

private theorem dead_d2_zero_mod3 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 3) :
    Dead (2 * 3 ^ k) :=
  seg_dead (seg_d2_zero_mod3 hk hm) (dead_d1_sub_two_mod0 (by omega) (by omega))

private theorem dead_d1_sub_two_mod3 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 3) :
    Dead (3 ^ k - 2) :=
  seg_dead (seg_d1_sub_two_odd hk (by omega))
    (dead_branch (isChild_two_mul_pow_sub_five (k := k) (by omega))
      (dead_d2_sub_one_mod3 hk hm) (dead_d2_zero_mod3 hk hm))

private theorem dead_d2_sub_one_mod2 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 2) :
    Dead (2 * 3 ^ k - 1) :=
  seg_dead (seg_d2_sub_one_mod2 hk hm) (dead_d1_sub_two_mod3 (by omega) (by omega))

private theorem dead_d1_sub_seven_mod2 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 2) :
    Dead (3 ^ k - 7) :=
  seg_dead (seg_d1_sub_seven_even hk (by omega)) (dead_d2_sub_four_mod2 hk hm)

private theorem dead_d2_sub_four_mod1 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 1) :
    Dead (2 * 3 ^ k - 4) :=
  seg_dead (seg_d2_sub_four_mod1 hk hm) (dead_d1_sub_seven_mod2 (by omega) (by omega))

private theorem dead_d1_sub_one_mod1 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 1) :
    Dead (3 ^ k - 1) :=
  seg_dead (seg_d1_sub_one_odd hk (by omega)) (dead_d2_sub_four_mod1 hk hm)

private theorem dead_d2_sub_two_mod0 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 0) :
    Dead (2 * 3 ^ k - 2) :=
  seg_dead (seg_d2_sub_two_mod0 hk hm) (dead_d1_sub_one_mod1 (by omega) (by omega))

private theorem dead_d1_sub_one_mod0 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 0) :
    Dead (3 ^ k - 1) :=
  seg_dead (seg_d1_sub_one_even hk (by omega)) (dead_d2_sub_two_mod0 hk hm)

private theorem dead_d2_sub_four_mod3 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 3) :
    Dead (2 * 3 ^ k - 4) :=
  seg_dead (seg_d2_sub_four_mod3 hk hm) (dead_d1_sub_one_mod0 (by omega) (by omega))

private theorem dead_d1_sub_one_mod3 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 3) :
    Dead (3 ^ k - 1) :=
  seg_dead (seg_d1_sub_one_odd hk (by omega)) (dead_d2_sub_four_mod3 hk hm)

private theorem dead_d2_sub_seven_mod2 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 2) :
    Dead (2 * 3 ^ k - 7) :=
  seg_dead (seg_d2_sub_seven_mod2 hk hm) (dead_d1_sub_one_mod3 (by omega) (by omega))

private theorem dead_d1_sub_two_mod2 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 2) :
    Dead (3 ^ k - 2) :=
  seg_dead (seg_d1_sub_two_even hk (by omega)) (dead_d2_sub_seven_mod2 hk hm)

private theorem dead_d2_sub_seven_mod1 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 1) :
    Dead (2 * 3 ^ k - 7) :=
  seg_dead (seg_d2_sub_seven_mod1 hk hm) (dead_d1_sub_two_mod2 (by omega) (by omega))

private theorem dead_d1_sub_four_mod1 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 1) :
    Dead (3 ^ k - 4) :=
  seg_dead (seg_d1_sub_four_odd hk (by omega)) (dead_d2_sub_seven_mod1 hk hm)

private theorem dead_d2_zero_mod0 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 0) :
    Dead (2 * 3 ^ k) :=
  seg_dead (seg_d2_zero_mod0 hk hm) (dead_d1_sub_four_mod1 (by omega) (by omega))

private theorem dead_d1_sub_seven_mod1 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 1) :
    Dead (3 ^ k - 7) :=
  seg_dead (seg_d1_sub_seven_odd hk (by omega)) (dead_d2_sub_two_mod1 hk hm)

private theorem dead_d2_sub_one_mod0 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 0) :
    Dead (2 * 3 ^ k - 1) :=
  seg_dead (seg_d2_sub_one_mod0 hk hm) (dead_d1_sub_seven_mod1 (by omega) (by omega))

private theorem dead_d1_sub_four_mod0 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 0) :
    Dead (3 ^ k - 4) :=
  seg_dead (seg_d1_sub_four_even hk (by omega))
    (dead_branch (isChild_two_mul_pow_sub_five (k := k) (by omega))
      (dead_d2_sub_one_mod0 hk hm) (dead_d2_zero_mod0 hk hm))

private theorem dead_d2_sub_seven_mod3 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 3) :
    Dead (2 * 3 ^ k - 7) :=
  seg_dead (seg_d2_sub_seven_mod3 hk hm) (dead_d1_sub_four_mod0 (by omega) (by omega))

private theorem dead_d1_sub_four_mod3 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 3) :
    Dead (3 ^ k - 4) :=
  seg_dead (seg_d1_sub_four_odd hk (by omega)) (dead_d2_sub_seven_mod3 hk hm)

private theorem dead_d2_sub_two_mod2 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 2) :
    Dead (2 * 3 ^ k - 2) :=
  seg_dead (seg_d2_sub_two_mod2 hk hm) (dead_d1_sub_four_mod3 (by omega) (by omega))

private theorem dead_d1_sub_one_mod2 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 2) :
    Dead (3 ^ k - 1) :=
  seg_dead (seg_d1_sub_one_even hk (by omega)) (dead_d2_sub_two_mod2 hk hm)

private theorem dead_d2_zero_mod1 {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 1) :
    Dead (2 * 3 ^ k) :=
  seg_dead (seg_d2_zero_mod1 hk hm) (dead_d1_sub_one_mod2 (by omega) (by omega))

-- Main 4-exponent cycle from 3^k - 7 to 3^(k+4) - 7 for k >= 3, k % 4 = 3
private theorem seg_cycle_step {k : ℕ} (hk : 3 ≤ k) (hm : k % 4 = 3) :
    Seg (3 ^ k - 7) (3 ^ (k + 4) - 7) := by
  have s1 : Seg (3 ^ k - 7) (2 * 3 ^ k - 2) := seg_d1_sub_seven_odd hk (by omega)
  have s2 : Seg (2 * 3 ^ k - 2) (3 ^ (k + 1) - 7) := seg_d2_sub_two_mod3 hk hm
  have s3 : Seg (3 ^ (k + 1) - 7) (2 * 3 ^ (k + 1) - 4) :=
    seg_d1_sub_seven_even (by omega) (by omega)
  have s4 : Seg (2 * 3 ^ (k + 1) - 4) (3 ^ (k + 2) - 2) :=
    seg_d2_sub_four_mod0 (by omega) (by omega)
  have s5 : Seg (3 ^ (k + 2) - 2) (2 * 3 ^ (k + 2) - 5) :=
    seg_d1_sub_two_odd (by omega) (by omega)
  have s6 : Seg (2 * 3 ^ (k + 2) - 5) (3 ^ (k + 3) - 4) :=
    seg_branch_right (isChild_two_mul_pow_sub_five (k := k + 2) (by omega))
      (dead_d2_zero_mod1 (by omega) (by omega))
      (seg_d2_sub_one_mod1 (by omega) (by omega))
  have s7 : Seg (3 ^ (k + 3) - 4) (2 * 3 ^ (k + 3) - 5) :=
    seg_d1_sub_four_even (by omega) (by omega)
  have s8 : Seg (2 * 3 ^ (k + 3) - 5) (3 ^ (k + 4) - 7) :=
    seg_branch_left (isChild_two_mul_pow_sub_five (k := k + 3) (by omega))
      (dead_d2_sub_one_mod2 (by omega) (by omega))
      (seg_d2_zero_mod2 (by omega) (by omega))
  exact seg_trans s1 (seg_trans s2 (seg_trans s3 (seg_trans s4
    (seg_trans s5 (seg_trans s6 (seg_trans s7 s8))))))

-- Concrete initial prefix from 1 to 20 = 3^3 - 7 (and dead branches 6 -> 23, 17 -> 25)
private theorem seg_init : Seg 1 (3 ^ 3 - 7) := by
  have h1 : ∀ m, IsChild 1 m ↔ m = 5 ∨ m = 6 := isChild_of_cand_one_two
    (by unfold IsCommaCandidate commaMsd; decide)
    (by unfold IsCommaCandidate commaMsd; decide)
    (by unfold IsCommaCandidate commaMsd; decide) rfl rfl
  have h6 : Seg 6 (3 ^ 3 - 4) :=
    seg_trans (seg_step (isChild_of_cand_two (by unfold IsCommaCandidate commaMsd; decide)
      (by unfold IsCommaCandidate commaMsd; decide)
      (by unfold IsCommaCandidate commaMsd; decide) rfl))
    (seg_trans (seg_step (isChild_of_cand_one (by unfold IsCommaCandidate commaMsd; decide)
      (by unfold IsCommaCandidate commaMsd; decide)
      (by unfold IsCommaCandidate commaMsd; decide) rfl))
    (seg_trans (seg_step (isChild_of_cand_one (by unfold IsCommaCandidate commaMsd; decide)
      (by unfold IsCommaCandidate commaMsd; decide)
      (by unfold IsCommaCandidate commaMsd; decide) rfl))
    (seg_trans (seg_step (isChild_of_cand_two (by unfold IsCommaCandidate commaMsd; decide)
      (by unfold IsCommaCandidate commaMsd; decide)
      (by unfold IsCommaCandidate commaMsd; decide) rfl))
    (seg_step (isChild_of_cand_two (by unfold IsCommaCandidate commaMsd; decide)
      (by unfold IsCommaCandidate commaMsd; decide)
      (by unfold IsCommaCandidate commaMsd; decide) rfl)))))
  have hd6 : Dead 6 := seg_dead h6 (dead_d1_sub_four_mod3 (by decide) (by decide))
  have h17 : Seg 17 (3 ^ 3 - 2) :=
    seg_step (isChild_of_cand_two (by unfold IsCommaCandidate commaMsd; decide)
      (by unfold IsCommaCandidate commaMsd; decide)
      (by unfold IsCommaCandidate commaMsd; decide) rfl)
  have hd17 : Dead 17 := seg_dead h17 (dead_d1_sub_two_mod3 (by decide) (by decide))
  have h18 : Seg 18 (3 ^ 3 - 7) :=
    seg_step (isChild_of_cand_two (by unfold IsCommaCandidate commaMsd; decide)
      (by unfold IsCommaCandidate commaMsd; decide)
      (by unfold IsCommaCandidate commaMsd; decide) rfl)
  have h13 : ∀ m, IsChild 13 m ↔ m = 17 ∨ m = 18 := isChild_of_cand_one_two
    (by unfold IsCommaCandidate commaMsd; decide)
    (by unfold IsCommaCandidate commaMsd; decide)
    (by unfold IsCommaCandidate commaMsd; decide) rfl rfl
  have h5 : Seg 5 13 :=
    seg_trans (seg_step (isChild_of_cand_one (by unfold IsCommaCandidate commaMsd; decide)
      (by unfold IsCommaCandidate commaMsd; decide)
      (by unfold IsCommaCandidate commaMsd; decide) rfl))
    (seg_step (isChild_of_cand_one (by unfold IsCommaCandidate commaMsd; decide)
      (by unfold IsCommaCandidate commaMsd; decide)
      (by unfold IsCommaCandidate commaMsd; decide) rfl))
  exact seg_branch_right h1 hd6 (seg_trans h5 (seg_branch_left h13 hd17 h18))

private def chainPt : ℕ → ℕ
  | 0 => 1
  | m + 1 => 3 ^ (4 * m + 3) - 7

private theorem chainPt_seg (m : ℕ) : Seg (chainPt m) (chainPt (m + 1)) := by
  cases m with
  | zero => exact seg_init
  | succ m =>
    have h := seg_cycle_step (k := 4 * m + 3) (by omega) (by omega)
    simpa only [chainPt, show 4 * m + 3 + 4 = 4 * (m + 1) + 3 by omega] using h

end CommaSequenceBaseThreePath

/-- **There is a unique infinite comma-child path from 1 in base 3.** There is exactly one
sequence $a_0, a_1, \dots$ of natural numbers with $a_0 = 1$ such that for every $i$ there is a
comma candidate digit $y$ of $a_i$ in base $3$ with $a_{i+1} = a_i + 3\,(a_i \bmod 3) + y$,
that is, each $a_{i+1}$ is a base-3 comma-child of $a_i$.

The paper also describes this path (at branch points it alternately takes the lower and the
higher child); that description is not part of this statement.

Source: Éric Angelini, Michael S. Branicky, Giovanni Resta, N. J. A. Sloane, and
David W. Wilson, *The Comma Sequence: A Simple Sequence with Bizarre Properties*, The Fibonacci
Quarterly 62 (2024), no. 3, Theorem 10.1 (`fq-2024-sloane05302024-thm-10.1`). -/
public theorem existsUnique_commaChild_path_base_three :
    ∃! a : ℕ → ℕ, a 0 = 1 ∧
      ∀ i, ∃ y : Fin 3, IsCommaCandidate 3 (a i) y ∧ a (i + 1) = a i + 3 * (a i % 3) + y.val :=
  CommaSequenceBaseThreePath.existsUnique_of_segChain
    CommaSequenceBaseThreePath.chainPt CommaSequenceBaseThreePath.chainPt_seg

end

end MetaMathlibExt
