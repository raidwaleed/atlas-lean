/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Canonical.Induction
public import MathlibExt.GroupTheory.FreeBurnside.CyclicFreeProduct
import Mathlib.Tactic

/-!
# Rank one of the iterated small cancellation induction

The relators of rank one are the `n`-th powers of the letters, and the canonical words of rank
one are the reduced words in which no letter occurs `(n + 1) / 2` times in a row. The facts of
rank one used later hold for any data with these roots and canonical words.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal

/- The roots of the relators of rank one: the single letters. -/
def rootOne : Set Word := {a | ∃ l : Letter, a = [l]}

/- The canonical words of rank one: reduced words in which no letter occurs `(n + 1) / 2` times in
a row. -/
def canOne (n : ℕ) : Set Word :=
  {w | FreeGroup.IsReduced w ∧ ∀ l : Letter, ¬ List.replicate ((n + 1) / 2) l <:+: w}

/- A letter is not a proper power in the free group. -/
theorem primitive_singleton (l : Letter) : Primitive [l] := by
  refine ⟨FreeGroup.IsCyclicallyReduced.singleton, by simp, fun g k hk => ?_⟩
  let φ : FreeGroup (Fin 2) →* Multiplicative (Fin 2 → ℤ) :=
    FreeGroup.lift fun j => Multiplicative.ofAdd (Pi.single j 1)
  have h := congrArg φ hk
  obtain ⟨i, b⟩ := l
  have hl : φ (FreeGroup.mk [(i, b)]) =
      Multiplicative.ofAdd (Pi.single i (if b then 1 else -1)) := by
    cases b
    · change φ (FreeGroup.of i)⁻¹ = _
      simp [φ, FreeGroup.lift_apply_of, ← ofAdd_neg, Pi.single_neg]
    · change φ (FreeGroup.of i) = _
      simp [φ, FreeGroup.lift_apply_of]
  rw [hl, map_pow] at h
  have h2 := congrArg Multiplicative.toAdd h
  rw [toAdd_ofAdd, toAdd_pow] at h2
  have hi := congrFun h2 i
  simp only [Pi.single_eq_same, Pi.smul_apply, nsmul_eq_mul] at hi
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hi
    have : (k : ℤ) * (-(Multiplicative.toAdd (φ g) i)) = 1 := by linarith
    have := Int.eq_one_of_mul_eq_one_right (by positivity) this
    exact_mod_cast this
  · simp only [↓reduceIte] at hi
    have := Int.eq_one_of_mul_eq_one_right (by positivity) hi.symm
    exact_mod_cast this

/- A power of a letter is a repeated letter. -/
theorem wpow_singleton (l : Letter) (k : ℕ) : wpow [l] k = List.replicate k l := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wpow, List.replicate_succ, List.flatten_cons, ← wpow, ih]; rfl

/- Rank one of the induction: data whose rank-one roots are the letters and whose canonical words
of rank one are `canOne n` have the facts of rank one used later. -/
theorem used_one {D : Data} {n : ℕ} (hn : 1 ≤ n) (hb : D.Base) (hroot : D.Root 1 = rootOne)
    (hcan : D.Can 1 = canOne n) : D.Used n 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rw [hroot] at ha
    obtain ⟨l, rfl⟩ := ha
    exact primitive_singleton l
  · intro A hA himm
    rw [hcan]
    simp only [Nat.sub_self, hb.Can_zero, Set.mem_ofPred_eq] at hA
    refine ⟨hA, fun l hl => himm _ hl ⟨[l], by rw [hroot]; exact ⟨l, rfl⟩,
      ⟨(n + 1) / 2, by rw [wpow_singleton]⟩, ?_⟩⟩
    simp only [List.length_replicate, List.length_singleton, Nat.cast_one, mul_one, τ]
    have : (n : ℚ) / 2 ≤ (((n + 1) / 2 : ℕ) : ℚ) + 1 / 2 := by
      have h2 : n ≤ 2 * ((n + 1) / 2) := by omega
      have h3 : (n : ℚ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℚ) := by exact_mod_cast h2
      linarith
    push_cast
    linarith
  · intro A hA u hu hne hmem
    rw [hcan] at hA
    have hle : D.N n 1 ≤
        Subgroup.normalClosure (Set.range fun i : Fin 2 => FreeGroup.of i ^ n) := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro g ⟨j, hj1, hj2, a, ha, rfl⟩
      obtain rfl : j = 1 := by omega
      rw [hroot] at ha
      obtain ⟨⟨i, b⟩, rfl⟩ := ha
      rw [mk_wpow]
      cases b
      · have : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
        rw [this, inv_pow]
        exact Subgroup.inv_mem _ (Subgroup.subset_normalClosure ⟨i, rfl⟩)
      · exact Subgroup.subset_normalClosure ⟨i, rfl⟩
    refine mk_not_mem_normalClosure_pow_of hne (hA.1.infix hu) (fun l hl => ?_) (hle hmem)
    refine hA.2 l (List.IsInfix.trans ?_ (hl.trans hu))
    have hk : (n + 1) / 2 ≤ n := by omega
    refine List.IsPrefix.isInfix ?_
    rw [List.prefix_iff_eq_take, List.length_replicate, List.take_replicate, min_eq_left hk]

/- `x` cyclically contains `u`: `u` is a factor of a cyclic shift of `x`. -/
def CyclContains (x u : Word) : Prop := ∃ k, u <:+: x.rotate k

namespace Data

variable (D : Data)

/- The cyclically canonical words of rank `i` (their Definition 4.2). -/
def Cycl (i : ℕ) : Set Word :=
  {A | FreeGroup.IsCyclicallyReduced A ∧ (i = 0 ∨ ((∃ W ∈ D.Can i, wpow A τ <:+: W) ∧
    ∃ A₁ K, Primitive A₁ ∧ (∀ j, 1 ≤ j → j ≤ i → A₁ ∉ D.Root j) ∧ A = wpow A₁ K))}

/- The roots of rank `r` are those that Section 4.3 of the source defines. -/
def RootSpec (r : ℕ) : Prop :=
  (r = 1 → D.Root 1 = rootOne) ∧
  (r = 2 → D.Root 2 = {x | x ∈ D.Cycl 1 ∧ Primitive x ∧ 1 < x.length ∧
    ∀ a ∈ D.Cycl 0, a ≠ [] → ¬ CyclContains x (wpow a τ)}) ∧
  (3 ≤ r → D.Root r = {x | x ∈ D.Cycl (r - 1) ∧ Primitive x ∧
    ∀ a ∈ D.Cycl 0, Primitive a → CyclContains x (wpow a τ) →
      ∃ j, 1 ≤ j ∧ j ≤ r - 1 ∧ a ∈ D.Root j})

variable {D}

/- No nesting in one rank (their Corollary 4.6): for roots `x`, `y` of the same rank `i ≥ 1`, `y`
does not cyclically contain `x ^ τ`. -/
theorem not_cyclContains_of_root {i : ℕ} (hi : 1 ≤ i) (hspec : D.RootSpec i)
    (hprim : ∀ a ∈ D.Root i, Primitive a) (hdisj : ∀ j < i, Disjoint (D.Root j) (D.Root i))
    {x y : Word} (hx : x ∈ D.Root i) (hy : y ∈ D.Root i) : ¬ CyclContains y (wpow x τ) := by
  rintro ⟨k, hk⟩
  have hx0 : x ≠ [] := (hprim x hx).2.1
  rcases Nat.lt_or_ge i 3 with h3 | h3
  · interval_cases i
    · rw [hspec.1 rfl] at hy
      obtain ⟨l, rfl⟩ := hy
      have hl := hk.length_le
      rw [List.length_rotate, wpow_length] at hl
      have : 1 ≤ x.length := List.length_pos_iff.mpr hx0
      simp only [τ, List.length_singleton] at hl
      omega
    · rw [hspec.2.1 rfl] at hy
      exact hy.2.2.2 x ⟨(hprim x hx).1, Or.inl rfl⟩ hx0 ⟨k, hk⟩
  · rw [hspec.2.2 h3] at hy
    obtain ⟨j, hj1, hj2, hj⟩ :=
      hy.2.2 x ⟨(hprim x hx).1, Or.inl rfl⟩ (hprim x hx) ⟨k, hk⟩
    exact Set.disjoint_left.mp (hdisj j (by omega)) hj hx

/- **Common parts of relators of one rank** (their Lemma 4.10): for distinct roots `x`, `y` of the
same rank `i ≥ 1` with `|x| ≤ |y|`, a common prefix of `x ^ n` and `y ^ n` is shorter than both
`2 |y|` and `(τ + 1) |x|`. -/
private theorem length_common_prefix_lt_min {i n : ℕ} (hi : 1 ≤ i) (hspec : D.RootSpec i)
    (hprim : ∀ a ∈ D.Root i, Primitive a) (hdisj : ∀ j < i, Disjoint (D.Root j) (D.Root i))
    {x y c : Word} (hx : x ∈ D.Root i) (hy : y ∈ D.Root i) (hxy : x ≠ y)
    (hxy' : x.length ≤ y.length)
    (hcx : c <+: wpow x n) (hcy : c <+: wpow y n) :
    c.length < min ((τ + 1) * x.length) (2 * y.length) := by
  have hτ : τ = 15 := rfl
  have hx0 : 0 < x.length := List.length_pos_iff.mpr (hprim x hx).2.1
  have h1 := length_common_prefix_lt (hprim x hx) (hprim y hy) hxy hcx hcy
  have h2 : c.length < 2 * y.length := by omega
  refine lt_min ?_ h2
  by_contra hc
  push Not at hc
  have hyx : τ * x.length < y.length := by
    have : x.length.gcd y.length ≥ 1 := Nat.gcd_pos_of_pos_left _
      (List.length_pos_iff.mpr (hprim x hx).2.1)
    simp only [hτ] at hc ⊢
    omega
  -- `x ^ τ` is a prefix of `c`, hence of `y`
  have hpre_c : wpow x τ <+: c := by
    have hτn : τ ≤ n := by
      by_contra hn
      push Not at hn
      have := hcx.length_le
      rw [wpow_length] at this
      have : n * x.length ≤ τ * x.length := Nat.mul_le_mul_right _ hn.le
      simp only [hτ] at hc this ⊢
      omega
    exact List.prefix_of_prefix_length_le (wpow_prefix x hτn) hcx
      (by rw [wpow_length]; simp only [hτ] at hc ⊢; nlinarith)
  have hpre_y : wpow x τ <+: y := by
    have hny : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · have := hcx.length_le
        rw [wpow_length, zero_mul] at this
        simp only [hτ] at hc
        omega
      · exact h
    have hyn : y <+: wpow y n := by
      obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hny
      rw [wpow, List.replicate_succ, List.flatten_cons]
      exact List.prefix_append _ _
    exact List.prefix_of_prefix_length_le (hpre_c.trans hcy) hyn (by rw [wpow_length]; omega)
  exact not_cyclContains_of_root hi hspec hprim hdisj hx hy ⟨0, by
    rw [List.rotate_zero]; exact hpre_y.isInfix⟩

/- A cyclically canonical word of rank `i` is not a root of rank `1, …, i` (their
Lemma 4.3 (4)). -/
theorem not_mem_root_of_mem_cycl {i : ℕ} (hi : 1 ≤ i)
    (hprim : ∀ j, 1 ≤ j → j ≤ i → ∀ a ∈ D.Root j, Primitive a) {A : Word} (hA : A ∈ D.Cycl i)
    {j : ℕ} (hj1 : 1 ≤ j) (hji : j ≤ i) : A ∉ D.Root j := by
  intro hAj
  rcases hA.2 with h0 | ⟨-, A₁, K, hA₁, hnot, rfl⟩
  · omega
  have hK : K = 1 := (hprim j hj1 hji _ hAj).2.2 (FreeGroup.mk A₁) K (by rw [mk_wpow])
  subst hK
  have : wpow A₁ 1 = A₁ := by simp [wpow]
  rw [this] at hAj
  exact hnot j hj1 hji hAj

/- Cyclically canonical words of rank `i` are cyclically canonical of rank `i - 1` (their
Lemma 4.3 (1)). -/
private theorem cycl_subset {i : ℕ} (hsub : D.Can i ⊆ D.Can (i - 1)) : D.Cycl i ⊆ D.Cycl
    (i - 1) := by
  rintro A ⟨hcr, h | ⟨⟨W, hW, hAW⟩, A₁, K, hA₁, hnot, hA⟩⟩
  · subst h; exact ⟨hcr, Or.inl rfl⟩
  · refine ⟨hcr, ?_⟩
    rcases Nat.eq_zero_or_pos (i - 1) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨⟨W, hsub hW, hAW⟩, A₁, K, hA₁, fun j hj1 hj2 => hnot j hj1 (by omega), hA⟩

/- A cyclic shift of `x` is a factor of `x x`. -/
theorem rotate_infix_append_self (x : Word) (k : ℕ) : x.rotate k <:+: x ++ x := by
  rw [List.rotate_eq_drop_append_take_mod]
  set m := k % x.length
  refine ⟨x.take m, x.drop m, ?_⟩
  calc x.take m ++ (x.drop m ++ x.take m) ++ x.drop m =
        (x.take m ++ x.drop m) ++ (x.take m ++ x.drop m) := by simp only [List.append_assoc]
    _ = x ++ x := by rw [List.take_append_drop]

/- `x x` is a factor of `x ^ τ`. -/
private theorem append_self_infix_wpow (x : Word) : x ++ x <:+: wpow x τ := by
  refine (List.IsPrefix.isInfix ?_)
  have : wpow x τ = x ++ x ++ wpow x (τ - 2) := by
    simp only [wpow, τ]
    rw [show (15 : ℕ) = 1 + 1 + 13 from rfl, List.replicate_add, List.replicate_add]
    simp
  rw [this]
  exact List.prefix_append _ _

/- Cyclic containment of powers is transitive through `τ`-th powers. -/
private theorem cyclContains_trans {x a u : Word} (hxa : CyclContains x (wpow a τ))
    (hau : CyclContains a u) : CyclContains x u := by
  obtain ⟨k, hk⟩ := hxa
  obtain ⟨k', hk'⟩ := hau
  exact ⟨k, hk'.trans ((rotate_infix_append_self a k').trans
    ((append_self_infix_wpow a).trans hk))⟩

/- Nested relators (their Lemma 4.7, for rank `r ≥ 3`): a primitive cyclically canonical word of
rank `r - 1` is a root of rank at most `r`, or cyclically contains the `τ`-th power of a root of
rank `r`. -/
theorem root_or_cyclContains {r : ℕ} (hr : 3 ≤ r) (hspec : D.RootSpec r) :
    ∀ (N : ℕ) (x : Word), x.length ≤ N → x ∈ D.Cycl (r - 1) → Primitive x →
      (∃ j, 1 ≤ j ∧ j ≤ r ∧ x ∈ D.Root j) ∨ ∃ a ∈ D.Root r, CyclContains x (wpow a τ) := by
  intro N
  induction N with
  | zero =>
    intro x hx _ hxp
    exact absurd (List.length_eq_zero_iff.mp (by omega)) hxp.2.1
  | succ N ih =>
    intro x hxN hx hxp
    by_cases hC : ∃ a, a ∈ D.Cycl 0 ∧ Primitive a ∧ (∀ j, 1 ≤ j → j ≤ r - 1 → a ∉ D.Root j) ∧
        CyclContains x (wpow a τ)
    · obtain ⟨a, ha0, hap, hanot, hxa⟩ := hC
      have hlen : a.length < x.length := by
        obtain ⟨k, hk⟩ := hxa
        have h1 := hk.length_le
        rw [wpow_length, List.length_rotate] at h1
        have : 0 < a.length := List.length_pos_iff.mpr hap.2.1
        simp only [τ] at h1
        omega
      have haC : a ∈ D.Cycl (r - 1) := by
        refine ⟨hap.1, Or.inr ⟨?_, a, 1, hap, hanot, by simp [wpow]⟩⟩
        rcases hx.2 with h0 | ⟨⟨W, hW, hxW⟩, -⟩
        · omega
        · obtain ⟨k, hk⟩ := hxa
          exact ⟨W, hW, hk.trans ((rotate_infix_append_self x k).trans
            ((append_self_infix_wpow x).trans hxW))⟩
      rcases ih a (by omega) haC hap with ⟨j, hj1, hj2, hj⟩ | ⟨b, hb, hab⟩
      · have hjr : j = r := by
          by_contra hne
          exact hanot j hj1 (by omega) hj
        subst hjr
        exact Or.inr ⟨a, hj, hxa⟩
      · exact Or.inr ⟨b, hb, cyclContains_trans hxa hab⟩
    · push Not at hC
      refine Or.inl ⟨r, by omega, le_rfl, ?_⟩
      rw [hspec.2.2 hr]
      refine ⟨hx, hxp, fun a ha0 hap hxa => ?_⟩
      by_contra hno
      push Not at hno
      exact hC a ha0 hap (fun j hj1 hj2 hj => hno j hj1 hj2 hj) hxa

/- Roots of rank `r ≥ 4` nest roots of rank `r - 1` (their Corollary 4.8): such a root cyclically
contains the `τ`-th power of a root of rank `r - 1`. -/
theorem exists_root_pred_of_root {r : ℕ} (hr : 4 ≤ r) (hspec_r : D.RootSpec r)
    (hspec : D.RootSpec (r - 1)) (hsub : D.Can (r - 1) ⊆ D.Can (r - 1 - 1))
    (hdisj : ∀ j < r, Disjoint (D.Root j) (D.Root r)) {x : Word} (hx : x ∈ D.Root r) :
    ∃ a ∈ D.Root (r - 1), CyclContains x (wpow a τ) := by
  have hx' := hx
  rw [hspec_r.2.2 (by omega)] at hx'
  obtain ⟨hxC, hxp, -⟩ := hx'
  rcases root_or_cyclContains (r := r - 1) (by omega) hspec x.length x le_rfl
      (cycl_subset hsub hxC) hxp with ⟨j, hj1, hj2, hj⟩ | h
  · exact absurd hx (Set.disjoint_left.mp (hdisj j (by omega)) hj)
  · exact h

/- A factor of a power of `y` that is no longer than `y` lies in a cyclic shift of `y`. -/
theorem cyclContains_of_infix_wpow {y u : Word} (hlen : u.length ≤ y.length) :
    ∀ (n : ℕ) (s t : Word), s ++ u ++ t = wpow y n → CyclContains y u := by
  intro n
  induction n with
  | zero =>
    intro s t h
    have : u = [] := by
      have := congrArg List.length h
      simp only [wpow, List.replicate_zero, List.flatten_nil, List.length_nil,
        List.length_append] at this
      exact List.length_eq_zero_iff.mp (by omega)
    exact ⟨0, by rw [this]; exact List.nil_infix⟩
  | succ n ih =>
    intro s t h
    rw [wpow, List.replicate_succ, List.flatten_cons, ← wpow] at h
    rcases Nat.lt_or_ge s.length y.length with hs | hs
    · refine ⟨s.length, List.IsPrefix.isInfix ?_⟩
      have h1 : u <+: (y.drop s.length ++ wpow y n) := by
        have := congrArg (List.drop s.length) h
        rw [List.append_assoc, List.drop_left, List.drop_append_of_le_length hs.le] at this
        rw [← this]
        exact List.prefix_append _ _
      rw [List.rotate_eq_drop_append_take hs.le]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [wpow, List.replicate_zero, List.flatten_nil, List.append_nil] at h1
        exact h1.trans (List.prefix_append _ _)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [wpow, List.replicate_succ, List.flatten_cons, ← wpow] at h1
        have h2 : y.drop s.length ++ y.take s.length <+:
            y.drop s.length ++ (y ++ wpow y m) := by
          rw [List.prefix_append_right_inj]
          exact (List.take_prefix _ _).trans (List.prefix_append _ _)
        exact List.prefix_of_prefix_length_le h1 h2 (by
          simp only [List.length_append, List.length_drop, List.length_take]
          omega)
    · obtain ⟨s', hs'⟩ : ∃ s', s = y ++ s' := by
        have hpre : y <+: s := by
          have h3 : y <+: s ++ u ++ t := by rw [h]; exact List.prefix_append _ _
          rw [List.append_assoc] at h3
          exact List.prefix_of_prefix_length_le h3 (List.prefix_append _ _) hs
        obtain ⟨s', hs'⟩ := hpre
        exact ⟨s', hs'.symm⟩
      subst hs'
      exact ih s' t (by simpa [List.append_assoc] using h)

/- **Common parts across ranks** (their Corollary 4.11, for ranks `i ≥ 3`): let `x` be a primitive
cyclically canonical word of rank `i - 1` that is no root of rank `≤ i`, and `y` a root of rank `i`.
A common prefix of `x ^ n` and `y ^ n` is shorter than `2 |x|`. -/
private theorem length_common_prefix_lt_two_mul_of_cycl {i n : ℕ} (hi : 3 ≤ i) (hn : 2 ≤ n)
    (hspec : D.RootSpec i) (hprim : ∀ a ∈ D.Root i, Primitive a)
    (hdisj : ∀ j < i, Disjoint (D.Root j) (D.Root i)) {x y c : Word} (hx : x ∈ D.Cycl (i - 1))
    (hxp : Primitive x) (hxnot : ∀ j, 1 ≤ j → j ≤ i → x ∉ D.Root j) (hy : y ∈ D.Root i)
    (hcx : c <+: wpow x n) (hcy : c <+: wpow y n) : c.length < 2 * x.length := by
  by_contra hle
  push Not at hle
  rcases root_or_cyclContains hi hspec x.length x le_rfl hx hxp with ⟨j, hj1, hj2, hj⟩ |
      ⟨a, ha, k, hxa⟩
  · exact hxnot j hj1 hj2 hj
  have hxy : x ≠ y := fun h => hxnot i (by omega) le_rfl (h ▸ hy)
  have hfw := length_common_prefix_lt hxp (hprim y hy) hxy hcx hcy
  have hxy_len : x.length < y.length := by omega
  have hx2 : wpow x 2 = x ++ x := by simp [wpow]
  have h2c : x ++ x <+: c := by
    rw [← hx2]
    exact List.prefix_of_prefix_length_le (wpow_prefix x hn) hcx (by rw [wpow_length]; omega)
  obtain ⟨s, t, hst⟩ : wpow a τ <:+: wpow y n :=
    hxa.trans ((rotate_infix_append_self x k).trans (h2c.trans hcy).isInfix)
  have hlen : (wpow a τ).length ≤ y.length := by
    have := hxa.length_le
    rw [List.length_rotate] at this
    omega
  exact not_cyclContains_of_root (by omega) hspec hprim hdisj ha hy
    (cyclContains_of_infix_wpow hlen n s t hst)

/- A power is cut into two powers. -/
theorem wpow_add (b : Word) (p q : ℕ) : wpow b (p + q) = wpow b p ++ wpow b q := by
  rw [wpow, List.replicate_add, List.flatten_append]; rfl

/- A power of a power. -/
theorem wpow_wpow (b : Word) (k m : ℕ) : wpow (wpow b k) m = wpow b (k * m) := by
  induction m with
  | zero => simp [wpow]
  | succ m ih =>
    rw [wpow, List.replicate_succ, List.flatten_cons, ← wpow, ih, mul_add, mul_one, add_comm,
      wpow_add]

/- A nonempty cyclically reduced word is a positive power of a primitive word. -/
theorem exists_primitive_root : ∀ (N : ℕ) (a : Word), a.length ≤ N →
    FreeGroup.IsCyclicallyReduced a → a ≠ [] → ∃ b k, Primitive b ∧ 1 ≤ k ∧ a = wpow b k := by
  intro N
  induction N with
  | zero => intro a ha _ hne; exact absurd (List.length_eq_zero_iff.mp (by omega)) hne
  | succ N ih =>
    intro a hlen hcr hne
    by_cases hp : Primitive a
    · exact ⟨a, 1, hp, le_rfl, by simp [wpow]⟩
    have hnp : ¬ ∀ (g : FreeGroup (Fin 2)) (m : ℕ), FreeGroup.mk a = g ^ m → m = 1 :=
      fun h => hp ⟨hcr, hne, h⟩
    push Not at hnp
    obtain ⟨g, m, hgm, hm1⟩ := hnp
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hgm
      apply hne
      rw [← hcr.isReduced.reduce_eq, FreeGroup.reduce.sound (hgm.trans FreeGroup.one_eq_mk)]
      rfl
    set L := g.toWord with hL
    have hred : FreeGroup.IsReduced L := FreeGroup.isReduced_toWord
    have hword : a = FreeGroup.reduceCyclically.conjugator L ++
        (List.replicate m (FreeGroup.reduceCyclically L)).flatten ++
        FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator L) := by
      have h2 : FreeGroup.mk a = FreeGroup.mk (wpow L m) := by
        rw [hgm, mk_wpow, hL, FreeGroup.mk_toWord]
      have h3 := FreeGroup.reduce.sound h2
      rw [hcr.isReduced.reduce_eq, wpow, FreeGroup.reduceCyclically.reduce_flatten_replicate hred]
        at h3
      simpa only [hm0, ↓reduceIte] using h3
    have hconj : FreeGroup.reduceCyclically.conjugator L = [] := by
      by_contra hc
      obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hc
      have hhead : a.head? = some x := by rw [hword, hx]; simp
      have hlast : a.getLast? = some (x.1, !x.2) := by
        rw [hword, hx, FreeGroup.invRev_cons]
        simp [FreeGroup.invRev, List.getLast?_cons, List.getLast?_append]
      have := hcr.2 (x.1, !x.2) (by rw [hlast]; simp) x (by rw [hhead]; simp) rfl
      cases hx2 : x.2 <;> simp [hx2] at this
    rw [hconj] at hword
    simp only [List.nil_append, FreeGroup.invRev, List.reverse_nil, List.map_nil,
      List.append_nil] at hword
    set c := FreeGroup.reduceCyclically L with hcdef
    have hc_ne : c ≠ [] := by
      rintro h
      rw [h] at hword
      apply hne
      rw [hword]
      simp
    have hclen : c.length < a.length := by
      have hc1 : 1 ≤ c.length := List.length_pos_iff.mpr hc_ne
      have hm2 : 2 ≤ m := by omega
      have : a.length = m * c.length := by rw [hword]; exact wpow_length c m
      nlinarith
    obtain ⟨b, k, hb, hk, hcb⟩ :=
      ih c (by omega) (FreeGroup.reduceCyclically.isCyclicallyReduced hred) hc_ne
    refine ⟨b, k * m, hb, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
    rw [← wpow_wpow, ← hcb]
    exact hword

/- Nested relators in rank two (their Lemma 4.7 for `r = 2`): a primitive cyclically canonical
word of rank one is a root of rank one or two, or cyclically contains the `τ`-th power of one. -/
theorem root_or_cyclContains_two (hspec1 : D.RootSpec 1) (hspec2 : D.RootSpec 2) :
    ∀ (N : ℕ) (x : Word), x.length ≤ N → x ∈ D.Cycl 1 → Primitive x →
      (x ∈ D.Root 1 ∨ x ∈ D.Root 2) ∨
        ∃ a, (a ∈ D.Root 1 ∨ a ∈ D.Root 2) ∧ CyclContains x (wpow a τ) := by
  intro N
  induction N with
  | zero =>
    intro x hx _ hxp
    exact absurd (List.length_eq_zero_iff.mp (by omega)) hxp.2.1
  | succ N ih =>
    intro x hxN hx hxp
    by_cases hC : ∃ a ∈ D.Cycl 0, a ≠ [] ∧ CyclContains x (wpow a τ)
    · obtain ⟨a, ha0, hane, hxa⟩ := hC
      obtain ⟨b, k, hb, hk, rfl⟩ := exists_primitive_root _ a le_rfl ha0.1 hane
      have hxb : CyclContains x (wpow b τ) := by
        obtain ⟨j, hj⟩ := hxa
        refine ⟨j, List.IsInfix.trans ?_ hj⟩
        rw [wpow_wpow]
        exact (wpow_prefix b (by nlinarith : τ ≤ k * τ)).isInfix
      by_cases hb1 : b ∈ D.Root 1
      · exact Or.inr ⟨b, Or.inl hb1, hxb⟩
      have hlen : b.length < x.length := by
        obtain ⟨j, hj⟩ := hxb
        have h1 := hj.length_le
        rw [wpow_length, List.length_rotate] at h1
        have : 0 < b.length := List.length_pos_iff.mpr hb.2.1
        simp only [τ] at h1
        omega
      have hbC : b ∈ D.Cycl 1 := by
        refine ⟨hb.1, Or.inr ⟨?_, b, 1, hb, fun j hj1 hj2 => by
          obtain rfl : j = 1 := by omega
          exact hb1, by simp [wpow]⟩⟩
        rcases hx.2 with h0 | ⟨⟨W, hW, hxW⟩, -⟩
        · omega
        · obtain ⟨j, hj⟩ := hxb
          exact ⟨W, hW, hj.trans ((rotate_infix_append_self x j).trans
            ((append_self_infix_wpow x).trans hxW))⟩
      rcases ih b (by omega) hbC hb with (h | h) | ⟨c, hc, hbc⟩
      · exact absurd h hb1
      · exact Or.inr ⟨b, Or.inr h, hxb⟩
      · exact Or.inr ⟨c, hc, cyclContains_trans hxb hbc⟩
    · push Not at hC
      left
      rcases Nat.lt_or_ge x.length 2 with h2 | h2
      · left
        rw [hspec1.1 rfl]
        have hx1 : x.length = 1 := by
          have : 0 < x.length := List.length_pos_iff.mpr hxp.2.1
          omega
        obtain ⟨l, hl⟩ := List.length_eq_one_iff.mp hx1
        exact ⟨l, hl⟩
      · right
        rw [hspec2.2.1 rfl]
        exact ⟨hx, hxp, h2, fun a ha0 hane hxa => hC a ha0 hane hxa⟩

/- Common parts with relators of rank one (their Corollary 4.11 for `i = 1`). -/
private theorem length_common_prefix_lt_of_root_one (hspec1 : D.RootSpec 1) {x y c : Word} {n : ℕ}
    (hxp : Primitive x) (hxnot : x ∉ D.Root 1) (hy : y ∈ D.Root 1)
    (hcx : c <+: wpow x n) (hcy : c <+: wpow y n) : c.length < 2 * x.length := by
  rw [hspec1.1 rfl] at hy
  obtain ⟨l, rfl⟩ := hy
  have hxy : x ≠ [l] := fun h => hxnot (by rw [hspec1.1 rfl]; exact ⟨l, h⟩)
  have := length_common_prefix_lt hxp (primitive_singleton l) hxy hcx hcy
  simp only [List.length_singleton, Nat.gcd_one_right] at this
  omega

/- Common parts with relators of rank two (their Corollary 4.11 for `i = 2`). -/
private theorem length_common_prefix_lt_of_root_two (hspec1 : D.RootSpec 1) (hspec2 : D.RootSpec 2)
    (hprim : ∀ a ∈ D.Root 2, Primitive a) (hdisj : ∀ j < 2, Disjoint (D.Root j) (D.Root 2))
    {x y c : Word} {n : ℕ} (hn : 2 ≤ n) (hx : x ∈ D.Cycl 1) (hxp : Primitive x)
    (hx1 : x ∉ D.Root 1) (hx2 : x ∉ D.Root 2) (hy : y ∈ D.Root 2)
    (hcx : c <+: wpow x n) (hcy : c <+: wpow y n) : c.length < 2 * x.length := by
  by_contra hle
  push Not at hle
  rcases root_or_cyclContains_two hspec1 hspec2 x.length x le_rfl hx hxp with (h | h) |
      ⟨a, ha, k, hxa⟩
  · exact hx1 h
  · exact hx2 h
  have hxy : x ≠ y := fun h => hx2 (h ▸ hy)
  have hfw := length_common_prefix_lt hxp (hprim y hy) hxy hcx hcy
  have hx2' : wpow x 2 = x ++ x := by simp [wpow]
  have h2c : x ++ x <+: c := by
    rw [← hx2']
    exact List.prefix_of_prefix_length_le (wpow_prefix x hn) hcx (by rw [wpow_length]; omega)
  obtain ⟨s, t, hst⟩ : wpow a τ <:+: wpow y n :=
    hxa.trans ((rotate_infix_append_self x k).trans (h2c.trans hcy).isInfix)
  have hlen : (wpow a τ).length ≤ y.length := by
    have := hxa.length_le
    rw [List.length_rotate] at this
    omega
  have hya := cyclContains_of_infix_wpow hlen n s t hst
  rcases ha with ha | ha
  · have hy' := hy
    rw [hspec2.2.1 rfl] at hy'
    have ha' := ha
    rw [hspec1.1 rfl] at ha'
    obtain ⟨l, rfl⟩ := ha'
    exact hy'.2.2.2 [l] ⟨FreeGroup.IsCyclicallyReduced.singleton, Or.inl rfl⟩ (by simp) hya
  · exact not_cyclContains_of_root (by omega) hspec2 hprim hdisj ha hy hya

/- Cyclically canonical words of rank `i` are cyclically canonical of every lower rank `j`. -/
private theorem cycl_subset_of_le {i j : ℕ} (hji : j ≤ i)
    (hsub : ∀ k, 1 ≤ k → k ≤ i → D.Can k ⊆ D.Can (k - 1)) : D.Cycl i ⊆ D.Cycl j := by
  induction i with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact le_rfl
  | succ i ih =>
    rcases Nat.lt_or_ge j (i + 1) with h | h
    · exact (cycl_subset (i := i + 1) (hsub (i + 1) (by omega) le_rfl)).trans
        (ih (by omega) fun k hk1 hk2 => hsub k hk1 (by omega))
    · obtain rfl : j = i + 1 := by omega
      exact le_rfl

/- **IH 5 for the roots of rank `i`** (their Lemma 4.10 and Corollary 4.11): with the roots of
ranks `≤ i` as their Section 4.3 defines them, primitive and pairwise disjoint, and IH 2 below rank
`i`, a common prefix `c` of `a ^ n` and `b ^ n` for distinct roots `a` of rank `j ≤ i` and `b` of
rank `i` is shorter than `2 |b|` when `j < i`, and than `min ((τ + 1) |a|) (2 |b|)` when `j = i` and
`|a| ≤ |b|`. -/
theorem smallCancellation_of_rootSpec {i n : ℕ} (hi : 1 ≤ i) (hn : 2 ≤ n)
    (hspec : ∀ k, 1 ≤ k → k ≤ i → D.RootSpec k)
    (hprim : ∀ k, 1 ≤ k → k ≤ i → ∀ a ∈ D.Root k, Primitive a)
    (hdisj : ∀ k, 1 ≤ k → k ≤ i → ∀ j < k, Disjoint (D.Root j) (D.Root k))
    (hsub : ∀ k, 1 ≤ k → k ≤ i - 1 → D.Can k ⊆ D.Can (k - 1)) :
    ∀ j, 1 ≤ j → j ≤ i → ∀ a ∈ D.Root j, ∀ b ∈ D.Root i, a ≠ b →
      ∀ c, c <+: wpow a n → c <+: wpow b n →
        (j < i → c.length < 2 * b.length) ∧
        (j = i → a.length ≤ b.length → c.length < min ((τ + 1) * a.length) (2 * b.length)) := by
  intro j hj1 hji a ha b hb hab c hca hcb
  refine ⟨fun hlt => ?_, fun heq hlen => ?_⟩
  · -- `b` is cyclically canonical of rank `i - 1`, hence of rank `j - 1`
    have hbC : b ∈ D.Cycl (i - 1) := by
      rcases Nat.lt_or_ge i 3 with h3 | h3
      · obtain rfl : i = 2 := by omega
        have := hb; rw [(hspec 2 (by omega) le_rfl).2.1 rfl] at this; exact this.1
      · have := hb; rw [(hspec i hi le_rfl).2.2 h3] at this; exact this.1
    have hbp := hprim i hi le_rfl b hb
    have hbnot : ∀ k, 1 ≤ k → k ≤ j → b ∉ D.Root k := fun k hk1 hkj hbk =>
      Set.disjoint_left.mp (hdisj i hi le_rfl k (by omega)) hbk hb
    rcases Nat.lt_or_ge j 3 with hj3 | hj3
    · interval_cases j
      · exact length_common_prefix_lt_of_root_one (hspec 1 le_rfl (by omega)) hbp
          (hbnot 1 le_rfl le_rfl) ha hcb hca
      · exact length_common_prefix_lt_of_root_two (hspec 1 le_rfl (by omega))
          (hspec 2 (by omega) (by omega)) (hprim 2 (by omega) (by omega))
          (hdisj 2 (by omega) (by omega)) hn
          (cycl_subset_of_le (by omega) (fun k hk1 hk2 => hsub k hk1 (by omega)) hbC) hbp
          (hbnot 1 le_rfl (by omega)) (hbnot 2 (by omega) le_rfl) ha hcb hca
    · exact length_common_prefix_lt_two_mul_of_cycl hj3 hn (hspec j hj1 hji)
        (hprim j hj1 hji) (hdisj j hj1 hji)
        (cycl_subset_of_le (by omega) (fun k hk1 hk2 => hsub k hk1 (by omega)) hbC) hbp hbnot ha
        hcb hca
  · subst heq
    exact length_common_prefix_lt_min hj1 (hspec j hj1 hji) (hprim j hj1 hji) (hdisj j hj1 hji)
      ha hb hab hlen hca hcb

/- A power of a cyclic shift of `x` is a factor of a power of `x` with one more period. -/
theorem wpow_rotate_infix (x : Word) (k m : ℕ) : wpow (x.rotate k) m <:+: wpow x (m + 1) := by
  rw [List.rotate_eq_drop_append_take_mod]
  set j := k % x.length
  have key : ∀ m, wpow x (m + 1) = x.take j ++ wpow (x.drop j ++ x.take j) m ++ x.drop j := by
    intro m
    induction m with
    | zero => simp [wpow, List.take_append_drop]
    | succ m ih =>
      calc wpow x (m + 1 + 1) = wpow x (m + 1) ++ wpow x 1 := wpow_add x (m + 1) 1
        _ = x.take j ++ wpow (x.drop j ++ x.take j) m ++ x.drop j ++ (x.take j ++ x.drop j) := by
              rw [ih, show wpow x 1 = x by simp [wpow], List.take_append_drop]
        _ = x.take j ++ wpow (x.drop j ++ x.take j) (m + 1) ++ x.drop j := by
              rw [wpow_add, show wpow (x.drop j ++ x.take j) 1 = x.drop j ++ x.take j by
                simp [wpow]]
              simp only [List.append_assoc]
  exact ⟨x.take j, x.drop j, (key m).symm⟩

/- What a rotation of `x` cyclically contains, `x` cyclically contains. -/
theorem cyclContains_of_rotate {x u : Word} {k : ℕ} (h : CyclContains (x.rotate k) u) :
    CyclContains x u := by
  obtain ⟨k', hk'⟩ := h
  exact ⟨k + k', by rwa [List.rotate_rotate] at hk'⟩

private theorem cyclContains_iff {x u : Word} :
    CyclContains x u ↔ u <:+: x ++ x ∧ u.length ≤ x.length := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨hk.trans (rotate_infix_append_self x k), by
      have := hk.length_le; rwa [List.length_rotate] at this⟩
  · rintro ⟨h, hlen⟩
    obtain ⟨s, t, hst⟩ := h
    exact cyclContains_of_infix_wpow hlen 2 s t (by rw [hst]; simp [wpow])

/- If the formal inverse of `x` cyclically contains `u`, then `x` cyclically contains the formal
inverse of `u`. -/
theorem cyclContains_invRev {x u : Word} (h : CyclContains (FreeGroup.invRev x) u) :
    CyclContains x (FreeGroup.invRev u) := by
  have hlen : ∀ W : Word, (FreeGroup.invRev W).length = W.length := by
    intro W; simp [FreeGroup.invRev]
  obtain ⟨h1, h2⟩ := cyclContains_iff.mp h
  refine cyclContains_iff.mpr ⟨?_, by rw [hlen]; rwa [hlen] at h2⟩
  obtain ⟨s, t, hst⟩ := h1
  refine ⟨FreeGroup.invRev t, FreeGroup.invRev s, ?_⟩
  have := congrArg FreeGroup.invRev hst
  simp only [FreeGroup.invRev_append, FreeGroup.invRev_invRev] at this
  simpa [List.append_assoc] using this

end Data

end MathlibExt.GroupTheory.FreeBurnside.Internal
