/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Canonical.MaximalOccurrence
import Mathlib.Tactic

/-!
# Inverse turns between semicanonical words

A turn of rank `r` between two semicanonical words has an inverse turn, and it stays a turn after
taking inverses and after multiplication by a letter (Atkarskaya, Rips and Tent, arXiv:2303.15997v5,
Remark 6.2 and Lemma 4.76 (1) for a letter).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal

/- The reflexive transitive closure of a symmetric relation is symmetric. -/
theorem reflTransGen_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact ih.head (hr _ _ h)

/- A fractional power of `a` is `a ^ k a₁` for a proper prefix `a₁` of `a`. -/
theorem exists_form_of_prefix_wpow {a : Word} (ha : a ≠ []) : ∀ {N : ℕ} {u : Word},
    u <+: wpow a N → ∃ k a₁ a₂, a = a₁ ++ a₂ ∧ a₂ ≠ [] ∧ u = wpow a k ++ a₁ := by
  intro N
  induction N with
  | zero =>
    intro u h
    have : u = [] := by simpa [wpow] using h
    exact ⟨0, [], a, rfl, ha, by simp [this, wpow]⟩
  | succ N ih =>
    intro u h
    rw [wpow_succ'] at h
    rcases Nat.lt_or_ge u.length a.length with hlt | hle
    · obtain ⟨a₂, ha₂⟩ := List.prefix_of_prefix_length_le h (List.prefix_append _ _) hlt.le
      refine ⟨0, u, a₂, ha₂.symm, ?_, by simp [wpow]⟩
      rintro rfl
      rw [List.append_nil] at ha₂
      rw [ha₂] at hlt
      exact lt_irrefl _ hlt
    · obtain ⟨u', rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append _ _) h hle
      obtain ⟨k, a₁, a₂, h1, h2, h3⟩ := ih ((List.prefix_append_right_inj a).mp h)
      exact ⟨k + 1, a₁, a₂, h1, h2, by rw [wpow_succ', h3, List.append_assoc]⟩

namespace Data

variable {D : Data} {n r : ℕ}

/- The element of the complement of a fractional power. -/
theorem mk_complement (n : ℕ) (a u : Word) :
    FreeGroup.mk (complement n a u) = (FreeGroup.mk a ^ n)⁻¹ * FreeGroup.mk u := by
  rw [complement, wmul, ← mk_wpow, FreeGroup.inv_mk, FreeGroup.mul_mk]
  exact FreeGroup.reduce.self

/- **Turns of type 2 for maximal occurrences** in the sense of `MaxOcc`, from `turn_type_two`. The
complement is a prefix of a power of `a⁻¹` and has length `n |a| - |u|`. -/
theorem RootData.turn_of_maxOcc' (H : D.RootData n r) (hr : 2 ≤ r) {a L u R : Word}
    (ha : a ∈ D.Root r) (hmax : D.MaxOcc r L u R) (hua : IsFracPowOf u a)
    (h1 : τ * a.length ≤ u.length) (h2 : u.length + 2 * τ * a.length < n * a.length)
    (hA : L ++ u ++ R ∈ D.Can (r - 1)) :
    ∃ L' R' D₁ D₂ D₃ E₁ E₂ E₃ v', D.CanTriangle n (r - 1) D₁ D₂ D₃ ∧
      D.CanTriangle n (r - 1) E₁ E₂ E₃ ∧ L = L' ++ D₁ ∧ R = E₂ ++ R' ∧
      complement n a u = D₂ ++ v' ++ E₁ ∧
      D.turn n r a L u R = L' ++ D₃ ++ v' ++ E₃ ++ R' ∧
      n * a.length < u.length + v'.length + 2 * τ * a.length ∧
      complement n a u <+: wpow (FreeGroup.invRev a) n := by
  have hR := H.roots r (by omega) le_rfl
  have hap := hR.primitive a ha
  have ha0 : 0 < a.length := List.length_pos_iff.mpr hap.2.1
  obtain ⟨N, hN⟩ := hua
  obtain ⟨k, a₁, a₂, ha12, ha₂, rfl⟩ := exists_form_of_prefix_wpow hap.2.1 hN
  have hlen12 : a.length = a₁.length + a₂.length := by
    have := congrArg List.length ha12
    rwa [List.length_append] at this
  have ha₂0 : 0 < a₂.length := List.length_pos_iff.mpr ha₂
  have hulen : (wpow a k ++ a₁).length = k * a.length + a₁.length := by
    rw [List.length_append, wpow_length]
  have hk : τ ≤ k := by
    by_contra hc
    push Not at hc
    have : (k + 1) * a.length ≤ τ * a.length := Nat.mul_le_mul_right _ hc
    rw [add_mul, one_mul] at this
    omega
  have hkn : k + 2 * τ + 1 ≤ n := by
    by_contra hc
    push Not at hc
    have : n * a.length ≤ (k + 2 * τ) * a.length := Nat.mul_le_mul_right _ (by omega)
    rw [add_mul] at this
    omega
  have hmaxL : ∀ x ∈ a.getLast?, ∀ y ∈ L.getLast?, x ≠ y := by
    rintro x hx y hy rfl
    obtain ⟨a₀, ha₀⟩ := List.getLast?_eq_some_iff.mp hx
    obtain ⟨L₀, hL₀⟩ := List.getLast?_eq_some_iff.mp hy
    refine hmax.2 L₀ [x] R [] hL₀ (by simp) (Or.inl (by simp)) ⟨a.rotate a₀.length,
      hR.rotate a ha _, ?_⟩
    refine isFracPowOf_rotate_of_prefix (m := N + 1) (s := a₀) ?_
    rw [wpow_succ', List.append_nil, ← List.append_assoc, ← ha₀]
    exact (List.prefix_append_right_inj a).mpr hN
  have hmaxR : ∀ x ∈ a₂.head?, ∀ y ∈ R.head?, x ≠ y := by
    rintro x hx y hy rfl
    obtain ⟨t, ht⟩ : ∃ t, a₂ = x :: t := by
      cases a₂ with
      | nil => simp at hx
      | cons z t => simp only [List.head?_cons, Option.mem_some_iff] at hx; exact ⟨t, by rw [hx]⟩
    obtain ⟨R₀, hR₀⟩ : ∃ R₀, R = x :: R₀ := by
      cases R with
      | nil => simp at hy
      | cons z t => simp only [List.head?_cons, Option.mem_some_iff] at hy; exact ⟨t, by rw [hy]⟩
    refine hmax.2 L [] R₀ [x] (by simp) (by rw [hR₀]; rfl) (Or.inr (by simp)) ⟨a, ha, k + 1, ?_⟩
    rw [List.nil_append, wpow_add, show wpow a 1 = a by simp [wpow]]
    refine ⟨t, ?_⟩
    conv_rhs => rw [ha12, ht]
    conv_lhs => rw [ha12, ht]
    simp only [List.append_assoc, List.singleton_append]
  obtain ⟨L', R', D₁, D₂, D₃, E₁, E₂, E₃, v', t1, t2, e1, e2, e3, e4, e5⟩ :=
    turn_type_two H.base hr H.ih hR.disjoint hR.primitive hR.inv ha ha12 ha₂ hk hkn hA hmaxL hmaxR
  -- the complement is the inverse of `a₂ a ^ (n - k - 1)`
  have hcomp : complement n a (wpow a k ++ a₁) = FreeGroup.invRev (a₂ ++ wpow a (n - k - 1)) :=
    complement_of_lt n hap.1 ha12 (by omega)
  have hclen : (complement n a (wpow a k ++ a₁)).length + (wpow a k ++ a₁).length =
      n * a.length := by
    rw [hcomp, FreeGroup.invRev_length, List.length_append, wpow_length, hulen]
    have : n * a.length = k * a.length + a.length + (n - k - 1) * a.length := by
      rw [← Nat.succ_mul, ← add_mul]; congr 1; omega
    omega
  refine ⟨L', R', D₁, D₂, D₃, E₁, E₂, E₃, v', t1, t2, e1, e2, e3, e4, by omega, ?_⟩
  rw [hcomp, ← invRev_wpow]
  refine ⟨FreeGroup.invRev (wpow a k ++ a₁), ?_⟩
  rw [← FreeGroup.invRev_append]
  refine congrArg FreeGroup.invRev ?_
  have : n = k + (1 + (n - k - 1)) := by omega
  conv_rhs => rw [this, wpow_add, wpow_add, show wpow a 1 = a by simp [wpow]]
  conv_rhs => rw [show (wpow a k ++ (a ++ wpow a (n - k - 1))) =
    wpow a k ++ ((a₁ ++ a₂) ++ wpow a (n - k - 1)) by rw [← ha12]]
  simp only [List.append_assoc]

/- `turn_of_maxOcc'` for occurrences of measure at most `n - (2 τ + 1)`. -/
private theorem RootData.turn_of_maxOcc (H : D.RootData n r) (hr : 2 ≤ r) {a L u R : Word}
    (ha : a ∈ D.Root r) (hmax : D.MaxOcc r L u R) (hua : IsFracPowOf u a)
    (h1 : τ * a.length ≤ u.length) (h2 : u.length + (2 * τ + 1) * a.length ≤ n * a.length)
    (hA : L ++ u ++ R ∈ D.Can (r - 1)) :
    ∃ L' R' D₁ D₂ D₃ E₁ E₂ E₃ v', D.CanTriangle n (r - 1) D₁ D₂ D₃ ∧
      D.CanTriangle n (r - 1) E₁ E₂ E₃ ∧ L = L' ++ D₁ ∧ R = E₂ ++ R' ∧
      complement n a u = D₂ ++ v' ++ E₁ ∧
      D.turn n r a L u R = L' ++ D₃ ++ v' ++ E₃ ++ R' ∧
      n * a.length < u.length + v'.length + 2 * τ * a.length ∧
      complement n a u <+: wpow (FreeGroup.invRev a) n := by
  refine H.turn_of_maxOcc' hr ha hmax hua h1 ?_ hA
  have : 0 < a.length :=
    List.length_pos_iff.mpr ((H.roots r (by omega) le_rfl).primitive a ha).2.1
  rw [add_mul, one_mul] at h2
  omega

/- Moving the factor `b ^ (-n)` across the beginning `s` of a fractional power of `b`. -/
private theorem inv_pow_mul_of_prefix {b s : Word} {N : ℕ} (hs : s <+: wpow b N) (n : ℕ) :
    (FreeGroup.mk b ^ n)⁻¹ * FreeGroup.mk s =
      FreeGroup.mk s * (FreeGroup.mk (b.rotate s.length) ^ n)⁻¹ := by
  have h1 : SemiconjBy (FreeGroup.mk s) (FreeGroup.mk (b.rotate s.length)) (FreeGroup.mk b) :=
    (mk_mul_of_prefix_wpow hs).symm
  have h2 := (h1.pow_right n).eq
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h2, mul_inv_cancel_right]

/- **The turn of the maximal prolongation.** Let `w` be a long fractional power of a root `c` of
rank `r` that occurs in `P w Q`. Then `P w Q` has a turn of rank `r` whose result is the canonical
form of `P c ^ (-n) w Q`. -/
theorem RootData.turnStep_of_occurrence (H : D.RootData n r) (hn : 584 ≤ n) (hr : 2 ≤ r)
    {P w Q c X : Word} (hc : c ∈ D.Root r) (hwc : IsFracPowOf w c)
    (hlen : (τ + 1) * c.length ≤ w.length) {q : ℚ} (hq : q * c.length ≤ w.length)
    (hX : FreeGroup.mk X = (FreeGroup.mk c ^ n)⁻¹ * FreeGroup.mk w) :
    D.TurnStep n r q (P ++ w ++ Q) (D.can (r - 1) (P ++ X ++ Q)) := by
  have hτ : τ = 15 := rfl
  have hr1 := H.ih (r - 1) (by omega) le_rfl
  have hR := H.roots r (by omega) le_rfl
  have hsc := H.small r (by omega) le_rfl
  obtain ⟨L₁, L₂, R₂, R₁, rfl, rfl, hmax⟩ := exists_maxOcc _ P w Q le_rfl ⟨c, hc, hwc⟩
  obtain ⟨b, hb, hub⟩ := hmax.1
  have hub' := hub
  obtain ⟨N, hN⟩ := hub
  have hpre : L₂ ++ w <+: wpow b N := (List.prefix_append _ R₂).trans hN
  have hcb : c = b.rotate L₂.length :=
    root_unique (by omega) (by omega) hsc hc (hR.rotate b hb _) hwc
      (isFracPowOf_rotate_of_prefix hpre) hlen
  have hlcb : b.length = c.length := by rw [hcb, List.length_rotate]
  refine ⟨b, hb, L₁, L₂ ++ w ++ R₂, R₁, by simp only [List.append_assoc], hmax, hub', ?_, ?_⟩
  · rw [hlcb]
    refine hq.trans ?_
    simp only [List.length_append]
    push_cast
    linarith [(Nat.cast_nonneg L₂.length : (0 : ℚ) ≤ L₂.length),
      (Nat.cast_nonneg R₂.length : (0 : ℚ) ≤ R₂.length)]
  · refine can_congr hr1 ?_
    have h1 := inv_pow_mul_of_prefix ((List.prefix_append L₂ w).trans hpre) n
    rw [← hcb] at h1
    simp only [← FreeGroup.mul_mk, mk_complement, hX]
    calc _ = FreeGroup.mk L₁ * (FreeGroup.mk L₂ * (FreeGroup.mk c ^ n)⁻¹) * FreeGroup.mk w *
          FreeGroup.mk R₂ * FreeGroup.mk R₁ := by group
      _ = _ := by rw [← h1]; group

/- **Inverse turns** (Remark 6.2 of the source): a turn between two `κ`-semicanonical words, with
`κ ≤ n - 3 τ - 1`, has an inverse turn. -/
theorem RootData.turnStep_symm (H : D.RootData n r) (hn : 584 ≤ n) (hr : 2 ≤ r) {κ : ℚ}
    (hκ : κ + 3 * τ + 1 ≤ n) {A B : Word} (hA : A ∈ D.Scan r κ) (h : D.TurnStep n r τ A B) :
    D.TurnStep n r τ B A := by
  have hτ : τ = 15 := rfl
  have hτq : (τ : ℚ) = 15 := by rw [hτ]; norm_num
  have hr1 := H.ih (r - 1) (by omega) le_rfl
  have hR := H.roots r (by omega) le_rfl
  obtain ⟨a, ha, L, u, R, rfl, hmax, hua, hτu, rfl⟩ := h
  have ha0 : (0 : ℚ) < a.length := by
    exact_mod_cast List.length_pos_iff.mpr (hR.primitive a ha).2.1
  have huκ : (u.length : ℚ) ≤ κ * a.length := hA.2 a ha u ⟨L, R, rfl⟩ hua
  have h1 : τ * a.length ≤ u.length := by exact_mod_cast hτu
  have h2 : (u.length : ℚ) + (3 * τ + 1) * a.length ≤ n * a.length := by
    have := mul_le_mul_of_nonneg_right hκ ha0.le
    linarith
  have h2' : u.length + (3 * τ + 1) * a.length ≤ n * a.length := by exact_mod_cast h2
  have h3 : u.length + (2 * τ + 1) * a.length ≤ n * a.length :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) h2'
  obtain ⟨L', R', D₁, D₂, D₃, E₁, E₂, E₃, v', t1, t2, e1, e2, e3, e4, e5, e6⟩ :=
    H.turn_of_maxOcc hr ha hmax hua h1 h3 hA.1
  set c := (FreeGroup.invRev a).rotate D₂.length with hc
  have hcR : c ∈ D.Root r := hR.rotate _ (hR.inv a ha) _
  have hclen : c.length = a.length := by rw [hc, List.length_rotate, FreeGroup.invRev_length]
  have hpre : D₂ ++ v' <+: wpow (FreeGroup.invRev a) n := by
    rw [e3] at e6
    exact (List.prefix_append _ E₁).trans e6
  have hv'c : IsFracPowOf v' c := isFracPowOf_rotate_of_prefix hpre
  have hv'len : (τ + 1) * c.length ≤ v'.length := by
    rw [hclen]
    have : (3 * τ + 1) * a.length = (τ + 1) * a.length + 2 * τ * a.length := by ring
    omega
  -- `c ^ (-n) v' = D₂⁻¹ u E₁⁻¹`
  have hX : FreeGroup.mk (FreeGroup.invRev D₂ ++ u ++ FreeGroup.invRev E₁) =
      (FreeGroup.mk c ^ n)⁻¹ * FreeGroup.mk v' := by
    have g1 := inv_pow_mul_of_prefix ((List.prefix_append D₂ v').trans hpre) n
    rw [← hc, ← FreeGroup.inv_mk] at g1
    have g2 := mk_complement n a u
    rw [e3] at g2
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk] at g2 ⊢
    have g3 : (FreeGroup.mk c ^ n)⁻¹ =
        (FreeGroup.mk D₂)⁻¹ * (((FreeGroup.mk a)⁻¹ ^ n)⁻¹ * FreeGroup.mk D₂) := by
      rw [g1]; group
    have g4 : FreeGroup.mk u =
        FreeGroup.mk a ^ n * (FreeGroup.mk D₂ * FreeGroup.mk v' * FreeGroup.mk E₁) := by
      rw [g2]; group
    rw [g3, g4]
    group
  have hstep := H.turnStep_of_occurrence hn hr (P := L' ++ D₃) (Q := E₃ ++ R')
    hcR hv'c hv'len (q := τ) (by
      have : τ * c.length ≤ v'.length := le_trans (Nat.mul_le_mul_right _ (by omega)) hv'len
      exact_mod_cast this) hX
  have hback := can_inverse_turn hr1 hA.1 t1 t2 e1 e2
    (X := FreeGroup.invRev D₂ ++ u ++ FreeGroup.invRev E₁) (by
      simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk])
  have e7 : L' ++ D₃ ++ (FreeGroup.invRev D₂ ++ u ++ FreeGroup.invRev E₁) ++ (E₃ ++ R') =
      L' ++ D₃ ++ (FreeGroup.invRev D₂ ++ u ++ FreeGroup.invRev E₁) ++ E₃ ++ R' := by
    simp only [List.append_assoc]
  rw [e7, hback] at hstep
  rw [e4]
  simpa only [List.append_assoc] using hstep

/- **Turns between semicanonical words are long** (Remark 6.2 of the source): between two
`κ`-semicanonical words, every turn has measure at least `n - κ - 2 τ`. -/
theorem RootData.turnStep_measure (H : D.RootData n r) (hr : 2 ≤ r) {κ : ℚ}
    (hκ : κ + 2 * τ + 1 ≤ n) {A B : Word} (hA : A ∈ D.Scan r κ) (hB : B ∈ D.Scan r κ)
    (h : D.TurnStep n r τ A B) : D.TurnStep n r (n - κ - 2 * τ) A B := by
  have hR := H.roots r (by omega) le_rfl
  obtain ⟨a, ha, L, u, R, rfl, hmax, hua, hτu, rfl⟩ := h
  have ha0 : (0 : ℚ) < a.length := by
    exact_mod_cast List.length_pos_iff.mpr (hR.primitive a ha).2.1
  have huκ : (u.length : ℚ) ≤ κ * a.length := hA.2 a ha u ⟨L, R, rfl⟩ hua
  have h1 : τ * a.length ≤ u.length := by exact_mod_cast hτu
  have h3 : u.length + (2 * τ + 1) * a.length ≤ n * a.length := by
    have h2 : (u.length : ℚ) + (2 * τ + 1) * a.length ≤ n * a.length := by
      have := mul_le_mul_of_nonneg_right hκ ha0.le
      linarith
    exact_mod_cast h2
  obtain ⟨L', R', D₁, D₂, D₃, E₁, E₂, E₃, v', -, -, -, -, e3, e4, e5, e6⟩ :=
    H.turn_of_maxOcc hr ha hmax hua h1 h3 hA.1
  have hpre : D₂ ++ v' <+: wpow (FreeGroup.invRev a) n := by
    rw [e3] at e6
    exact (List.prefix_append _ E₁).trans e6
  have hv' := hB.2 _ (hR.rotate _ (hR.inv a ha) D₂.length) v'
    ⟨L' ++ D₃, E₃ ++ R', by rw [e4]; simp only [List.append_assoc]⟩
    (isFracPowOf_rotate_of_prefix hpre)
  rw [List.length_rotate, FreeGroup.invRev_length] at hv'
  refine ⟨a, ha, L, u, R, rfl, hmax, hua, ?_, rfl⟩
  have e5' : (n : ℚ) * a.length < u.length + v'.length + 2 * τ * a.length := by exact_mod_cast e5
  linarith

/- **Turns after multiplication by a letter** (Lemma 4.76 (1) of the source, for one letter): a
turn of measure at least `q ≥ 2 τ + 1` in a canonical word `A` of rank `r - 1` gives a turn of
measure at least `q - τ` after multiplication by a letter. -/
theorem RootData.turnStep_mul_letter (H : D.RootData n r) (hn : 584 ≤ n) (hr : 2 ≤ r) {q : ℚ}
    (hq : 2 * (τ : ℚ) + 1 ≤ q) {A B : Word} (hA : A ∈ D.Can (r - 1)) (h : D.TurnStep n r q A B)
    (z : Letter) :
    D.TurnStep n r (q - τ) (D.can (r - 1) (A ++ [z])) (D.can (r - 1) (B ++ [z])) := by
  have hr1 := H.ih (r - 1) (by omega) le_rfl
  have hR := H.roots r (by omega) le_rfl
  have hc := equiv_can H.base H.ih hr1
  obtain ⟨a, ha, L, u, R, rfl, hmax, hua, hqu, rfl⟩ := h
  have ha0 : (0 : ℚ) < a.length := by
    exact_mod_cast List.length_pos_iff.mpr (hR.primitive a ha).2.1
  have hz := letter_mem_Can H.base (by omega) (r - 1) H.ih z
  obtain ⟨A', B', X, D₁, D₂, D₃, htri, hA', hB', -, hcan⟩ := hr1.triangle _ hA [z] hz
  have hXlen : X.length ≤ 1 := by
    have := congrArg List.length hB'
    simp only [List.length_append, FreeGroup.invRev_length, List.length_singleton] at this
    omega
  have hbd : D.Bounded r τ (D₁ ++ X) :=
    bounded_of_freeModRank (by omega) hR.primitive hR.disjoint htri.1 hXlen
  -- the part `u'` of `u` that survives
  obtain ⟨u', u'', R₀, rfl, hA'eq, hu''⟩ : ∃ u' u'' R₀, u = u' ++ u'' ∧ A' = L ++ u' ++ R₀ ∧
      (u''.length : ℚ) ≤ τ * a.length := by
    have hsplit : L ++ (u ++ R) = A' ++ (D₁ ++ X) := by
      rw [← List.append_assoc, hA', List.append_assoc]
    rcases List.append_eq_append_iff.mp hsplit with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
    · -- `A' = L ++ c`
      rcases List.append_eq_append_iff.mp h2 with ⟨d, h3, h4⟩ | ⟨d, h3, h4⟩
      · exact ⟨u, [], d, by simp, by rw [h1, h3, List.append_assoc], by
          simp only [List.length_nil, Nat.cast_zero]; positivity⟩
      · refine ⟨c, d, [], h3, by rw [h1, List.append_nil], ?_⟩
        obtain ⟨k, hk⟩ := hua.infix (v := d) ⟨c, [], by rw [h3, List.append_nil]⟩
        have := hbd _ (hR.rotate a ha k) d ⟨[], R, by rw [h4]; simp⟩ hk
        rwa [List.length_rotate] at this
    · -- `L = A' ++ c`: then `u` lies in `D₁ X`, impossible
      exfalso
      have := hbd a ha u ⟨c, R, by rw [h2]; simp only [List.append_assoc]⟩ hua
      have h5 : (τ : ℚ) * a.length < q * a.length := by
        refine mul_lt_mul_of_pos_right ?_ ha0
        have : (0 : ℚ) ≤ τ := by positivity
        linarith
      linarith
  have hu'len : (q - τ) * a.length ≤ u'.length := by
    rw [List.length_append] at hqu
    push_cast at hqu
    linarith
  have hu'a : IsFracPowOf u' a := hua.prefix (List.prefix_append _ _)
  have hlen : (τ + 1) * a.length ≤ u'.length := by
    have : ((τ : ℚ) + 1) * a.length ≤ u'.length :=
      (mul_le_mul_of_nonneg_right (by linarith) ha0.le).trans hu'len
    exact_mod_cast this
  have hstep := H.turnStep_of_occurrence hn hr (P := L) (Q := R₀ ++ D₃ ++ B') ha hu'a hlen hu'len
    (X := complement n a u') (mk_complement n a u')
  have e1 : D.can (r - 1) (L ++ (u' ++ u'') ++ R ++ [z]) = L ++ u' ++ (R₀ ++ D₃ ++ B') := by
    rw [hcan, hA'eq]; simp only [List.append_assoc]
  have e2 : D.can (r - 1) (D.turn n r a L (u' ++ u'') R ++ [z]) =
      D.can (r - 1) (L ++ complement n a u' ++ (R₀ ++ D₃ ++ B')) := by
    rw [turn, can_can_append hr1 hc]
    refine (hr1.equiv_iff _ _).mp ?_
    have g1 := hc (L ++ (u' ++ u'') ++ R ++ [z])
    rw [e1] at g1
    have g2 := (N_normal (n := n) (D := D) (r - 1)).conj_mem _ ((D.N n (r - 1)).inv_mem g1)
      (FreeGroup.mk L * (FreeGroup.mk a ^ n)⁻¹ * (FreeGroup.mk L)⁻¹)
    unfold Equiv at g2 ⊢
    simp only [← FreeGroup.mul_mk, mk_complement] at g2 ⊢
    convert g2 using 1
    group
  rw [e1, e2]
  exact hstep

/- No turn starts at the empty word. -/
theorem RootData.eq_nil_of_turnRel (H : D.RootData n r) (hr : 1 ≤ r) {κ : ℚ} {B : Word}
    (h : D.TurnRel n r κ [] B) : B = [] := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    exfalso
    obtain ⟨⟨a, ha, L, u, R, h1, -, -, h4, -⟩, -, -⟩ := h
    rw [ih] at h1
    have hu : u = [] := by
      have := congrArg List.length h1
      simp only [List.length_append, List.length_nil] at this
      exact List.length_eq_zero_iff.mp (by omega)
    rw [hu, List.length_nil] at h4
    have h5 : τ * a.length ≤ 0 := by exact_mod_cast h4
    have h6 := List.length_pos_iff.mpr (((H.roots r hr le_rfl).primitive a ha).2.1)
    simp only [τ] at h5
    omega

end Data

end MathlibExt.GroupTheory.FreeBurnside.Internal
