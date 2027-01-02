/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Canonical.RankOne
import Mathlib.Tactic

/-!
# Products of canonical words and canonical forms of powers

Products of canonical words of rank `r - 1` across a long power of a root of rank `r` (Lemma 4.24 of
Atkarskaya, Rips and Tent, arXiv:2303.15997v5), the canonical forms of prefixes, suffixes and
factors that are long powers, the definitions of maximal occurrences, complements and turns of rank
`r`, and turns of type 1.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal

/- The free reduction of the product of two words. -/
def wmul (x y : Word) : Word := FreeGroup.reduce (x ++ y)

/- A word is cyclically reduced exactly when its square is reduced. -/
theorem isCyclicallyReduced_iff_isReduced_append_self {w : Word} :
    FreeGroup.IsCyclicallyReduced w ↔ FreeGroup.IsReduced (w ++ w) := by
  constructor
  · intro h
    have := (FreeGroup.IsCyclicallyReduced.flatten_replicate h 2).isReduced
    simpa using this
  · intro h
    refine ⟨h.infix (List.prefix_append _ _).isInfix, fun x hx y hy => ?_⟩
    have h' : List.IsChain (fun a b : Letter => a.1 = b.1 → a.2 = b.2) (w ++ w) := h
    rw [List.isChain_append] at h'
    exact h'.2.2 x hx y hy

/- A cyclic shift of a cyclically reduced word is cyclically reduced. -/
theorem IsCyclicallyReduced.rotate {w : Word} (h : FreeGroup.IsCyclicallyReduced w) (k : ℕ) :
    FreeGroup.IsCyclicallyReduced (w.rotate k) := by
  rw [isCyclicallyReduced_iff_isReduced_append_self]
  have h3 : FreeGroup.IsReduced (w ++ w ++ w) := by
    have := (FreeGroup.IsCyclicallyReduced.flatten_replicate h 3).isReduced
    simpa using this
  refine h3.infix ?_
  rw [List.rotate_eq_drop_append_take_mod]
  set m := k % w.length
  refine ⟨w.take m, w.drop m, ?_⟩
  calc w.take m ++ (w.drop m ++ w.take m ++ (w.drop m ++ w.take m)) ++ w.drop m =
        (w.take m ++ w.drop m) ++ (w.take m ++ w.drop m) ++ (w.take m ++ w.drop m) := by
          simp only [List.append_assoc]
    _ = w ++ w ++ w := by rw [List.take_append_drop]

/- A cyclic shift of a primitive word is primitive. -/
theorem Primitive.rotate {a : Word} (h : Primitive a) (k : ℕ) : Primitive (a.rotate k) := by
  refine ⟨IsCyclicallyReduced.rotate h.1 k, by simpa [← List.length_pos_iff] using h.2.1,
    fun g j hg => ?_⟩
  rw [List.rotate_eq_drop_append_take_mod] at hg
  set m := k % a.length
  have ha : FreeGroup.mk a = FreeGroup.mk (a.take m) * FreeGroup.mk (a.drop m) := by
    rw [FreeGroup.mul_mk, List.take_append_drop]
  apply h.2.2 (FreeGroup.mk (a.take m) * g * (FreeGroup.mk (a.take m))⁻¹) j
  rw [conj_pow, ← hg, ← FreeGroup.mul_mk, ha]
  group

/- Free reduction of a product whose cancellation is exactly `W W⁻¹`: if `A' W` and `W⁻¹ B'` are
reduced and the last letter of `A'` does not cancel the first letter of `B'`, then the product
reduces to `A' B'`. -/
private theorem reduce_append_cancel {A' W B' : Word} (hA : FreeGroup.IsReduced (A' ++ W))
    (hB : FreeGroup.IsReduced (FreeGroup.invRev W ++ B'))
    (hjoin : ∀ x ∈ A'.getLast?, ∀ y ∈ B'.head?, x.1 = y.1 → x.2 = y.2) :
    FreeGroup.reduce ((A' ++ W) ++ (FreeGroup.invRev W ++ B')) = A' ++ B' := by
  have hred : FreeGroup.IsReduced (A' ++ B') := by
    have h1 : FreeGroup.IsReduced A' := hA.infix (List.prefix_append _ _).isInfix
    have h2 : FreeGroup.IsReduced B' := hB.infix (List.suffix_append _ _).isInfix
    change List.IsChain _ (A' ++ B')
    rw [List.isChain_append]
    exact ⟨h1, h2, hjoin⟩
  rw [← hred.reduce_eq]
  apply FreeGroup.reduce.sound
  simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
  group

/- The cancelled part of a product is determined by the free reduction: two decompositions
`A = Aᵢ Xᵢ`, `B = Xᵢ⁻¹ Bᵢ` with `reduce (A B) = Aᵢ Bᵢ` have the same `Xᵢ` and `Aᵢ`. -/
private theorem cancel_unique {A B A₁ B₁ X₁ A₂ B₂ X₂ : Word} (h1 : A = A₁ ++ X₁)
    (h1' : B = FreeGroup.invRev X₁ ++ B₁) (hr1 : FreeGroup.reduce (A ++ B) = A₁ ++ B₁)
    (h2 : A = A₂ ++ X₂) (h2' : B = FreeGroup.invRev X₂ ++ B₂)
    (hr2 : FreeGroup.reduce (A ++ B) = A₂ ++ B₂) : X₁ = X₂ ∧ A₁ = A₂ := by
  have hl : (A₁ ++ B₁).length = (A₂ ++ B₂).length := by rw [← hr1, hr2]
  have hA1 := congrArg List.length h1
  have hA2 := congrArg List.length h2
  have hB1 := congrArg List.length h1'
  have hB2 := congrArg List.length h2'
  simp only [List.length_append, FreeGroup.invRev, List.length_reverse, List.length_map]
    at hl hA1 hA2 hB1 hB2
  have hX : X₁.length = X₂.length := by omega
  have hsuf1 : X₁ <:+ A := ⟨A₁, h1.symm⟩
  have hsuf2 : X₂ <:+ A := ⟨A₂, h2.symm⟩
  have hXeq : X₁ = X₂ :=
    (List.suffix_of_suffix_length_le hsuf1 hsuf2 hX.le).eq_of_length hX
  refine ⟨hXeq, ?_⟩
  rw [hXeq] at h1
  exact List.append_cancel_right (h1.symm.trans h2)

namespace Data

variable (D : Data) (n : ℕ)

/- An occurrence `L u R` of a fractional power of rank `r` that no strictly longer occurrence of a
fractional power of rank `r` contains (their Definition 4.14). -/
def MaxOcc (r : ℕ) (L u R : Word) : Prop :=
  (∃ a ∈ D.Root r, IsFracPowOf u a) ∧
    ∀ L₁ L₂ R₁ R₂ : Word, L = L₁ ++ L₂ → R = R₂ ++ R₁ → (L₂ ≠ [] ∨ R₂ ≠ []) →
      ¬ ∃ b ∈ D.Root r, IsFracPowOf (L₂ ++ u ++ R₂) b

/- The complement `a⁻ⁿ · u` of a fractional power `u` of the root `a`. -/
def complement (a u : Word) : Word := wmul (FreeGroup.invRev (wpow a n)) u

/- The turn of the occurrence `u` (with root `a`) of rank `r` in `L u R`: replace `u` by its
complement and take the canonical form of rank `r - 1`. -/
def turn (r : ℕ) (a L u R : Word) : Word := D.can (r - 1) (L ++ complement n a u ++ R)

end Data

private theorem wmul_invRev_wpow_wpow {a Y : Word} (hY : FreeGroup.IsReduced Y) (k : ℕ) :
    wmul (FreeGroup.invRev (wpow a k)) (wpow a k ++ Y) = Y := by
  rw [wmul, ← List.append_assoc, ← FreeGroup.reduce_append_reduce_reduce,
    FreeGroup.reduce_invRev_left_cancel, List.nil_append, FreeGroup.reduce.idem, hY.reduce_eq]

/- The complement of a long occurrence `a ^ k a₁` with `k ≥ n` is `a ^ (k - n) a₁`. -/
private theorem complement_of_le (n : ℕ) {a a₁ : Word} (ha : FreeGroup.IsCyclicallyReduced a)
    (ha₁ : a₁ <+: a) {k : ℕ} (hk : n ≤ k) :
    Data.complement n a (wpow a k ++ a₁) = wpow a (k - n) ++ a₁ := by
  have hred : FreeGroup.IsReduced (wpow a (k - n) ++ a₁) := by
    have h1 : FreeGroup.IsReduced (wpow a (k - n + 1)) :=
      (FreeGroup.IsCyclicallyReduced.flatten_replicate ha _).isReduced
    refine h1.infix (List.IsPrefix.isInfix ?_)
    rw [Data.wpow_add]
    exact (List.prefix_append_right_inj _).mpr (by simpa [wpow] using ha₁)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Data.complement, Data.wpow_add, List.append_assoc,
    wmul_invRev_wpow_wpow (by simpa using hred), Nat.add_sub_cancel_left]

namespace Data

variable {D : Data} {n : ℕ}

/- **Turns of type 1** (their Lemma 4.25, type 1): turning an occurrence `a ^ k a₁` of rank
`r` with `k ≥ n + τ` in a canonical word `L a ^ k a₁ R` of rank `r - 1` gives `L a ^ (k - n) a₁ R`
without further change. -/
theorem turn_of_long {r : ℕ} (hr : 2 ≤ r) (h : D.IH n (r - 1))
    (hdisj : ∀ j < r, Disjoint (D.Root j) (D.Root r)) (hprim : ∀ a ∈ D.Root r, Primitive a)
    {a a₁ L R : Word} (ha : a ∈ D.Root r) (ha₁ : a₁ <+: a) {k : ℕ} (hk : n + τ ≤ k)
    (hA : L ++ (wpow a k ++ a₁) ++ R ∈ D.Can (r - 1)) :
    D.turn n r a L (wpow a k ++ a₁) R = L ++ (wpow a (k - n) ++ a₁) ++ R := by
  have hap := hprim a ha
  rw [turn, complement_of_le n hap.1 ha₁ (by omega)]
  apply h.idempotent
  have hnot : ∀ j, 1 ≤ j → j ≤ r - 1 → a ∉ D.Root j := fun j _ hj haj =>
    Set.disjoint_left.mp (hdisj j (by omega)) haj ha
  have e1 : wpow a k = wpow a τ ++ wpow a (k - τ) := by
    rw [← wpow_add, Nat.add_sub_cancel' (by omega)]
  have e2 : wpow a k = wpow a (k - τ) ++ wpow a τ := by
    rw [← wpow_add, Nat.sub_add_cancel (by omega)]
  have h1 : L ++ wpow a τ ++ (wpow a (k - τ) ++ a₁ ++ R) ∈ D.Can (r - 1) := by
    convert hA using 1
    rw [e1]
    simp only [List.append_assoc]
  have h2 : L ++ wpow a (k - τ) ++ wpow a τ ++ (a₁ ++ R) ∈ D.Can (r - 1) := by
    convert hA using 1
    rw [e2]
    simp only [List.append_assoc]
  have h3 := h.periodic a L _ _ (a₁ ++ R) hap hnot h1 h2 (k - n) (by omega)
  convert h3 using 1
  simp only [List.append_assoc]

/- Canonical forms are canonical words: `can i A ∈ Can i` for every word `A`. -/
theorem can_mem (hb : D.Base) : ∀ (i : ℕ), (∀ j, 1 ≤ j → j ≤ i → D.IH n j) →
    ∀ A, D.can i A ∈ D.Can i := by
  intro i
  induction i with
  | zero =>
    intro _ A
    rw [hb.can_zero, hb.Can_zero]
    change FreeGroup.IsReduced (FreeGroup.reduce A)
    exact FreeGroup.isReduced_iff_reduce_eq.mpr FreeGroup.reduce.idem
  | succ i ih =>
    intro hih A
    have h := hih (i + 1) (by omega) le_rfl
    rw [h.can_eq, h.Can_eq]
    exact ⟨_, ih (fun j hj1 hj2 => hih j hj1 (by omega)) A, rfl⟩

/- A suffix of a power of a primitive word `a` that is no root of rank `≤ i`, without `τ`-th
powers of such words, is shorter than `a ^ τ`. -/
private theorem length_lt_of_suffix_wpow {i : ℕ} {a W : Word} {N : ℕ} (hW : D.FreeModRank τ i W)
    (ha : Primitive a) (hnot : ∀ j, 1 ≤ j → j ≤ i → a ∉ D.Root j) (hsuf : W <:+ wpow a N) :
    W.length < τ * a.length := by
  by_contra hle
  push Not at hle
  have hN : τ ≤ N := by
    have := hsuf.length_le
    rw [wpow_length] at this
    by_contra h
    push Not at h
    have : N * a.length < τ * a.length :=
      Nat.mul_lt_mul_of_pos_right h (List.length_pos_iff.mpr ha.2.1)
    omega
  have hsuf' : wpow a τ <:+ wpow a N := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hN
    rw [hd, wpow_add]
    exact List.suffix_append _ _
  exact hW a ha hnot (List.suffix_of_suffix_length_le hsuf' hsuf
    (by rw [wpow_length]; exact hle)).isInfix

/- The canonical form of rank `i` of a prefix `L a ^ N` (`N ≥ τ`) of a canonical word, where `a`
is primitive and no root of rank `≤ i`, keeps `L a ^ (N - τ)` and ends with a word equivalent to
`a ^ τ` (their Corollary 3.7, first formula). -/
theorem exists_can_prefix_wpow {i : ℕ} (h : D.IH n i) {a L R : Word} {N : ℕ} (hN : τ ≤ N)
    (ha : Primitive a) (hnot : ∀ j, 1 ≤ j → j ≤ i → a ∉ D.Root j)
    (hW : L ++ wpow a N ++ R ∈ D.Can i) :
    ∃ X, D.can i (L ++ wpow a N) = L ++ wpow a (N - τ) ++ X ∧ D.Equiv n i X (wpow a τ) := by
  obtain ⟨A₁', D₁, D₃, ⟨hD₁, -, -, hequiv⟩, hsplit, hcan⟩ :=
    h.prefix_triangle _ hW (L ++ wpow a N) (List.prefix_append _ _)
  have hsuf1 : D₁ <:+ L ++ wpow a N := ⟨A₁', hsplit.symm⟩
  have hsufN : D₁ <:+ wpow a N := by
    rcases Nat.lt_or_ge (wpow a N).length D₁.length with hlt | hle
    · exfalso
      have h1 : wpow a N <:+ D₁ :=
        List.suffix_of_suffix_length_le (List.suffix_append _ _) hsuf1 hlt.le
      have h2 : wpow a τ <:+: wpow a N := (wpow_prefix a hN).isInfix
      exact hD₁ a ha hnot (h2.trans h1.isInfix)
    · exact List.suffix_of_suffix_length_le hsuf1 (List.suffix_append _ _) hle
  have hlt := length_lt_of_suffix_wpow hD₁ ha hnot hsufN
  have hsplitN : wpow a N = wpow a (N - τ) ++ wpow a τ := by
    rw [← wpow_add, Nat.sub_add_cancel hN]
  have hsufτ : D₁ <:+ wpow a τ := by
    refine List.suffix_of_suffix_length_le hsufN ?_ (by rw [wpow_length]; omega)
    rw [hsplitN]
    exact List.suffix_append _ _
  obtain ⟨P, hP⟩ := hsufτ
  have hA₁' : A₁' = L ++ wpow a (N - τ) ++ P := by
    have : A₁' ++ D₁ = (L ++ wpow a (N - τ) ++ P) ++ D₁ := by
      rw [← hsplit, hsplitN, ← hP]
      simp only [List.append_assoc]
    exact List.append_cancel_right this
  refine ⟨P ++ D₃, ?_, ?_⟩
  · rw [hcan, hA₁']
    simp only [List.append_assoc]
  · have hD : FreeGroup.mk D₁ * (FreeGroup.mk D₃)⁻¹ ∈ D.N n i := by
      have := hequiv.1
      simpa [Equiv] using this
    have hinv := (D.N n i).inv_mem hD
    rw [mul_inv_rev, inv_inv] at hinv
    have hconj := (N_normal i).conj_mem _ hinv (FreeGroup.mk P)
    unfold Equiv
    rw [← hP, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
    convert hconj using 1
    group

/- The tail `X` of `exists_can_prefix_wpow` depends only on `a` and `i` (their Corollary 3.7): for
every `L₁` with `L₁ a ^ τ` inside a canonical word and every `K ≥ τ`, the canonical form of
`L₁ a ^ (K + τ)` is `L₁ a ^ K X`. -/
private theorem can_prefix_wpow_eq {i : ℕ} (h : D.IH n i) {a L X L₁ R₁ : Word} {N K : ℕ}
    (hN : 2 * τ ≤ N) (hK : τ ≤ K) (ha : Primitive a)
    (hnot : ∀ j, 1 ≤ j → j ≤ i → a ∉ D.Root j)
    (hcanLN : D.can i (L ++ wpow a N) = L ++ wpow a (N - τ) ++ X)
    (hX : D.Equiv n i X (wpow a τ)) (hmem : D.can i (L ++ wpow a N) ∈ D.Can i)
    (hW₁ : L₁ ++ wpow a τ ++ R₁ ∈ D.Can i) :
    D.can i (L₁ ++ wpow a (K + τ)) = L₁ ++ wpow a K ++ X := by
  have hsplit : wpow a (N - τ) = wpow a (N - τ - τ) ++ wpow a τ := by
    rw [← wpow_add, Nat.sub_add_cancel (by omega)]
  have h2 : L ++ wpow a (N - τ - τ) ++ wpow a τ ++ X ∈ D.Can i := by
    rw [hcanLN, hsplit] at hmem
    simpa only [List.append_assoc] using hmem
  have hcan : L₁ ++ wpow a K ++ X ∈ D.Can i := h.periodic a L₁ R₁ _ X ha hnot hW₁ h2 K hK
  rw [← h.idempotent _ hcan]
  apply (h.equiv_iff _ _).mp
  have hinv := (D.N n i).inv_mem hX
  rw [mul_inv_rev, inv_inv] at hinv
  have hconj := (N_normal i).conj_mem _ hinv (FreeGroup.mk (L₁ ++ wpow a K))
  unfold Equiv
  rw [wpow_add, ← List.append_assoc, ← FreeGroup.mul_mk,
    show FreeGroup.mk (L₁ ++ wpow a K ++ X) = FreeGroup.mk (L₁ ++ wpow a K) * FreeGroup.mk X from
      FreeGroup.mul_mk.symm]
  convert hconj using 1
  group

/- The formal inverse of a power is the power of the formal inverse. -/
theorem invRev_wpow (a : Word) (k : ℕ) :
    FreeGroup.invRev (wpow a k) = wpow (FreeGroup.invRev a) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e1 : wpow a (k + 1) = wpow a k ++ a := by
      rw [wpow, List.replicate_succ', List.flatten_append, ← wpow]; simp
    have e2 : wpow (FreeGroup.invRev a) (k + 1) =
        FreeGroup.invRev a ++ wpow (FreeGroup.invRev a) k := by
      rw [wpow, List.replicate_succ, List.flatten_cons, ← wpow]
    rw [e1, e2, FreeGroup.invRev_append, ih]

/- Canonical words are closed under inverses (from IH 1, IH 6 and IH 7). -/
theorem invRev_mem_Can (hb : D.Base) {i : ℕ} (hih : ∀ j, 1 ≤ j → j ≤ i → D.IH n j)
    (h : D.IH n i) {A : Word} (hA : A ∈ D.Can i) : FreeGroup.invRev A ∈ D.Can i := by
  rw [← h.idempotent A hA, ← h.can_inv]
  exact can_mem hb i hih _

/- A primitive word that is no root of rank `≤ i` has an inverse with the same properties. -/
theorem primitive_invRev {a : Word} (ha : Primitive a) : Primitive (FreeGroup.invRev a) := by
  refine ⟨?_, ?_, fun g k hg => ?_⟩
  · rw [isCyclicallyReduced_iff_isReduced_append_self, ← FreeGroup.invRev_append]
    have := isCyclicallyReduced_iff_isReduced_append_self.mp ha.1
    rw [FreeGroup.isReduced_iff_reduce_eq, FreeGroup.reduce_invRev,
      FreeGroup.isReduced_iff_reduce_eq.mp this]
  · intro h0
    apply ha.2.1
    rw [← FreeGroup.invRev_invRev (L₁ := a), h0]
    rfl
  · apply ha.2.2 g⁻¹ k
    rw [inv_pow, ← hg, FreeGroup.inv_mk, FreeGroup.invRev_invRev]

/- The canonical form of rank `i` of a suffix `a ^ N R` (`N ≥ τ`) of a canonical word starts with
a word equivalent to `a ^ τ` and keeps `a ^ (N - τ) R` (their Corollary 3.7, second
formula). -/
theorem exists_can_suffix_wpow (hb : D.Base) {i : ℕ} (hih : ∀ j, 1 ≤ j → j ≤ i → D.IH n j)
    (h : D.IH n i) {a L R : Word} {N : ℕ} (hN : τ ≤ N) (ha : Primitive a)
    (hnot : ∀ j, 1 ≤ j → j ≤ i → a ∉ D.Root j) (hW : L ++ wpow a N ++ R ∈ D.Can i) :
    ∃ Y, D.can i (wpow a N ++ R) = Y ++ wpow a (N - τ) ++ R ∧ D.Equiv n i Y (wpow a τ) := by
  have hnot' : ∀ j, 1 ≤ j → j ≤ i → FreeGroup.invRev a ∉ D.Root j := by
    intro j hj1 hj2 hj
    exact hnot j hj1 hj2 (by
      have := (hih j hj1 hj2).root_inv _ hj
      rwa [FreeGroup.invRev_invRev] at this)
  have hW' :
      FreeGroup.invRev R ++ wpow (FreeGroup.invRev a) N ++ FreeGroup.invRev L ∈ D.Can i := by
    have := invRev_mem_Can hb hih h hW
    simpa [FreeGroup.invRev_append, invRev_wpow, List.append_assoc] using this
  obtain ⟨X, hX, hXeq⟩ := exists_can_prefix_wpow h hN (primitive_invRev ha) hnot' hW'
  refine ⟨FreeGroup.invRev X, ?_, ?_⟩
  · have e := congrArg FreeGroup.invRev hX
    rw [← h.can_inv, FreeGroup.invRev_append, FreeGroup.invRev_invRev, invRev_wpow,
      FreeGroup.invRev_invRev] at e
    rw [e]
    simp [FreeGroup.invRev_append, invRev_wpow, FreeGroup.invRev_invRev, List.append_assoc]
  · unfold Equiv at hXeq ⊢
    rw [mk_wpow, ← FreeGroup.inv_mk, inv_pow, inv_inv] at hXeq
    have h2 := (N_normal i).conj_mem _ hXeq (FreeGroup.mk a ^ τ)
    have h3 := (D.N n i).inv_mem h2
    rw [← FreeGroup.inv_mk, mk_wpow]
    convert h3 using 1
    group

/- A word is equivalent to its canonical form (from IH 6 and IH 8). -/
theorem equiv_can (hb : D.Base) {i : ℕ} (hih : ∀ j, 1 ≤ j → j ≤ i → D.IH n j) (h : D.IH n i)
    (A : Word) : D.Equiv n i (D.can i A) A :=
  (h.equiv_iff _ _).mpr (h.idempotent _ (can_mem hb i hih A))

/- Canonical forms of products (their Corollary 3.5):
`can i (can i A · can i B) = can i (A · B)`. -/
theorem can_append_can (hb : D.Base) {i : ℕ} (hih : ∀ j, 1 ≤ j → j ≤ i → D.IH n j)
    (h : D.IH n i) (A B : Word) : D.can i (D.can i A ++ D.can i B) = D.can i (A ++ B) := by
  apply (h.equiv_iff _ _).mp
  have hA := equiv_can hb hih h A
  have hB := equiv_can hb hih h B
  unfold Equiv at hA hB ⊢
  have hconj := (N_normal i).conj_mem _ hB (FreeGroup.mk (D.can i A))
  have hprod := (D.N n i).mul_mem hconj hA
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
  convert hprod using 1
  group

/- Canonical words of every rank are reduced (IH 2 down to rank `0`). -/
theorem reduced_of_mem_Can (hb : D.Base) : ∀ (i : ℕ), (∀ j, 1 ≤ j → j ≤ i → D.IH n j) →
    ∀ A ∈ D.Can i, FreeGroup.IsReduced A := by
  intro i
  induction i with
  | zero =>
    intro _ A hA
    rw [hb.Can_zero] at hA
    exact hA
  | succ i ih =>
    intro hih A hA
    exact ih (fun j hj1 hj2 => hih j hj1 (by omega)) A
      ((hih (i + 1) (by omega) le_rfl).Can_subset hA)

/- **Product preparation** (their Lemma 4.24, main claim). Let `a` be a root of rank `r`,
`a = a₁ a₃`, `L₀ a ^ M` and `Rinv a₃ a ^ K` prefixes of canonical words of rank `r - 1` with
`K ≥ 2 τ` and `M ≥ K + 1`, and suppose the cancellation in the product stops where the paper's
maximality says it does. Then the canonical form of rank `r - 1` of `L₀ a ^ M · a ^ (-K) a₃⁻¹ R`
(`R = Rinv⁻¹`) is `L̃ D₃ R'` for a canonical triangle `(D₁, D₂, D₃)` of rank `r - 1` with
`L̃ D₁ = L₀ a ^ (M - K - 1) a₁` and `R = D₂ R'`. -/
theorem product_preparation (hb : D.Base) {r : ℕ} (hr : 2 ≤ r)
    (hih : ∀ j, 1 ≤ j → j ≤ r - 1 → D.IH n j)
    (hdisj : ∀ j < r, Disjoint (D.Root j) (D.Root r)) (hprim : ∀ a ∈ D.Root r, Primitive a)
    {a a₁ a₃ L₀ Rinv T T' : Word} {M K : ℕ} (ha : a ∈ D.Root r) (ha₁₃ : a = a₁ ++ a₃)
    (hK : 2 * τ ≤ K) (hMK : K + 1 ≤ M)
    (hW₁ : L₀ ++ wpow a M ++ T ∈ D.Can (r - 1))
    (hW₂ : Rinv ++ a₃ ++ wpow a K ++ T' ∈ D.Can (r - 1))
    (hjoin : ∀ x ∈ (L₀ ++ wpow a (M - K - 1) ++ a₁).getLast?,
      ∀ y ∈ (FreeGroup.invRev Rinv).head?, x.1 = y.1 → x.2 = y.2) :
    ∃ Lt D₁ D₂ D₃ R', D.CanTriangle n (r - 1) D₁ D₂ D₃ ∧
      Lt ++ D₁ = L₀ ++ wpow a (M - K - 1) ++ a₁ ∧ FreeGroup.invRev Rinv = D₂ ++ R' ∧
      D.can (r - 1) (L₀ ++ wpow a M ++ (FreeGroup.invRev (a₃ ++ wpow a K) ++
        FreeGroup.invRev Rinv)) = Lt ++ D₃ ++ R' := by
  have h := hih (r - 1) (by omega) le_rfl
  have hap := hprim a ha
  have hnot : ∀ j, 1 ≤ j → j ≤ r - 1 → a ∉ D.Root j := fun j _ hj haj =>
    Set.disjoint_left.mp (hdisj j (by omega)) haj ha
  -- the canonical form of the left factor
  obtain ⟨X, hX, hXeq⟩ := exists_can_prefix_wpow h (by omega : τ ≤ M) hap hnot hW₁
  -- the canonical form of the right factor, with the same tail `X`
  have hW₂' : (Rinv ++ a₃) ++ wpow a τ ++ (wpow a (K - τ) ++ T') ∈ D.Can (r - 1) := by
    have e : wpow a K = wpow a τ ++ wpow a (K - τ) := by
      rw [← wpow_add, Nat.add_sub_cancel' (by omega)]
    rw [e] at hW₂
    simpa only [List.append_assoc] using hW₂
  have hR := can_prefix_wpow_eq h (by omega : 2 * τ ≤ M) (by omega : τ ≤ K - τ) hap hnot hX hXeq
    (can_mem hb _ hih _) hW₂'
  rw [Nat.sub_add_cancel (by omega : τ ≤ K)] at hR
  -- the two canonical factors
  set W := a₃ ++ wpow a (K - τ) ++ X with hWdef
  set P := L₀ ++ wpow a (M - K - 1) ++ a₁ with hPdef
  set A := L₀ ++ wpow a (M - τ) ++ X with hAdef
  set B := FreeGroup.invRev W ++ FreeGroup.invRev Rinv with hBdef
  have hAPW : A = P ++ W := by
    have e : wpow a (M - τ) = wpow a (M - K - 1) ++ a ++ wpow a (K - τ) := by
      rw [show M - τ = (M - K - 1) + 1 + (K - τ) by omega, wpow_add, wpow_add,
        show wpow a 1 = a by simp [wpow]]
    rw [hAdef, hPdef, hWdef, e, ha₁₃]
    simp only [List.append_assoc]
  have hA : A ∈ D.Can (r - 1) := by
    rw [← hX]
    exact can_mem hb _ hih _
  have hB : B ∈ D.Can (r - 1) := by
    have := invRev_mem_Can hb hih h (can_mem hb _ hih (Rinv ++ a₃ ++ wpow a K))
    rw [hR] at this
    rw [hBdef, hWdef]
    simpa [FreeGroup.invRev_append, List.append_assoc] using this
  have hcanAB : D.can (r - 1) (L₀ ++ wpow a M ++
      (FreeGroup.invRev (a₃ ++ wpow a K) ++ FreeGroup.invRev Rinv)) = D.can (r - 1) (A ++ B) := by
    rw [← can_append_can hb hih h, hX]
    congr 2
    rw [← FreeGroup.invRev_append, h.can_inv, show Rinv ++ (a₃ ++ wpow a K) =
      Rinv ++ a₃ ++ wpow a K by simp only [List.append_assoc], hR, hBdef, hWdef]
    simp [FreeGroup.invRev_append, List.append_assoc]
  -- the cancellation in `A · B` is exactly `W W⁻¹`
  have hredAB : FreeGroup.reduce (A ++ B) = P ++ FreeGroup.invRev Rinv := by
    rw [hAPW, hBdef]
    refine reduce_append_cancel ?_ ?_ hjoin
    · rw [← hAPW]; exact reduced_of_mem_Can hb _ hih _ hA
    · rw [← hBdef]; exact reduced_of_mem_Can hb _ hih _ hB
  obtain ⟨A'', B'', X₀, D₁, D₂, D₃, htri, hA1, hB1, hred1, hcan1⟩ := h.triangle A hA B hB
  obtain ⟨hX₀, hPD⟩ := cancel_unique (A₁ := A'' ++ D₁) (B₁ := D₂ ++ B'') (X₁ := X₀)
    (by rw [hA1]) (by rw [hB1, List.append_assoc]) (by rw [hred1]; simp only [List.append_assoc])
    hAPW hBdef hredAB
  refine ⟨A'', D₁, D₂, D₃, B'', htri, hPD, ?_, ?_⟩
  · have e : FreeGroup.invRev W ++ (D₂ ++ B'') = FreeGroup.invRev W ++ FreeGroup.invRev Rinv := by
      rw [← hX₀, ← List.append_assoc, ← hB1, hBdef, hX₀]
    exact (List.append_cancel_left e).symm
  · rw [hcanAB, hcan1]

/- A factor of a power of `a` whose length is `j |a|` (`j ≥ 1`) is the `j`-th power of a cyclic
shift of `a`. -/
theorem eq_wpow_rotate_of_infix {a u : Word} {m j : ℕ} (hj : 1 ≤ j) (hu : u <:+: wpow a m)
    (hlen : u.length = j * a.length) : ∃ k, u = wpow (a.rotate k) j := by
  have hper : u.HasPeriod a.length := (hasPeriod_flatten_replicate a m).infix hu
  have e := eq_flatten_replicate_of_hasPeriod j u hlen hper
  have hta : (u.take a.length).length = a.length := by
    rw [List.length_take]; apply min_eq_left; rw [hlen]; nlinarith
  obtain ⟨s', t', hst⟩ := (List.take_prefix a.length u).isInfix.trans hu
  obtain ⟨k, hk⟩ := cyclContains_of_infix_wpow hta.le m s' t' hst
  have heq : u.take a.length = a.rotate k := hk.eq_of_length (by rw [List.length_rotate, hta])
  exact ⟨k, by rw [e, heq]; rfl⟩

/- Roots of rank `j` are closed under cyclic shifts in both directions. -/
theorem mem_root_of_rotate_mem {j : ℕ} (h : D.IH n j) {a : Word} {k : ℕ}
    (hk : a.rotate k ∈ D.Root j) : a ∈ D.Root j := by
  rcases Nat.eq_zero_or_pos a.length with h0 | hpos
  · rw [List.length_eq_zero_iff.mp h0] at hk ⊢
    simpa using hk
  · have := h.root_rotate _ hk (a.length - k % a.length)
    rw [List.rotate_rotate] at this
    have hmod : (k + (a.length - k % a.length)) % a.length = 0 := by
      have h1 := Nat.mod_lt k hpos
      have h2 := Nat.div_add_mod k a.length
      have e : k + (a.length - k % a.length) = a.length * (k / a.length) + a.length := by
        generalize a.length * (k / a.length) = P at h2 ⊢
        omega
      rw [e, ← Nat.mul_succ, Nat.mul_mod_right]
    rw [← List.rotate_mod, hmod, List.rotate_zero] at this
    exact this

/- **Product preparation, the bound** (their Lemma 4.24, last claim): if the left side of a
canonical triangle of rank `i` is a suffix of `L₀ Q`, where `Q` is a factor of a power of a
primitive word `a` that is no root of rank `≤ i` and `|Q| ≥ τ |a|`, then the triangle leaves
`L₀ w₀` with `w₀` a prefix of `Q` longer than `|Q| - τ |a|`. -/
theorem exists_prefix_of_triangle {i m : ℕ} (hih : ∀ j, 1 ≤ j → j ≤ i → D.IH n j)
    {a L₀ Q Lt D₁ D₂ D₃ : Word} (hap : Primitive a) (hnot : ∀ j, 1 ≤ j → j ≤ i → a ∉ D.Root j)
    (htri : D.CanTriangle n i D₁ D₂ D₃) (hsplit : Lt ++ D₁ = L₀ ++ Q) (hQ : Q <:+: wpow a m)
    (hQlen : τ * a.length ≤ Q.length) :
    ∃ w₀, Lt = L₀ ++ w₀ ∧ w₀ <+: Q ∧ Q.length < w₀.length + τ * a.length := by
  have hD₁ : D₁.length < τ * a.length := by
    by_contra hle
    push Not at hle
    set u := Q.drop (Q.length - τ * a.length) with hu
    have hulen : u.length = τ * a.length := by rw [hu, List.length_drop]; omega
    have husuf : u <:+ Q := List.drop_suffix _ _
    obtain ⟨k, hk⟩ := eq_wpow_rotate_of_infix (by simp [τ]) (husuf.isInfix.trans hQ) hulen
    have hsufD : u <:+ D₁ := by
      have h1 : u <:+ L₀ ++ Q := husuf.trans (List.suffix_append _ _)
      rw [← hsplit] at h1
      exact List.suffix_of_suffix_length_le h1 (List.suffix_append _ _) (by omega)
    refine htri.1 (a.rotate k) (hap.rotate k) (fun j hj1 hj2 hjk => hnot j hj1 hj2
      (mem_root_of_rotate_mem (hih j hj1 hj2) hjk)) ?_
    rw [← hk]
    exact hsufD.isInfix
  have hsufQ : D₁ <:+ Q := by
    have h1 : D₁ <:+ L₀ ++ Q := by rw [← hsplit]; exact List.suffix_append _ _
    exact List.suffix_of_suffix_length_le h1 (List.suffix_append _ _) (by omega)
  obtain ⟨w₀, hw₀⟩ := hsufQ
  refine ⟨w₀, ?_, ⟨D₁, hw₀⟩, ?_⟩
  · have : Lt ++ D₁ = (L₀ ++ w₀) ++ D₁ := by rw [hsplit, ← hw₀, List.append_assoc]
    exact List.append_cancel_right this
  · have := congrArg List.length hw₀
    rw [List.length_append] at this
    omega

/- The canonical form of rank `i` of a factor `a ^ N₁ A a ^ N₂` (`N₁, N₂ ≥ τ`) of a canonical
word, `a` primitive and no root of rank `≤ i`, is `Y a ^ (N₁ - τ) A a ^ (N₂ - τ) X` with `X` and `Y`
equivalent to `a ^ τ` (their Corollary 3.7, third formula). -/
theorem exists_can_middle_wpow (hb : D.Base) {i : ℕ} (hih : ∀ j, 1 ≤ j → j ≤ i → D.IH n j)
    (h : D.IH n i) {a L A R : Word} {N₁ N₂ : ℕ} (hN₁ : τ ≤ N₁) (hN₂ : τ ≤ N₂) (ha : Primitive a)
    (hnot : ∀ j, 1 ≤ j → j ≤ i → a ∉ D.Root j)
    (hW : L ++ wpow a N₁ ++ A ++ wpow a N₂ ++ R ∈ D.Can i) :
    ∃ X Y, D.can i (wpow a N₁ ++ A ++ wpow a N₂) =
      Y ++ wpow a (N₁ - τ) ++ A ++ wpow a (N₂ - τ) ++ X ∧
      D.Equiv n i X (wpow a τ) ∧ D.Equiv n i Y (wpow a τ) := by
  have hW' : L ++ wpow a N₁ ++ (A ++ wpow a N₂ ++ R) ∈ D.Can i := by
    simpa only [List.append_assoc] using hW
  obtain ⟨Y, hY, hYeq⟩ := exists_can_suffix_wpow hb hih h hN₁ ha hnot hW'
  have hV : (Y ++ wpow a (N₁ - τ) ++ A) ++ wpow a N₂ ++ R ∈ D.Can i := by
    have := can_mem hb i hih (wpow a N₁ ++ (A ++ wpow a N₂ ++ R))
    rw [hY] at this
    simpa only [List.append_assoc] using this
  obtain ⟨X, hX, hXeq⟩ := exists_can_prefix_wpow h hN₂ ha hnot hV
  refine ⟨X, Y, ?_, hXeq, hYeq⟩
  have heq : D.can i (wpow a N₁ ++ A ++ wpow a N₂) =
      D.can i (Y ++ wpow a (N₁ - τ) ++ A ++ wpow a N₂) := by
    apply (h.equiv_iff _ _).mp
    unfold Equiv at hYeq ⊢
    have hinv := (D.N n i).inv_mem hYeq
    have e : wpow a N₁ = wpow a τ ++ wpow a (N₁ - τ) := by
      rw [← wpow_add, Nat.add_sub_cancel' hN₁]
    rw [e]
    simp only [← FreeGroup.mul_mk, mul_inv_rev] at hinv ⊢
    convert hinv using 1
    group
  rw [heq, hX]

/- Inverting an equivalence with `a ^ τ` gives one with `(a⁻¹) ^ τ`. -/
private theorem equiv_invRev_wpow {i : ℕ} {Y a : Word} (hY : D.Equiv n i Y (wpow a τ)) :
    D.Equiv n i (FreeGroup.invRev Y) (wpow (FreeGroup.invRev a) τ) := by
  unfold Equiv at hY ⊢
  rw [← invRev_wpow, ← FreeGroup.inv_mk, ← FreeGroup.inv_mk, inv_inv]
  have h2 := (N_normal i).conj_mem _ ((D.N n i).inv_mem hY) (FreeGroup.mk Y)⁻¹
  convert h2 using 1
  group

/- The head `Y` of `exists_can_suffix_wpow` depends only on `a` and `i`: for every `R₁` with
`a ^ τ R₁` inside a canonical word and every `K ≥ τ`, the canonical form of `a ^ (K + τ) R₁` is
`Y a ^ K R₁`. -/
private theorem can_suffix_wpow_eq (hb : D.Base) {i : ℕ} (hih : ∀ j, 1 ≤ j → j ≤ i → D.IH n j)
    (h : D.IH n i) {a R Y L₁ R₁ : Word} {N K : ℕ} (hN : 2 * τ ≤ N) (hK : τ ≤ K)
    (ha : Primitive a) (hnot : ∀ j, 1 ≤ j → j ≤ i → a ∉ D.Root j)
    (hcanNR : D.can i (wpow a N ++ R) = Y ++ wpow a (N - τ) ++ R)
    (hY : D.Equiv n i Y (wpow a τ)) (hW₁ : L₁ ++ wpow a τ ++ R₁ ∈ D.Can i) :
    D.can i (wpow a (K + τ) ++ R₁) = Y ++ wpow a K ++ R₁ := by
  have hnot' : ∀ j, 1 ≤ j → j ≤ i → FreeGroup.invRev a ∉ D.Root j := by
    intro j hj1 hj2 hj
    exact hnot j hj1 hj2 (by
      have := (hih j hj1 hj2).root_inv _ hj
      rwa [FreeGroup.invRev_invRev] at this)
  have hcan' : D.can i (FreeGroup.invRev R ++ wpow (FreeGroup.invRev a) N) =
      FreeGroup.invRev R ++ wpow (FreeGroup.invRev a) (N - τ) ++ FreeGroup.invRev Y := by
    have e := congrArg FreeGroup.invRev hcanNR
    rw [← h.can_inv] at e
    simpa [FreeGroup.invRev_append, invRev_wpow, List.append_assoc] using e
  have hW₁' : FreeGroup.invRev R₁ ++ wpow (FreeGroup.invRev a) τ ++ FreeGroup.invRev L₁ ∈
      D.Can i := by
    have := invRev_mem_Can hb hih h hW₁
    simpa [FreeGroup.invRev_append, invRev_wpow, List.append_assoc] using this
  have hres := can_prefix_wpow_eq h hN hK (primitive_invRev ha) hnot' hcan'
    (equiv_invRev_wpow hY) (can_mem hb i hih _) hW₁'
  have e := congrArg FreeGroup.invRev hres
  rw [← h.can_inv] at e
  simpa [FreeGroup.invRev_append, invRev_wpow, FreeGroup.invRev_invRev, List.append_assoc]
    using e

/- The middle claim with the canonical tail `X` and head `Y` of `a` (their Corollary 3.7,
third formula, with `X` and `Y` depending only on `a` and `i`). -/
theorem can_middle_wpow_eq (hb : D.Base) {i : ℕ} (hih : ∀ j, 1 ≤ j → j ≤ i → D.IH n j)
    (h : D.IH n i) {a L R X Y L₀ A R₀ : Word} {N N' N₁ N₂ : ℕ} (hN : 2 * τ ≤ N)
    (hN' : 2 * τ ≤ N') (hN₁ : 2 * τ ≤ N₁) (hN₂ : 2 * τ ≤ N₂) (ha : Primitive a)
    (hnot : ∀ j, 1 ≤ j → j ≤ i → a ∉ D.Root j)
    (hcanLN : D.can i (L ++ wpow a N) = L ++ wpow a (N - τ) ++ X) (hX : D.Equiv n i X (wpow a τ))
    (hcanNR : D.can i (wpow a N' ++ R) = Y ++ wpow a (N' - τ) ++ R)
    (hY : D.Equiv n i Y (wpow a τ)) (hW : L₀ ++ wpow a N₁ ++ A ++ wpow a N₂ ++ R₀ ∈ D.Can i) :
    D.can i (wpow a N₁ ++ A ++ wpow a N₂) = Y ++ wpow a (N₁ - τ) ++ A ++ wpow a (N₂ - τ) ++ X := by
  have e₁ : wpow a N₁ = wpow a (N₁ - τ) ++ wpow a τ := by
    rw [← wpow_add, Nat.sub_add_cancel (by omega)]
  have e₂ : wpow a N₂ = wpow a τ ++ wpow a (N₂ - τ) := by
    rw [← wpow_add, Nat.add_sub_cancel' (by omega)]
  -- step 1: the head
  have hW₁ : (L₀ ++ wpow a (N₁ - τ)) ++ wpow a τ ++ (A ++ wpow a N₂ ++ R₀) ∈ D.Can i := by
    rw [e₁] at hW; simpa only [List.append_assoc] using hW
  have h1 := can_suffix_wpow_eq hb hih h hN' (by omega : τ ≤ N₁ - τ) ha hnot hcanNR hY hW₁
  rw [Nat.sub_add_cancel (by omega : τ ≤ N₁)] at h1
  -- step 2: the tail
  have hV : (Y ++ wpow a (N₁ - τ) ++ A) ++ wpow a τ ++ (wpow a (N₂ - τ) ++ R₀) ∈ D.Can i := by
    have := can_mem hb i hih (wpow a N₁ ++ (A ++ wpow a N₂ ++ R₀))
    rw [h1, e₂] at this
    simpa only [List.append_assoc] using this
  have h2 := can_prefix_wpow_eq h hN (by omega : τ ≤ N₂ - τ) ha hnot hcanLN hX
    (can_mem hb i hih _) hV
  rw [Nat.sub_add_cancel (by omega : τ ≤ N₂)] at h2
  -- step 3: replace the head `a ^ τ` by `Y`
  have heq : D.can i (wpow a N₁ ++ A ++ wpow a N₂) =
      D.can i (Y ++ wpow a (N₁ - τ) ++ A ++ wpow a N₂) := by
    apply (h.equiv_iff _ _).mp
    unfold Equiv at hY ⊢
    have hinv := (D.N n i).inv_mem hY
    have e : wpow a N₁ = wpow a τ ++ wpow a (N₁ - τ) := by
      rw [← wpow_add, Nat.add_sub_cancel' (by omega)]
    rw [e]
    simp only [← FreeGroup.mul_mk, mul_inv_rev] at hinv ⊢
    convert hinv using 1
    group
  rw [heq, h2]

/- Freeness modulo a rank is symmetric under inverses. -/
theorem freeModRank_invRev {α i : ℕ} (hih : ∀ j, 1 ≤ j → j ≤ i → D.IH n j) {W : Word}
    (hW : D.FreeModRank α i W) : D.FreeModRank α i (FreeGroup.invRev W) := by
  intro b hb hbnot hsub
  refine hW (FreeGroup.invRev b) (primitive_invRev hb) (fun j hj1 hj2 hj => hbnot j hj1 hj2 ?_) ?_
  · have := (hih j hj1 hj2).root_inv _ hj
    rwa [FreeGroup.invRev_invRev] at this
  · obtain ⟨s, t, hst⟩ := hsub
    refine ⟨FreeGroup.invRev t, FreeGroup.invRev s, ?_⟩
    have := congrArg FreeGroup.invRev hst
    rw [FreeGroup.invRev_invRev] at this
    rw [← this]
    simp [FreeGroup.invRev_append, invRev_wpow, List.append_assoc]

/- The inverse of a power of a letter is one. -/
theorem LetterPower.invRev {W : Word} (h : LetterPower W) : LetterPower (FreeGroup.invRev W) := by
  obtain ⟨k, l, rfl⟩ := h
  exact ⟨k, (l.1, !l.2), by simp [FreeGroup.invRev]⟩

/- Canonical triangles are symmetric under inverses: `(D₂⁻¹, D₁⁻¹, D₃⁻¹)`. -/
theorem canTriangle_invRev {i : ℕ} (hih : ∀ j, 1 ≤ j → j ≤ i → D.IH n j) {D₁ D₂ D₃ : Word}
    (h : D.CanTriangle n i D₁ D₂ D₃) :
    D.CanTriangle n i (FreeGroup.invRev D₂) (FreeGroup.invRev D₁) (FreeGroup.invRev D₃) := by
  obtain ⟨h1, h2, h3, heq, hl⟩ := h
  refine ⟨freeModRank_invRev hih h2, freeModRank_invRev hih h1, freeModRank_invRev hih h3, ?_,
    fun hi => ⟨(hl hi).2.1.invRev, (hl hi).1.invRev, (hl hi).2.2.invRev⟩⟩
  unfold Equiv at heq ⊢
  have hinv := (D.N n i).inv_mem heq
  have hconj := (N_normal i).conj_mem _ hinv (FreeGroup.mk D₃)⁻¹
  rw [← FreeGroup.invRev_append, ← FreeGroup.inv_mk, ← FreeGroup.inv_mk, inv_inv]
  simp only [← FreeGroup.mul_mk] at hconj ⊢
  convert hconj using 1
  group

/- **Product preparation, mirrored** (their comment after Lemma 4.24): when the right power is the
longer one (`K ≥ M + 1`), the canonical form of rank `r - 1` of `L₀ a ^ M · a ^ (-K) a₃⁻¹ R` is
`L̃ D₃ R'` with `L₀ = L̃ D₁` and `D₂ R' = (Rinv a₃ a ^ (K - M - 1) a)⁻¹`, for a canonical triangle
`(D₁, D₂, D₃)` of rank `r - 1`. -/
theorem product_preparation_left (hb : D.Base) {r : ℕ} (hr : 2 ≤ r)
    (hih : ∀ j, 1 ≤ j → j ≤ r - 1 → D.IH n j)
    (hdisj : ∀ j < r, Disjoint (D.Root j) (D.Root r)) (hprim : ∀ a ∈ D.Root r, Primitive a)
    {a a₃ L₀ Rinv T T' : Word} {M K : ℕ} (ha : a ∈ D.Root r) (hM : 2 * τ ≤ M) (hKM : M + 1 ≤ K)
    (hW₁ : L₀ ++ wpow a M ++ T ∈ D.Can (r - 1))
    (hW₂ : Rinv ++ a₃ ++ wpow a K ++ T' ∈ D.Can (r - 1))
    (hjoin : ∀ x ∈ (Rinv ++ a₃ ++ wpow a (K - M - 1) ++ a).getLast?,
      ∀ y ∈ (FreeGroup.invRev L₀).head?, x.1 = y.1 → x.2 = y.2) :
    ∃ Lt D₁ D₂ D₃ R', D.CanTriangle n (r - 1) D₁ D₂ D₃ ∧ L₀ = Lt ++ D₁ ∧
      D₂ ++ R' = FreeGroup.invRev (Rinv ++ a₃ ++ wpow a (K - M - 1) ++ a) ∧
      D.can (r - 1) (L₀ ++ wpow a M ++ (FreeGroup.invRev (a₃ ++ wpow a K) ++
        FreeGroup.invRev Rinv)) = Lt ++ D₃ ++ R' := by
  have h := hih (r - 1) (by omega) le_rfl
  obtain ⟨Lt', D₁', D₂', D₃', R'', htri, hsplit, hR'', hcan⟩ :=
    product_preparation (a₁ := a) (a₃ := []) (L₀ := Rinv ++ a₃) (Rinv := L₀) (M := K) (K := M)
      (T := T') (T' := T) hb hr hih hdisj hprim ha (by simp) hM hKM
      (by simpa only [List.append_assoc] using hW₂) (by simpa using hW₁) hjoin
  refine ⟨FreeGroup.invRev R'', FreeGroup.invRev D₂', FreeGroup.invRev D₁',
    FreeGroup.invRev D₃', FreeGroup.invRev Lt', canTriangle_invRev hih htri, ?_, ?_, ?_⟩
  · have := congrArg FreeGroup.invRev hR''
    rw [FreeGroup.invRev_invRev, FreeGroup.invRev_append] at this
    exact this
  · rw [← FreeGroup.invRev_append, hsplit]
  · have e := congrArg FreeGroup.invRev hcan
    rw [← h.can_inv] at e
    have hw : FreeGroup.invRev (Rinv ++ a₃ ++ wpow a K ++
        (FreeGroup.invRev ([] ++ wpow a M) ++ FreeGroup.invRev L₀)) =
        L₀ ++ wpow a M ++ (FreeGroup.invRev (a₃ ++ wpow a K) ++ FreeGroup.invRev Rinv) := by
      simp [FreeGroup.invRev_append, FreeGroup.invRev_invRev, List.append_assoc]
    rw [hw] at e
    rw [e]
    simp [FreeGroup.invRev_append, List.append_assoc]

/- Pumping a power inside one canonical word (IH 11 applied to the word twice): if
`L a ^ k R` is canonical with `k ≥ τ` and `a` primitive and no root of rank `≤ i`, then so is
`L a ^ M R` for every `M ≥ τ`. -/
theorem mem_Can_wpow {i : ℕ} (h : D.IH n i) {a L R : Word} {k M : ℕ} (hk : τ ≤ k) (hM : τ ≤ M)
    (ha : Primitive a) (hnot : ∀ j, 1 ≤ j → j ≤ i → a ∉ D.Root j)
    (hW : L ++ wpow a k ++ R ∈ D.Can i) : L ++ wpow a M ++ R ∈ D.Can i := by
  have e₁ : wpow a k = wpow a τ ++ wpow a (k - τ) := by
    rw [← wpow_add, Nat.add_sub_cancel' hk]
  have e₂ : wpow a k = wpow a (k - τ) ++ wpow a τ := by
    rw [← wpow_add, Nat.sub_add_cancel hk]
  have h1 : L ++ wpow a τ ++ (wpow a (k - τ) ++ R) ∈ D.Can i := by
    rw [e₁] at hW; simpa only [List.append_assoc] using hW
  have h2 : (L ++ wpow a (k - τ)) ++ wpow a τ ++ R ∈ D.Can i := by
    rw [e₂] at hW; simpa only [List.append_assoc] using hW
  exact h.periodic a L _ _ R ha hnot h1 h2 M hM

end Data

end MathlibExt.GroupTheory.FreeBurnside.Internal
