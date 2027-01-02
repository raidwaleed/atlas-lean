/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Canonical.Turns
import Mathlib.Tactic

/-!
# The free group acts on the classes of semicanonical words of rank `r`

This file replaces the auxiliary group of Atkarskaya, Rips and Tent (arXiv:2303.15997v5, Section 6).
Let `S` be a set of canonical words of rank `r - 1`, the semicanonical words of rank `r`, with an
equivalence relation `E`: `A` becomes `B` by turns of rank `r`. The source defines a product of two
classes. Here only single letters act: the class of `A` is sent by the letter `z` to the class of
the canonical form of rank `r - 1` of `A z`. The inverse letter undoes this, so the free group acts
on the classes from the right, and in the same way from the left. Both actions commute, and they
agree on the class of the empty word, whose orbit is everything. So a relator acts trivially as soon
as it fixes the class of the empty word, and this replaces the associativity of the product. Hence
two words of `S` that are equal modulo the relators of ranks at most `r` are equivalent
(`TurnSystem.rel_of_equiv`).

`TurnSystem` lists what this argument needs from the analysis of turns.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal.Data

variable {D : Data} {n r : ℕ}

/- What the action on classes needs from the turns of rank `r`: a set `S` of canonical words of
rank `r - 1`, a subset `S₀` of words that stay in `S` after multiplication by a letter on each side,
and an equivalence relation `E` on `S`. -/
structure TurnSystem (D : Data) (n r : ℕ) (S₀ S : Set Word) (E : Word → Word → Prop) : Prop where
  subset : S ⊆ D.Can (r - 1)
  small_subset : S₀ ⊆ S
  nil_mem : [] ∈ S₀
  inv_mem : ∀ A ∈ S, FreeGroup.invRev A ∈ S
  refl : ∀ A ∈ S, E A A
  symm : ∀ A ∈ S, ∀ B ∈ S, E A B → E B A
  trans : ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, E A B → E B C → E A C
  inv : ∀ A ∈ S, ∀ B ∈ S, E A B → E (FreeGroup.invRev A) (FreeGroup.invRev B)
  /-- Related words are equal modulo the relators of ranks at most `r`. -/
  equiv : ∀ A ∈ S, ∀ B ∈ S, E A B → D.Equiv n r A B
  /-- Every class has a member in `S₀`. -/
  small : ∀ A ∈ S, ∃ A' ∈ S₀, E A A'
  /-- Words of `S₀` stay in `S` after multiplication by a letter on the right, on the left, or on
  both sides. -/
  mul_right_mem : ∀ A ∈ S₀, ∀ z : Letter, D.can (r - 1) (A ++ [z]) ∈ S
  mul_left_mem : ∀ A ∈ S₀, ∀ y : Letter, D.can (r - 1) ([y] ++ A) ∈ S
  mul_both_mem : ∀ A ∈ S₀, ∀ y z : Letter, D.can (r - 1) ([y] ++ A ++ [z]) ∈ S
  /-- The canonical forms of rank `r - 1` of the prefixes of a word of `S₀` lie in `S`. -/
  prefix_mem : ∀ A ∈ S₀, ∀ p, p <+: A → D.can (r - 1) p ∈ S
  /-- Multiplication by a letter respects the relation. -/
  compat : ∀ A ∈ S, ∀ B ∈ S, E A B → ∀ z : Letter, D.can (r - 1) (A ++ [z]) ∈ S →
    D.can (r - 1) (B ++ [z]) ∈ S → E (D.can (r - 1) (A ++ [z])) (D.can (r - 1) (B ++ [z]))
  /-- Every relator of rank at most `r` splits into two parts `p`, `q` such that the words read
  along `p` and along the inverse of `q` stay in `S`, and the two ends are related. -/
  relator : ∀ j, 1 ≤ j → j ≤ r → ∀ a ∈ D.Root j, ∃ p q, p ++ q = wpow a n ∧
    (∀ p', p' <+: p → D.can (r - 1) p' ∈ S) ∧
      (∀ s, s <:+ q → D.can (r - 1) (FreeGroup.invRev s) ∈ S) ∧
      E (D.can (r - 1) p) (D.can (r - 1) (FreeGroup.invRev q))

/- Equivalence of words modulo the relators is symmetric. -/
theorem equiv_symm {i : ℕ} {A B : Word} (h : D.Equiv n i A B) : D.Equiv n i B A := by
  unfold Equiv at h ⊢
  simpa using (D.N n i).inv_mem h

/- Equivalence of words modulo the relators is transitive. -/
theorem equiv_trans {i : ℕ} {A B C : Word} (h : D.Equiv n i A B) (h' : D.Equiv n i B C) :
    D.Equiv n i A C := by
  unfold Equiv at h h' ⊢
  convert (D.N n i).mul_mem h h' using 1
  group

/- Equivalence modulo the relators of ranks at most `i` implies equivalence for each larger bound.
-/
theorem equiv_mono {i j : ℕ} (hij : i ≤ j) {A B : Word} (h : D.Equiv n i A B) : D.Equiv n j A B :=
  N_mono hij h

/- Two words equal in the free group have the same canonical form. -/
theorem can_congr {i : ℕ} (h : D.IH n i) {A B : Word} (hAB : FreeGroup.mk A = FreeGroup.mk B) :
    D.can i A = D.can i B :=
  (h.equiv_iff A B).mp (equiv_of_mk_eq hAB)

/- The canonical form of a product only depends on the canonical form of the first factor. -/
theorem can_can_append {i : ℕ} (h : D.IH n i) (hc : ∀ A, D.Equiv n i (D.can i A) A) (A B : Word) :
    D.can i (D.can i A ++ B) = D.can i (A ++ B) := by
  refine (h.equiv_iff _ _).mp ?_
  have h1 := hc A
  unfold Equiv at h1 ⊢
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  exact h1

/- The canonical form of a product only depends on the canonical form of the second factor. -/
private theorem can_append_can_right {i : ℕ} (h : D.IH n i) (hc : ∀ A, D.Equiv n i (D.can i A) A)
    (A B : Word) : D.can i (A ++ D.can i B) = D.can i (A ++ B) := by
  refine (h.equiv_iff _ _).mp ?_
  have h1 := (N_normal i).conj_mem _ (hc B) (FreeGroup.mk A)
  unfold Equiv
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
  convert h1 using 1
  group

namespace TurnSystem

variable {S₀ S : Set Word} {E : Word → Word → Prop} (T : D.TurnSystem n r S₀ S E)

include T

/- Every class has a member that stays in `S` after multiplication by a given letter. -/
private theorem step (A : Word) (hA : A ∈ S) (z : Letter) :
    ∃ A' ∈ S, E A A' ∧ D.can (r - 1) (A' ++ [z]) ∈ S := by
  obtain ⟨A', hA', hE⟩ := T.small A hA
  exact ⟨A', T.small_subset hA', hE, T.mul_right_mem A' hA' z⟩

/-- The relation as a setoid on the words of `S`. -/
private def setoid : Setoid S where
  r A B := E A.1 B.1
  iseqv := ⟨fun A => T.refl _ A.2, fun {A B} h => T.symm _ A.2 _ B.2 h,
    fun {A B C} h h' => T.trans _ A.2 _ B.2 _ C.2 h h'⟩

/-- A member of the class of `A` that stays in `S` after multiplication by `z`, multiplied by
`z`. -/
private noncomputable def stepWord (z : Letter) (A : S) : S :=
  ⟨D.can (r - 1) ((T.step A.1 A.2 z).choose ++ [z]), (T.step A.1 A.2 z).choose_spec.2.2⟩

/-- The action of a letter on classes. -/
private noncomputable def act (z : Letter) : Quotient T.setoid → Quotient T.setoid :=
  Quotient.map (T.stepWord z) fun A B h => by
    obtain ⟨hA, hAA', hA'⟩ := (T.step A.1 A.2 z).choose_spec
    obtain ⟨hB, hBB', hB'⟩ := (T.step B.1 B.2 z).choose_spec
    exact T.compat _ hA _ hB (T.trans _ hA _ A.2 _ hB (T.symm _ A.2 _ hA hAA')
      (T.trans _ A.2 _ B.2 _ hB h hBB')) z hA' hB'

/- On a word that stays in `S` after multiplication by `z`, the letter `z` acts by this
multiplication. -/
private theorem act_mk (z : Letter) (A : S) (h : D.can (r - 1) (A.1 ++ [z]) ∈ S) :
    T.act z (Quotient.mk T.setoid A) = Quotient.mk T.setoid ⟨_, h⟩ := by
  obtain ⟨hA, hAA', hA'⟩ := (T.step A.1 A.2 z).choose_spec
  exact Quotient.sound (T.compat _ hA _ A.2 (T.symm _ A.2 _ hA hAA') z hA' h)

variable (h : D.IH n (r - 1)) (hc : ∀ A, D.Equiv n (r - 1) (D.can (r - 1) A) A)

include h hc

/- The inverse letter undoes the action of a letter. -/
private theorem act_invLetter (z : Letter) (q : Quotient T.setoid) :
    T.act (invLetter z) (T.act z q) = q := by
  induction q using Quotient.inductionOn with
  | _ A =>
    obtain ⟨A', hA', hE, hz⟩ := T.step A.1 A.2 z
    have hq : Quotient.mk T.setoid A = Quotient.mk T.setoid ⟨A', hA'⟩ := Quotient.sound hE
    have hback : D.can (r - 1) (D.can (r - 1) (A' ++ [z]) ++ [invLetter z]) = A' := by
      rw [can_can_append h hc]
      refine (can_congr h (B := A') ?_).trans (h.idempotent A' (T.subset hA'))
      have h1 : FreeGroup.mk [z] * FreeGroup.mk [invLetter z] = 1 := by
        rw [← inv_eq_iff_mul_eq_one, FreeGroup.inv_mk]
        rfl
      rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mul_assoc, h1, mul_one]
    rw [hq, T.act_mk z ⟨A', hA'⟩ hz, T.act_mk (invLetter z) ⟨_, hz⟩ (by rw [hback]; exact hA')]
    exact congrArg (Quotient.mk T.setoid) (Subtype.ext hback)

/-- The action of a letter as a permutation of the classes. -/
private noncomputable def perm (z : Letter) : Equiv.Perm (Quotient T.setoid) where
  toFun := T.act z
  invFun := T.act (invLetter z)
  left_inv := T.act_invLetter h hc z
  right_inv q := by
    have := T.act_invLetter h hc (invLetter z) q
    rwa [show invLetter (invLetter z) = z by simp [invLetter]] at this

/-- The action of the free group on the classes, from the right. -/
private noncomputable def hom : FreeGroup (Fin 2) →* (Equiv.Perm (Quotient T.setoid))ᵐᵒᵖ :=
  FreeGroup.lift fun i => MulOpposite.op (T.perm h hc (i, true))

private theorem hom_letter (z : Letter) :
    T.hom h hc (FreeGroup.mk [z]) = MulOpposite.op (T.perm h hc z) := by
  obtain ⟨i, b⟩ := z
  cases b
  · have : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := by
      rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
    rw [this, map_inv, hom, FreeGroup.lift_apply_of, ← MulOpposite.op_inv]
    refine congrArg MulOpposite.op (Equiv.ext fun q => ?_)
    rfl
  · exact FreeGroup.lift_apply_of

/-- The action of a word: its letters act from left to right. -/
private noncomputable def run (w : Word) (q : Quotient T.setoid) : Quotient T.setoid :=
  (T.hom h hc (FreeGroup.mk w)).unop q

private theorem run_nil (q : Quotient T.setoid) : T.run h hc [] q = q := by
  rw [run, ← FreeGroup.one_eq_mk, map_one]; rfl

private theorem run_append (w w' : Word) (q : Quotient T.setoid) :
    T.run h hc (w ++ w') q = T.run h hc w' (T.run h hc w q) := by
  rw [run, ← FreeGroup.mul_mk, map_mul]; rfl

private theorem run_singleton (z : Letter) (q : Quotient T.setoid) : T.run h hc
    [z] q = T.act z q := by
  rw [run, hom_letter]; rfl

/- If the words read along `w` from `A` stay in `S`, then `w` acts on the class of `A` by
multiplication. -/
private theorem run_mk (w : Word) (A : S) (hw : ∀ p, p <+: w → D.can (r - 1) (A.1 ++ p) ∈ S) :
    T.run h hc w (Quotient.mk T.setoid A) =
      Quotient.mk T.setoid ⟨_, hw w (List.prefix_refl w)⟩ := by
  induction w generalizing A with
  | nil =>
    rw [run_nil]
    refine congrArg (Quotient.mk T.setoid) (Subtype.ext ?_)
    simp only [List.append_nil]
    exact (h.idempotent _ (T.subset A.2)).symm
  | cons z w ih =>
    have hz : D.can (r - 1) (A.1 ++ [z]) ∈ S := hw [z] ⟨w, rfl⟩
    have hcomp : ∀ p, D.can (r - 1) (D.can (r - 1) (A.1 ++ [z]) ++ p) =
        D.can (r - 1) (A.1 ++ z :: p) := fun p => by
      rw [can_can_append h hc, List.append_assoc]; rfl
    refine (T.run_append h hc [z] w _).trans ?_
    rw [run_singleton, T.act_mk z A hz, ih ⟨_, hz⟩ fun p hp => by
      rw [hcomp]; exact hw _ ((List.prefix_cons_inj z).mpr hp)]
    exact congrArg (Quotient.mk T.setoid) (Subtype.ext (hcomp w))

/-- The class of the inverse. -/
private def invClass : Quotient T.setoid → Quotient T.setoid :=
  Quotient.map (fun A => ⟨FreeGroup.invRev A.1, T.inv_mem _ A.2⟩)
    fun A B hAB => T.inv _ A.2 _ B.2 hAB

/-- The action of a letter on classes from the left. -/
private noncomputable def lact (y : Letter) (q : Quotient T.setoid) : Quotient T.setoid :=
  T.invClass (T.act (invLetter y) (T.invClass q))

omit hc in
/- On a word that stays in `S` after multiplication by `y` from the left, the letter `y` acts by
this multiplication. -/
private theorem lact_mk (y : Letter) (A : S) (hy : D.can (r - 1) ([y] ++ A.1) ∈ S) :
    T.lact y (Quotient.mk T.setoid A) = Quotient.mk T.setoid ⟨_, hy⟩ := by
  have h1 : D.can (r - 1) (FreeGroup.invRev A.1 ++ [invLetter y]) =
      FreeGroup.invRev (D.can (r - 1) ([y] ++ A.1)) := by
    rw [← h.can_inv]
    refine congrArg _ ?_
    simp [FreeGroup.invRev, invLetter]
  have h2 : D.can (r - 1) (FreeGroup.invRev A.1 ++ [invLetter y]) ∈ S := by
    rw [h1]; exact T.inv_mem _ hy
  change T.invClass (T.act (invLetter y) (Quotient.mk T.setoid ⟨_, T.inv_mem _ A.2⟩)) = _
  rw [T.act_mk (invLetter y) ⟨_, T.inv_mem _ A.2⟩ h2]
  refine congrArg (Quotient.mk T.setoid) (Subtype.ext ?_)
  change FreeGroup.invRev (D.can (r - 1) (FreeGroup.invRev A.1 ++ [invLetter y])) = _
  rw [h1, FreeGroup.invRev_invRev]

/- The actions of letters from the left and from the right commute. -/
private theorem act_lact (y z : Letter) (q : Quotient T.setoid) :
    T.act z (T.lact y q) = T.lact y (T.act z q) := by
  induction q using Quotient.inductionOn with
  | _ A =>
    obtain ⟨A', hA', hE⟩ := T.small A.1 A.2
    have e1 : D.can (r - 1) (D.can (r - 1) ([y] ++ A') ++ [z]) =
        D.can (r - 1) ([y] ++ A' ++ [z]) := can_can_append h hc _ _
    have e2 : D.can (r - 1) ([y] ++ D.can (r - 1) (A' ++ [z])) =
        D.can (r - 1) ([y] ++ A' ++ [z]) := by
      rw [List.append_assoc]; exact can_append_can_right h hc _ _
    rw [show Quotient.mk T.setoid A = Quotient.mk T.setoid ⟨A', T.small_subset hA'⟩ from
        Quotient.sound hE,
      T.lact_mk h y ⟨A', _⟩ (T.mul_left_mem A' hA' y),
      T.act_mk z ⟨A', _⟩ (T.mul_right_mem A' hA' z),
      T.act_mk z ⟨_, T.mul_left_mem A' hA' y⟩ (by rw [e1]; exact T.mul_both_mem A' hA' y z),
      T.lact_mk h y ⟨_, T.mul_right_mem A' hA' z⟩ (by rw [e2]; exact T.mul_both_mem A' hA' y z)]
    exact congrArg (Quotient.mk T.setoid) (Subtype.ext (e1.trans e2.symm))

private theorem run_cons (z : Letter) (w : Word) (q : Quotient T.setoid) :
    T.run h hc (z :: w) q = T.run h hc w (T.act z q) := by
  rw [show z :: w = [z] ++ w from rfl, run_append, run_singleton]

/- Words act from the right, letters from the left, and these actions commute. -/
private theorem run_lact (y : Letter) (w : Word) (q : Quotient T.setoid) :
    T.run h hc w (T.lact y q) = T.lact y (T.run h hc w q) := by
  induction w generalizing q with
  | nil => rw [run_nil, run_nil]
  | cons z w ih => rw [run_cons, run_cons, T.act_lact h hc, ih]

/-- The class of the empty word. -/
private def base : Quotient T.setoid := Quotient.mk T.setoid ⟨[], T.small_subset T.nil_mem⟩

omit hc in
/- A letter acts in the same way on the class of the empty word from the left and from the
right. -/
private theorem act_base (z : Letter) : T.act z T.base = T.lact z T.base := by
  have h1 := T.mul_right_mem [] T.nil_mem z
  have h2 := T.mul_left_mem [] T.nil_mem z
  exact (T.act_mk z ⟨[], T.small_subset T.nil_mem⟩ h1).trans
    (T.lact_mk h z ⟨[], T.small_subset T.nil_mem⟩ h2).symm

/- A word that fixes the class of the empty word fixes every class in its orbit. -/
private theorem run_run_base {R : Word} (hR : T.run h hc R T.base = T.base) (w : Word) :
    T.run h hc R (T.run h hc w T.base) = T.run h hc w T.base := by
  induction w with
  | nil => rw [run_nil, hR]
  | cons z w ih => rw [run_cons, T.act_base h, T.run_lact h hc, T.run_lact h hc, ih]

/- A word all of whose prefixes have their canonical forms in `S` sends the class of the empty word
to the class of its canonical form. -/
private theorem run_base (w : Word) (hw : ∀ p, p <+: w → D.can (r - 1) p ∈ S) :
    T.run h hc w T.base = Quotient.mk T.setoid ⟨_, hw w (List.prefix_refl w)⟩ :=
  T.run_mk h hc w ⟨[], T.small_subset T.nil_mem⟩ hw

/- The orbit of the class of the empty word is everything. -/
private theorem exists_run_base (q : Quotient T.setoid) : ∃ w, q = T.run h hc w T.base := by
  induction q using Quotient.inductionOn with
  | _ A =>
    obtain ⟨A', hA', hE⟩ := T.small A.1 A.2
    refine ⟨A', ?_⟩
    rw [T.run_base h hc A' (T.prefix_mem A' hA')]
    refine (Quotient.sound (b := ⟨A', T.small_subset hA'⟩) hE).trans
      (congrArg (Quotient.mk T.setoid) (Subtype.ext ?_))
    exact (h.idempotent A' (T.subset (T.small_subset hA'))).symm

/- Relators of rank at most `r` act trivially. -/
private theorem run_relator {j : ℕ} (hj : 1 ≤ j) (hjr : j ≤ r) {a : Word} (ha : a ∈ D.Root j)
    (q : Quotient T.setoid) : T.run h hc (wpow a n) q = q := by
  obtain ⟨w, rfl⟩ := T.exists_run_base h hc q
  refine T.run_run_base h hc ?_ w
  obtain ⟨p, q, hpq, hp, hq, hturn⟩ := T.relator j hj hjr a ha
  have hq0 := hq q (List.suffix_refl q)
  have hcancel : ∀ q' s, q' ++ s = q →
      D.can (r - 1) (D.can (r - 1) (FreeGroup.invRev q) ++ q') =
        D.can (r - 1) (FreeGroup.invRev s) := by
    rintro q' s rfl
    rw [can_can_append h hc]
    refine can_congr h ?_
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_inv_rev]
    group
  rw [← hpq, run_append, T.run_base h hc p hp,
    show Quotient.mk T.setoid ⟨_, hp p (List.prefix_refl p)⟩ = Quotient.mk T.setoid ⟨_, hq0⟩ from
      Quotient.sound hturn,
    T.run_mk h hc q ⟨_, hq0⟩ fun q' ⟨s, hs⟩ => by
      rw [hcancel q' s hs]; exact hq s ⟨q', hs⟩]
  refine congrArg (Quotient.mk T.setoid)
    (Subtype.ext ((hcancel q [] (List.append_nil q)).trans ?_))
  rw [FreeGroup.invRev_empty]
  exact h.idempotent _ (T.subset (T.small_subset T.nil_mem))

/- The relators of ranks at most `r` lie in the kernel of the action. -/
private theorem N_le_ker : D.N n r ≤ (T.hom h hc).ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro g ⟨j, hj, hjr, a, ha, rfl⟩
  refine MonoidHom.mem_ker.mpr (MulOpposite.unop_injective (Equiv.ext fun q => ?_))
  exact T.run_relator h hc hj hjr ha q

/- **Words of `S` that are equal modulo the relators of ranks at most `r` are related by turns.**
This is the implication from 2 to 1 of Proposition 6.14 in the source. -/
theorem rel_of_equiv {A B : Word} (hA : A ∈ S) (hB : B ∈ S) (hAB : D.Equiv n r A B) : E A B := by
  obtain ⟨A', hA', hEA⟩ := T.small A hA
  obtain ⟨B', hB', hEB⟩ := T.small B hB
  have hA'S := T.small_subset hA'
  have hB'S := T.small_subset hB'
  have hval : ∀ (C : Word) (hC : C ∈ S₀),
      T.run h hc C T.base = Quotient.mk T.setoid ⟨C, T.small_subset hC⟩ := fun C hC => by
    rw [T.run_base h hc C (T.prefix_mem C hC)]
    exact congrArg (Quotient.mk T.setoid)
      (Subtype.ext (h.idempotent C (T.subset (T.small_subset hC))))
  have h1 : D.Equiv n r A' B' :=
    equiv_trans (equiv_symm (T.equiv A hA A' hA'S hEA)) (equiv_trans hAB (T.equiv B hB B' hB'S hEB))
  have h2 : T.hom h hc (FreeGroup.mk A') = T.hom h hc (FreeGroup.mk B') := by
    have := MonoidHom.mem_ker.mp (T.N_le_ker h hc h1)
    rwa [map_mul, map_inv, mul_inv_eq_one] at this
  have h3 : Quotient.mk T.setoid ⟨A', hA'S⟩ = Quotient.mk T.setoid ⟨B', hB'S⟩ := by
    rw [← hval A' hA', ← hval B' hB', run, run, h2]
  have h4 : E A' B' := Quotient.exact (s := T.setoid) h3
  exact T.trans _ hA _ hA'S _ hB hEA (T.trans _ hA'S _ hB'S _ hB h4 (T.symm _ hB _ hB'S hEB))

end TurnSystem

end MathlibExt.GroupTheory.FreeBurnside.Internal.Data
