/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.NoncrossingPartition.Small
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.Order.IncidenceAlgebra.MoebiusInversion

/-!
# The Möbius number of the noncrossing partition lattice

For at least two points, join the blocks of the first and last points. The sum of
`μ(⊥, P)` over partitions `P` sent to the top is zero by Möbius inversion. Apart from
the top itself, these partitions are the cuts into two nonempty consecutive intervals.
Refining a cut amounts to choosing a noncrossing partition on each side independently,
giving the signed Catalan recurrence.
-/

open Finset IncidenceAlgebra

namespace NoncrossingPartition

noncomputable section

attribute [local instance] Fintype.toLocallyFiniteOrder

variable {m n : ℕ}

private lemma refines {P Q : NoncrossingPartition n} :
    P ≤ Q ↔ ∀ a b, P.block a = P.block b → Q.block a = Q.block b := by
  constructor
  · intro h a b hab
    obtain ⟨B, hB, hsub⟩ := h (P.block_mem_parts a)
    exact (Q.val.part_eq_of_mem hB (hsub (P.mem_block_self a))).trans
      (Q.val.part_eq_of_mem hB (hsub (hab.symm ▸ P.mem_block_self b))).symm
  · intro h B hB
    obtain ⟨a, ha⟩ := P.val.nonempty_of_mem_parts hB
    refine ⟨Q.block a, Q.block_mem_parts a, fun b hb => ?_⟩
    apply (Q.val.part_eq_iff_mem (Q.block_mem_parts a)).mp
    exact h b a ((P.val.part_eq_of_mem hB hb).trans (P.val.part_eq_of_mem hB ha).symm)

private lemma same {P Q : NoncrossingPartition n}
    (h : ∀ a b, P.block a = P.block b ↔ Q.block a = Q.block b) : P = Q :=
  le_antisymm (refines.mpr fun a b => (h a b).mp) (refines.mpr fun a b => (h a b).mpr)

private lemma constant_iff {P : NoncrossingPartition n} (x : Fin n) :
    P = ⊤ ↔ ∀ a, P.block a = P.block x := by
  constructor
  · rintro rfl a
    simp [show (⊤ : NoncrossingPartition n) = indiscrete n from rfl]
  · intro h
    exact top_le_iff.mp (refines.mpr fun a b _ => (h a).trans (h b).symm)

private abbrev planar {α : Type} (f : Fin n → α) : Prop :=
  ∀ ⦃a b c d⦄, a < b → b < c → c < d → f a = f c → f b = f d → f a = f b

private lemma planar_block (P : NoncrossingPartition n) : planar P.block :=
  fun a b c d hab hbc hcd hac hbd => by
    by_contra h
    exact P.property ⟨a, b, c, d, hab, hbc, hcd, hac, hbd, h⟩

open Classical in
private lemma colour_eq {α : Type} (f : Fin n → α) (a b : Fin n) :
    (Finpartition.ofSetoid (Setoid.ker f)).part a =
      (Finpartition.ofSetoid (Setoid.ker f)).part b ↔ f a = f b := by
  rw [eq_comm, Finpartition.part_eq_iff_mem _ (part_mem_parts _ _),
    Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def]

open Classical in
private def colour {α : Type} (f : Fin n → α) (hf : planar f) : NoncrossingPartition n :=
  ⟨Finpartition.ofSetoid (Setoid.ker f), by
    rintro ⟨a, b, c, d, hab, hbc, hcd, hac, hbd, hne⟩
    exact hne ((colour_eq f a b).mpr (hf hab hbc hcd ((colour_eq f a c).mp hac)
      ((colour_eq f b d).mp hbd)))⟩

private lemma colour_block {α : Type} (f : Fin n → α) (hf : planar f) (a b : Fin n) :
    (colour f hf).block a = (colour f hf).block b ↔ f a = f b :=
  colour_eq f a b

-- The cut after the first k points. The definition also allows an empty side.
private def cut (n k : ℕ) : NoncrossingPartition n :=
  colour (fun x => x.val < k) (by
    intro a b c d hab hbc hcd hac hbd
    simp only [eq_iff_iff] at hac hbd ⊢
    omega)

private lemma cut_block (k : ℕ) (a b : Fin n) :
    (cut n k).block a = (cut n k).block b ↔ (a.val < k ↔ b.val < k) := by
  rw [cut, colour_block, eq_iff_iff]

-- Restricting and concatenating identify the principal ideal below a cut with a product.
private def restrictTo (P : NoncrossingPartition n) (e : Fin m → Fin n) (he : StrictMono e) :
    NoncrossingPartition m :=
  colour (P.block ∘ e) fun _ _ _ _ h₁ h₂ h₃ => planar_block P (he h₁) (he h₂) (he h₃)

private abbrev Pair (m n : ℕ) := NoncrossingPartition m × NoncrossingPartition n

private def sides (P : NoncrossingPartition (m + n)) : Pair m n :=
  (restrictTo P (Fin.castAdd n) (fun _ _ h => h),
    restrictTo P (Fin.natAdd m) (fun _ _ h => (Fin.natAdd_lt_natAdd_iff m).mpr h))

private def paste (p : Pair m n) : NoncrossingPartition (m + n) :=
  colour (Fin.append (fun a => Sum.inl (p.1.block a)) (fun b => Sum.inr (p.2.block b))) (by
    intro a b c d
    have hr (i : Fin n) (j : Fin m) : ¬ Fin.natAdd m i < Fin.castAdd n j := by
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]
      omega
    cases a using Fin.addCases <;> cases b using Fin.addCases <;>
      cases c using Fin.addCases <;> cases d using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, hr, Fin.natAdd_lt_natAdd_iff, false_implies, implies_true]
    · exact fun h₁ h₂ h₃ => planar_block p.1 h₁ h₂ h₃
    · exact fun h₁ h₂ h₃ => planar_block p.2 h₁ h₂ h₃)

private lemma paste_le {p : Pair m n} {P : NoncrossingPartition (m + n)} :
    paste p ≤ P ↔ p ≤ sides P := by
  rw [refines, Prod.le_def, refines, refines]
  simp only [paste, sides, restrictTo, colour_block, Function.comp_apply]
  constructor
  · intro h
    constructor
    · intro a b hab
      exact h (Fin.castAdd n a) (Fin.castAdd n b) (by simp [hab])
    · intro a b hab
      exact h (Fin.natAdd m a) (Fin.natAdd m b) (by simp [hab])
  · rintro ⟨h, h'⟩ a b
    cases a using Fin.addCases <;> cases b using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, false_implies]
    · exact h _ _
    · exact h' _ _

private lemma sides_paste (p : Pair m n) : sides (paste p) = p := by
  apply Prod.ext <;> apply same <;> intro a b <;>
    simp [sides, restrictTo, paste, colour_block]

private lemma paste_top (m n : ℕ) : paste (⊤ : Pair m n) = cut (m + n) m := by
  apply same
  intro a b
  cases a using Fin.addCases <;> cases b using Fin.addCases <;>
    simp [paste, colour_block, cut_block, show (⊤ : NoncrossingPartition m) =
      indiscrete m from rfl, show (⊤ : NoncrossingPartition n) = indiscrete n from rfl]

private lemma paste_sides {P : NoncrossingPartition (m + n)} (hp : P ≤ cut (m + n) m) :
    paste (sides P) = P := by
  apply le_antisymm (paste_le.mpr le_rfl)
  apply refines.mpr
  intro a b h
  have hcut := (cut_block m a b).mp (refines.mp hp a b h)
  cases a using Fin.addCases <;> cases b using Fin.addCases <;>
    simp [paste, sides, restrictTo, colour_block, h] at hcut ⊢

-- Transport the defining sums of the Möbius function along `paste`, then invert on the product.
open Classical in
private lemma mu_cut (m n : ℕ) :
    mu ℤ ⊥ (cut (m + n) m) =
      mu ℤ (⊥ : NoncrossingPartition m) ⊤ * mu ℤ (⊥ : NoncrossingPartition n) ⊤ := by
  have emb (x y : Pair m n) : paste x ≤ paste y ↔ x ≤ y := by
    rw [paste_le, sides_paste]
  have inj : Function.Injective (paste (m := m) (n := n)) :=
    Function.LeftInverse.injective sides_paste
  have bot : paste (⊥ : Pair m n) = ⊥ := bot_unique (paste_le.mpr bot_le)
  have key (x : Pair m n) : (if ⊥ = x then (1 : ℤ) else 0) =
      ∑ y ∈ Iic x, mu ℤ ⊥ (paste y) := by
    have he : ⊥ = x ↔ ⊥ = paste x := by rw [← inj.eq_iff (a := ⊥) (b := x), bot]
    simp only [he]
    rw [← sum_Icc_mu_right, Icc_bot]
    symm
    refine sum_bij (fun y _ => paste y) (fun y hy => mem_Iic.mpr ((emb y x).mpr
      (mem_Iic.mp hy))) (fun _ _ _ _ h => inj h) ?_ (fun _ _ => rfl)
    intro P hP
    have hx := mem_Iic.mp hP
    have hc := hx.trans ((emb x ⊤).mpr le_top)
    rw [paste_top] at hc
    exact ⟨sides P, mem_Iic.mpr ((emb _ _).mp (by rw [paste_sides hc]; exact hx)),
      paste_sides hc⟩
  have h := moebius_inversion_bot (fun y : Pair m n => mu ℤ ⊥ (paste y)) _ key ⊤
  rw [paste_top] at h
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_Iic, bot_le, ite_true] at h
  exact h.trans (MathlibExt.Order.IncidenceAlgebra.MoebiusInversion.mu_prod_apply ⊥ ⊤ ⊥ ⊤)

section Endpoints

variable (P : NoncrossingPartition (n + 2))

private def outer (a : Fin (n + 2)) : Prop :=
  P.block a = P.block 0 ∨ P.block a = P.block (Fin.last (n + 1))

-- A block cannot surround a point of either endpoint block without containing it.
private lemma middle {a b c : Fin (n + 2)} (hab : a < b) (hbc : b < c)
    (hac : P.block a = P.block c) (hb : outer P b) : P.block a = P.block b := by
  rcases hb with h | h
  · rcases (Fin.zero_le a).eq_or_lt with rfl | ha
    · exact h.symm
    · exact (planar_block P ha hab hbc h.symm hac).symm.trans h.symm
  · rcases (Fin.le_last c).eq_or_lt with hc | hc
    · exact hac.trans ((congrArg P.block hc).trans h.symm)
    · exact planar_block P hab hbc hc hac h

private def endColour (a : Fin (n + 2)) : Finset (Fin (n + 2)) :=
  if P.block a = P.block (Fin.last (n + 1)) then P.block 0 else P.block a

private lemma endColour_eq (a b : Fin (n + 2)) :
    endColour P a = endColour P b ↔ P.block a = P.block b ∨ outer P a ∧ outer P b := by
  unfold endColour outer
  split <;> split <;> grind

private def closeEnds : NoncrossingPartition (n + 2) :=
  colour (endColour P) (by
    intro a b c d hab hbc hcd hac hbd
    rw [endColour_eq] at hac hbd ⊢
    rcases hac with hac | ⟨ha, hc⟩ <;> rcases hbd with hbd | ⟨hb, hd⟩
    · exact .inl (planar_block P hab hbc hcd hac hbd)
    · exact .inl (middle P hab hbc hac hb)
    · have h := middle P hbc hcd hbd hc
      exact .inr ⟨ha, by unfold outer at hc ⊢; rwa [h]⟩
    · exact .inr ⟨ha, hb⟩)

private lemma close_block (a b : Fin (n + 2)) :
    (closeEnds P).block a = (closeEnds P).block b ↔
      P.block a = P.block b ∨ outer P a ∧ outer P b := by
  rw [closeEnds, colour_block, endColour_eq]

private lemma close_le (Q : NoncrossingPartition (n + 2)) :
    closeEnds P ≤ Q ↔ P ≤ Q ∧ Q.block 0 = Q.block (Fin.last (n + 1)) := by
  rw [refines, refines]
  simp only [close_block]
  constructor
  · intro h
    exact ⟨fun a b e => h a b (.inl e), h _ _ (.inr ⟨.inl rfl, .inr rfl⟩)⟩
  · rintro ⟨h, he⟩ a b (hab | ⟨ha, hb⟩)
    · exact h a b hab
    · have key (x) (hx : outer P x) : Q.block x = Q.block 0 :=
        hx.elim (h x 0) fun e => (h x _ e).trans he.symm
      exact (key a ha).trans (key b hb).symm

private lemma close_top : closeEnds P = ⊤ ↔ ∀ a, outer P a := by
  rw [constant_iff 0]
  simp only [close_block, outer]
  grind

-- The last point of the first block determines the cut, including the top as the last cut.
private lemma eq_cut_of_close_top (h : closeEnds P = ⊤) :
    ∃ i : Fin (n + 2), cut (n + 2) (i.val + 1) = P := by
  have ho := (close_top P).mp h
  obtain ⟨i, hi, hmax⟩ := exists_max_image (P.block 0) id ⟨0, P.mem_block_self 0⟩
  have hi' : P.block i = P.block 0 := P.val.part_eq_of_mem (P.block_mem_parts 0) hi
  have key (a : Fin (n + 2)) : a.val < i.val + 1 ↔ P.block a = P.block 0 := by
    rw [Nat.lt_succ_iff, ← Fin.le_def]
    constructor
    · intro ha
      rcases ha.eq_or_lt with rfl | hai
      · exact hi'
      rcases (Fin.zero_le a).eq_or_lt with rfl | h0
      · rfl
      exact (middle P h0 hai hi'.symm (ho a)).symm
    · intro e
      exact hmax a ((P.val.part_eq_iff_mem (P.block_mem_parts 0)).mp e)
  refine ⟨i, same fun a b => ?_⟩
  rw [cut_block, key, key]
  have ha := ho a
  have hb := ho b
  unfold outer at ha hb
  grind

private lemma close_cut (i : Fin (n + 2)) : closeEnds (cut (n + 2) (i.val + 1)) = ⊤ := by
  rw [close_top]
  intro a
  simp only [outer, cut_block, Fin.val_zero, Fin.val_last]
  omega

private lemma cut_injective :
    Function.Injective (fun i : Fin (n + 2) => cut (n + 2) (i.val + 1)) := by
  intro i j h
  dsimp only at h
  have key (a : Fin (n + 2)) : a.val ≤ i.val ↔ a.val ≤ j.val := by
    have e := cut_block (i.val + 1) a 0
    rw [h] at e
    simpa [cut_block, Nat.lt_succ_iff] using e.symm
  exact le_antisymm ((key i).mp le_rfl) ((key j).mpr le_rfl)

end Endpoints

-- Sum first over the coarsenings that identify the endpoints. For each such coarsening
-- the sum over its refinements vanishes, since that coarsening cannot be discrete.
open Classical in
private lemma sum_close_top (n : ℕ) :
    ∑ P : NoncrossingPartition (n + 2) with closeEnds P = ⊤, mu ℤ ⊥ P = 0 := by
  let E := fun Q : NoncrossingPartition (n + 2) => Q.block 0 = Q.block (Fin.last (n + 1))
  rw [sum_filter]
  have weight (P : NoncrossingPartition (n + 2)) :
      (if closeEnds P = ⊤ then mu ℤ ⊥ P else 0) =
        ∑ Q ∈ Icc (closeEnds P) ⊤, mu ℤ ⊥ P * mu ℤ Q ⊤ := by
    rw [← mul_sum, sum_Icc_mu_left, mul_ite, mul_one, mul_zero]
  simp_rw [weight]
  rw [sum_comm' (t' := univ.filter E) (s' := fun Q => Icc ⊥ Q) (fun P Q => by
    simp only [mem_filter, mem_univ, mem_Icc, bot_le, le_top, true_and, and_true, close_le, E])]
  refine sum_eq_zero fun Q hQ => ?_
  have hne : ⊥ ≠ Q := by
    rintro rfl
    have he := (mem_filter.mp hQ).2
    change (discrete (n + 2)).block 0 = (discrete (n + 2)).block (Fin.last (n + 1)) at he
    rw [block_discrete, block_discrete, singleton_inj] at he
    have := congrArg Fin.val he
    simp at this
  rw [← sum_mul, sum_Icc_mu_right, ite_eq_right hne, zero_mul]

open Classical in
private lemma mu_bot_top_eq_neg_sum_cuts (n : ℕ) :
    mu ℤ (⊥ : NoncrossingPartition (n + 2)) ⊤ =
      -∑ i : Fin (n + 1), mu ℤ (⊥ : NoncrossingPartition (i.val + 1)) ⊤ *
        mu ℤ (⊥ : NoncrossingPartition (n - i.val + 1)) ⊤ := by
  have h : (∑ i : Fin (n + 2), mu ℤ ⊥ (cut (n + 2) (i.val + 1))) = 0 := by
    rw [← sum_close_top n]
    refine sum_bij (fun i _ => cut (n + 2) (i.val + 1)) (fun i _ => mem_filter.mpr
      ⟨mem_univ _, close_cut i⟩) (fun _ _ _ _ e => cut_injective e) ?_ (fun _ _ => rfl)
    intro P hP
    obtain ⟨i, hi⟩ := eq_cut_of_close_top P (mem_filter.mp hP).2
    exact ⟨i, mem_univ _, hi⟩
  have last : cut (n + 2) (n + 2) = ⊤ := by
    rw [constant_iff 0]
    intro a
    simp [cut_block]
  rw [Fin.sum_univ_castSucc, Fin.val_last, last] at h
  rw [eq_neg_of_add_eq_zero_right h]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have hi := mu_cut (i.val + 1) (n - i.val + 1)
  rw [show i.val + 1 + (n - i.val + 1) = n + 2 by omega] at hi
  exact hi

open Classical in
/-- **Möbius number of the noncrossing partition lattice.** For $n \ge 1$, order the noncrossing
partitions of $\{1,\ldots,n\}$ by refinement. Two distinct blocks may not contain $a,c$ and
$b,d$, respectively, with $a<b<c<d$. From the partition into singletons to the one-block
partition the Möbius function is $(-1)^{n-1} C_{n-1}$, where $C_k$ is the $k$-th Catalan
number, with $C_0=1$.

Source: G. Kreweras, *Sur les partitions non croisées d'un cycle*, Discrete Mathematics 1
(1972), 333–350; R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge
Studies in Advanced Mathematics 49, Cambridge University Press, 2012 (Chapter 3). -/
public theorem mu_bot_top (n : ℕ) (hn : 0 < n) :
    mu ℤ (⊥ : NoncrossingPartition n) ⊤ = (-1 : ℤ) ^ (n - 1) * catalan (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  simp only [Nat.succ_sub_one]
  induction k using Nat.caseStrongRecOn with
  | zero => rw [Subsingleton.elim (⊥ : NoncrossingPartition 1) ⊤, mu_self]; simp
  | ind k ih =>
    rw [mu_bot_top_eq_neg_sum_cuts, catalan_succ, Nat.cast_sum, pow_succ, mul_neg_one,
      neg_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [ih i.val (by omega), ih (k - i.val) (by omega), Nat.cast_mul, mul_mul_mul_comm,
      ← pow_add, Nat.add_sub_of_le (by omega)]

end

end NoncrossingPartition
