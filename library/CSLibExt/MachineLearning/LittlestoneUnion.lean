/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.InfiniteLittlestoneTrees
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Log

/-!
# The Littlestone dimension of a union and of a finite class

For classes `H₁` and `H₂` of binary concepts, the Littlestone dimension of the union is at most
the sum of the two dimensions plus one (`littlestoneDimension_union_le`). A finite class `H` has
Littlestone dimension at most `Nat.log 2 H.ncard` (`littlestoneDimension_le_log_ncard`).

Both bounds come from trees. A Littlestone tree of depth `m + 1` splits at its root point `r`
into two trees of depth `m`, one for the concepts labelling `r` with each label; conversely two
such trees join into one. For the union, the class `H₂` is kept whole while `H₁` is split, by
induction on the depth that `H₁` may reach. For a finite class, the concepts labelling `r`
with `false` and those labelling it with `true` form disjoint subclasses, so, by induction on the
depth, a tree of depth `m` needs at least `2 ^ m` concepts.
-/

@[expose] public section

namespace Cslib.MachineLearning.Littlestone

open Cslib.MachineLearning.PACLearning

variable {X : Type*}

-- A tree shattered by a class is shattered by every larger class.
private theorem isLittlestoneTree_mono {H H' : ConceptClass X Bool} (hHH' : H ⊆ H') {d : ℕ∞}
    {x : {u : List Bool // (u.length : ℕ∞) < d} → X} (hx : IsLittlestoneTree H d x) :
    IsLittlestoneTree H' d x := fun y hy => by
  obtain ⟨h, hh, hval⟩ := hx y hy
  exact ⟨h, hHH' hh, hval⟩

-- A tree of depth `n` gives trees of every smaller depth.
private theorem hasLittlestoneTree_of_le {H : ConceptClass X Bool} {m n : ℕ} (hmn : m ≤ n)
    (h : HasLittlestoneTree H n) : HasLittlestoneTree H m := by
  obtain ⟨x, hx⟩ := h
  have hmn' : (m : ℕ∞) ≤ n := by exact_mod_cast hmn
  refine ⟨fun u => x ⟨u.1, lt_of_lt_of_le u.2 hmn'⟩, fun y hy => ?_⟩
  obtain ⟨h, hh, hval⟩ := hx y (le_trans hy hmn')
  exact ⟨h, hh, fun i => hval i⟩

-- A tree of depth zero exists exactly for a nonempty class.
private theorem hasLittlestoneTree_zero_iff {H : ConceptClass X Bool} :
    HasLittlestoneTree H ((0 : ℕ) : ℕ∞) ↔ H.Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨h, hh, -⟩ := hx [] (by simp)
    exact ⟨h, hh⟩
  · rintro ⟨h, hh⟩
    refine ⟨fun u => absurd u.2 (by simp), fun y hy => ⟨h, hh, fun i => ?_⟩⟩
    have : y.length = 0 := by exact_mod_cast nonpos_iff_eq_zero.mp (by simpa using hy)
    exact absurd i.isLt (by omega)

private theorem cons_length_lt {n : ℕ} (c : Bool) {u : List Bool} (hu : (u.length : ℕ∞) < n) :
    ((c :: u).length : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := by
  have : u.length < n := by exact_mod_cast hu
  simp only [List.length_cons]
  exact_mod_cast Nat.succ_lt_succ this

-- The subtree below the root on the side of the label `c` is shattered by the concepts that give
-- the root that label.
private theorem isLittlestoneTree_restrict {H : ConceptClass X Bool} {n : ℕ}
    {x : {u : List Bool // (u.length : ℕ∞) < ((n + 1 : ℕ) : ℕ∞)} → X}
    (hx : IsLittlestoneTree H ((n + 1 : ℕ) : ℕ∞) x) (c : Bool) :
    IsLittlestoneTree {h ∈ H | h (x ⟨[], by simp⟩) = c} n
      (fun u => x ⟨c :: u.1, cons_length_lt c u.2⟩) := by
  intro y hy
  have hy' : ((c :: y).length : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) := by
    have : y.length ≤ n := by exact_mod_cast hy
    simp only [List.length_cons]
    exact_mod_cast Nat.succ_le_succ this
  obtain ⟨h, hh, hval⟩ := hx (c :: y) hy'
  refine ⟨h, ⟨hh, ?_⟩, fun i => ?_⟩
  · exact hval ⟨0, by simp⟩
  · exact hval ⟨i.val + 1, by simp⟩

-- Two trees of depth `n`, for the concepts giving the point `r` each label, join into a tree of
-- depth `n + 1` with root `r`.
private theorem hasLittlestoneTree_succ_of_split {H : ConceptClass X Bool} {n : ℕ} (r : X)
    (hsplit : ∀ c : Bool, HasLittlestoneTree {h ∈ H | h r = c} n) :
    HasLittlestoneTree H ((n + 1 : ℕ) : ℕ∞) := by
  choose x hx using hsplit
  have hcons {c : Bool} {v : List Bool} (p : ((c :: v).length : ℕ∞) < ((n + 1 : ℕ) : ℕ∞)) :
      (v.length : ℕ∞) < n := by
    exact_mod_cast Nat.lt_of_succ_lt_succ (by exact_mod_cast p : v.length + 1 < n + 1)
  refine ⟨fun | ⟨[], _⟩ => r | ⟨c :: v, p⟩ => x c ⟨v, hcons p⟩, fun y hy => ?_⟩
  rcases y with _ | ⟨c, w⟩
  · obtain ⟨h, hh, -⟩ := hx false [] (by simp)
    exact ⟨h, hh.1, fun i => absurd i.isLt (by simp)⟩
  · obtain ⟨h, ⟨hh, hr⟩, hval⟩ := hx c w (by
      exact_mod_cast Nat.le_of_succ_le_succ (by exact_mod_cast hy : w.length + 1 ≤ n + 1))
    refine ⟨h, hh, fun i => ?_⟩
    rcases i with ⟨_ | j, hj⟩
    · exact hr
    · exact hval ⟨j, Nat.lt_of_succ_lt_succ hj⟩

-- If `H₁ ∪ H₂` has a tree of depth `a + b` and `H₁` has none of depth `a`, then `H₂` has a tree of
-- depth `b`. By induction on `a`: when `H₁` has no tree of depth `a + 1`, for some label `c` the
-- concepts of `H₁` giving the root the label `c` have no tree of depth `a`.
private theorem hasLittlestoneTree_of_union {H₂ : ConceptClass X Bool} {a b : ℕ} :
    ∀ {H₁ : ConceptClass X Bool}, HasLittlestoneTree (H₁ ∪ H₂) ((a + b : ℕ) : ℕ∞) →
      ¬HasLittlestoneTree H₁ a → HasLittlestoneTree H₂ b := by
  induction a with
  | zero =>
    intro H₁ h h₁
    rw [hasLittlestoneTree_zero_iff, Set.not_nonempty_iff_eq_empty] at h₁
    simpa [h₁] using h
  | succ a ih =>
    intro H₁ h h₁
    rw [Nat.add_right_comm] at h
    obtain ⟨x, hx⟩ := h
    obtain ⟨c, hc⟩ := not_forall.mp (mt (hasLittlestoneTree_succ_of_split (x ⟨[], by simp⟩)) h₁)
    refine ih ⟨_, isLittlestoneTree_mono ?_ (isLittlestoneTree_restrict hx c)⟩ hc
    exact fun g ⟨hg, hgc⟩ => hg.imp_left fun hg => ⟨hg, hgc⟩

private theorem littlestoneDimension_le_iff {H : ConceptClass X Bool} {n : ℕ} :
    littlestoneDimension H ≤ n ↔ ¬HasLittlestoneTree H ((n + 1 : ℕ) : ℕ∞) := by
  refine ⟨fun hle htree => ?_, fun hno => sSup_le ?_⟩
  · have h : ((n + 1 : ℕ) : ℕ∞) ≤ littlestoneDimension H := le_sSup ⟨_, rfl, htree⟩
    exact Nat.not_succ_le_self n (by exact_mod_cast h.trans hle)
  · rintro _ ⟨m, rfl, hm⟩
    by_contra hlt
    exact hno (hasLittlestoneTree_of_le (by exact_mod_cast not_le.mp hlt) hm)

/-- **The Littlestone dimension of a union.** Let $H_1$ and $H_2$ be classes of concepts
$h : X \to \{\mathrm{false}, \mathrm{true}\}$, and let $\mathrm{Ldim}(H)$ be the Littlestone
dimension of a class $H$ in $\mathbb{N} \cup \{\infty\}$: the supremum of the depths $d \in
\mathbb{N}$ of complete binary trees whose nodes are labelled by points of $X$ and whose every
root-to-leaf path is realized by a concept of $H$, that is, a concept giving the point of each node
of the path the label of the branch the path takes there; the supremum of the empty set is $0$.
Then
$$\mathrm{Ldim}(H_1 \cup H_2) \le \mathrm{Ldim}(H_1) + \mathrm{Ldim}(H_2) + 1.$$

Source: derived here. -/
theorem littlestoneDimension_union_le (H₁ H₂ : ConceptClass X Bool) :
    littlestoneDimension (H₁ ∪ H₂) ≤ littlestoneDimension H₁ + littlestoneDimension H₂ + 1 := by
  by_cases h₁ : littlestoneDimension H₁ = ⊤
  · simp [h₁]
  by_cases h₂ : littlestoneDimension H₂ = ⊤
  · simp [h₂]
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp h₁
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp h₂
  rw [← ha, ← hb, show (a : ℕ∞) + b + 1 = ((a + b + 1 : ℕ) : ℕ∞) by push_cast; ring,
    littlestoneDimension_le_iff, show a + b + 1 + 1 = a + 1 + (b + 1) by omega]
  exact fun h => littlestoneDimension_le_iff.mp hb.ge
    (hasLittlestoneTree_of_union h (littlestoneDimension_le_iff.mp ha.ge))

-- A tree of depth `n` for a finite class needs `2 ^ n` distinct concepts.
private theorem two_pow_le_ncard {H : ConceptClass X Bool} (hH : H.Finite) {n : ℕ}
    (h : HasLittlestoneTree H n) : 2 ^ n ≤ H.ncard := by
  induction n generalizing H with
  | zero =>
    obtain ⟨g, hg⟩ := hasLittlestoneTree_zero_iff.mp h
    exact (Set.ncard_pos hH).mpr ⟨g, hg⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := h
    have hc (c : Bool) := ih (hH.subset (Set.sep_subset _ _)) ⟨_, isLittlestoneTree_restrict hx c⟩
    have hsum : {h ∈ H | h (x ⟨[], by simp⟩) = true}.ncard +
        {h ∈ H | h (x ⟨[], by simp⟩) = false}.ncard = H.ncard := by
      rw [← Set.ncard_inter_add_ncard_sdiff_eq_ncard H {h | h (x ⟨[], by simp⟩) = true} hH]
      congr 2
      ext g
      simp
    rw [pow_succ, mul_two, ← hsum]
    exact add_le_add (hc true) (hc false)

/-- **The Littlestone dimension of a finite class.** Let $H$ be a finite class of concepts
$h : X \to \{\mathrm{false}, \mathrm{true}\}$ with $|H|$ elements, and let $\mathrm{Ldim}(H)$ be its
Littlestone dimension: the supremum, in $\mathbb{N} \cup \{\infty\}$, of the depths $d \in
\mathbb{N}$ of complete binary trees whose nodes are labelled by points of $X$ and whose every
root-to-leaf path is realized by a concept of $H$, that is, a concept giving the point of each node
of the path the label of the branch the path takes there; the supremum of the empty set is $0$.
Then $\mathrm{Ldim}(H) \le \lfloor \log_2 |H| \rfloor$, where $\lfloor \log_2 0 \rfloor = 0$. For a
nonempty class this says $2^{\mathrm{Ldim}(H)} \le |H|$.

Source: derived here. -/
theorem littlestoneDimension_le_log_ncard {H : ConceptClass X Bool} (hH : H.Finite) :
    littlestoneDimension H ≤ Nat.log 2 H.ncard := by
  refine sSup_le ?_
  rintro d ⟨n, rfl, hn⟩
  exact_mod_cast Nat.le_log_of_pow_le one_lt_two (two_pow_le_ncard hH hn)

end Cslib.MachineLearning.Littlestone
