/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.MulticlassLittlestone
public import CSLibExt.MachineLearning.PACLearning.Natarajan
public import Cslib.MachineLearning.PACLearning.VCDimension
public import Mathlib.Data.Nat.Log

/-!
# Natarajan, VC and Littlestone dimensions

How do the combinatorial dimensions of a class of functions compare with the number of mistakes an
online learner must make? For a class $C$ of functions $X \to Y$, the Natarajan dimension is at
most the multiclass Littlestone dimension, $\mathrm{Ndim}(C) \le \mathrm{Ldim}(C)$. For classes of
binary classifiers, with labels false and true, shattering is N-shattering, so
$\mathrm{VCdim}(C) \le \mathrm{Ldim}(C) = \mathrm{opt}(C)$, the optimal mistake bound. Infinite
Natarajan or VC dimension forces infinite Littlestone dimension. On a finite domain $X$,
$\mathrm{Ldim}(C) \le |X|$ for every label set $Y$.

* `hasMistakeTree_of_nShatters`: a class that N-shatters a finite set $s$ realizes a mistake tree
  of depth $|s|$.
* `card_le_multiclassLittlestoneDimension_of_nShatters`: every N-shattered finite set has at most
  $\mathrm{Ldim}(C)$ points.
* `nDimLE_of_multiclassLittlestoneDimension_le`: $\mathrm{Ldim}(C) \le d$ gives Natarajan dimension
  at most $d$.
* `multiclassLittlestoneDimension_eq_top_of_forall_not_nDimLE`: infinite Natarajan dimension forces
  $\mathrm{Ldim}(C) = \infty$.
* `nShatters_iff_setShatters`: for binary classifiers, N-shattering a finite set is shattering it.
* `card_le_multiclassLittlestoneDimension_of_setShatters`: for binary classifiers, every shattered
  finite set has at most $\mathrm{Ldim}(C)$ points.
* `multiclassLittlestoneDimension_eq_top_of_not_hasFiniteVCDim`: for binary classifiers, infinite VC
  dimension forces $\mathrm{Ldim}(C) = \infty$.
* `vcDim_le_multiclassLittlestoneDimension`, `vcDim_le_optimalMistakeBound`: for binary
  classifiers, $\mathrm{VCdim}(C) \le \mathrm{Ldim}(C)$ and $\mathrm{VCdim}(C) \le \mathrm{opt}(C)$.
* `multiclassLittlestoneDimension_le_card`: on a finite domain $X$, $\mathrm{Ldim}(C) \le |X|$ for
  every label set.
* `multiclassLittlestoneDimension_univ`: on a finite domain $X$, the class of all functions
  $X \to Y$ has $\mathrm{Ldim} = |X|$ when $Y$ has two distinct labels.
* `card_lt_log_card_fun`: for $|X| \ge 2$ and $|Y| \ge 3$, $|X|$ is below the halving bound
  $\lfloor \log_2 |Y|^{|X|} \rfloor$ of the class of all functions $X \to Y$.

**Reading.** A set $\{w_1, \dots, w_d\}$ N-shattered with the witness functions $f_0, f_1$ gives
the mistake tree of depth $d$ that queries $w_j$ at depth $j - 1$ with the labels $f_0(w_j)$ and
$f_1(w_j)$. For binary classifiers the witnesses can be the constants false and true, and the VC
dimension, which is the supremum in the natural numbers of the sizes of the shattered finite sets
and $0$ when these sizes are unbounded, is bounded through these sets.

## References

* A. Daniely, S. Sabato, S. Ben-David and S. Shalev-Shwartz, *Multiclass Learnability and the ERM
  Principle*, Journal of Machine Learning Research (2015).
* N. Littlestone, *Learning Quickly When Irrelevant Attributes Abound: A New Linear-Threshold
  Algorithm*, Machine Learning 2(4) (1988), Theorem 4.
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*,
  Cambridge University Press (2014), Theorem 21.9.
-/

@[expose] public section

namespace Cslib.MachineLearning.Littlestone

open PACLearning

variable {X Y : Type*}

-- A class realizing every pattern of two labelings that differ on a finite set realizes a mistake
-- tree whose depth is the size of the set.
private theorem hasMistakeTree_of_nShatters_aux (f₀ f₁ : X → Y) :
    ∀ (s : Finset X) (C : ConceptClass X Y), (∀ x ∈ s, f₀ x ≠ f₁ x) →
      (∀ t : Finset X, t ⊆ s → ∃ h ∈ C, (∀ x ∈ t, h x = f₁ x) ∧ ∀ x ∈ s, x ∉ t → h x = f₀ x) →
        HasMistakeTree C s.card := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro C _ hC
    obtain ⟨h, hh, -⟩ := hC ∅ (Finset.empty_subset _)
    exact hasMistakeTree_zero_iff.2 ⟨h, hh⟩
  | insert a s ha ih =>
    intro C hne hC
    rw [Finset.card_insert_of_notMem ha]
    refine hasMistakeTree_succ_iff.2 ⟨a, f₀ a, f₁ a, hne a (Finset.mem_insert_self a s), ?_, ?_⟩
    · refine ih _ (fun x hx => hne x (Finset.mem_insert_of_mem hx)) fun t ht => ?_
      obtain ⟨h, hh, h1, h0⟩ := hC t (ht.trans (Finset.subset_insert a s))
      exact ⟨h, ⟨hh, h0 a (Finset.mem_insert_self a s) fun hat => ha (ht hat)⟩, h1,
        fun x hx hxt => h0 x (Finset.mem_insert_of_mem hx) hxt⟩
    · refine ih _ (fun x hx => hne x (Finset.mem_insert_of_mem hx)) fun t ht => ?_
      obtain ⟨h, hh, h1, h0⟩ := hC (insert a t) (Finset.insert_subset_insert a ht)
      refine ⟨h, ⟨hh, h1 a (Finset.mem_insert_self a t)⟩, fun x hx => h1 x
        (Finset.mem_insert_of_mem hx), fun x hx hxt => h0 x (Finset.mem_insert_of_mem hx) ?_⟩
      rw [Finset.mem_insert]
      rintro (rfl | h')
      · exact ha hx
      · exact hxt h'

/-- **A class that N-shatters a finite set realizes a mistake tree whose depth is the size of the
set.**

Source: in substance, A. Daniely, S. Sabato, S. Ben-David and S. Shalev-Shwartz, *Multiclass
Learnability and the ERM Principle*, Journal of Machine Learning Research (2015). -/
theorem hasMistakeTree_of_nShatters {C : ConceptClass X Y} {s : Finset X} (hs : NShatters C s) :
    HasMistakeTree C s.card := by
  obtain ⟨f₀, f₁, hne, hC⟩ := hs
  exact hasMistakeTree_of_nShatters_aux f₀ f₁ s C hne hC

/-- **The size of every finite set N-shattered by a class is at most its multiclass Littlestone
dimension.**

Source: in substance, A. Daniely, S. Sabato, S. Ben-David and S. Shalev-Shwartz, *Multiclass
Learnability and the ERM Principle*, Journal of Machine Learning Research (2015). -/
theorem card_le_multiclassLittlestoneDimension_of_nShatters {C : ConceptClass X Y}
    {s : Finset X} (hs : NShatters C s) : (s.card : ℕ∞) ≤ multiclassLittlestoneDimension C :=
  le_multiclassLittlestoneDimension (hasMistakeTree_of_nShatters hs)

/-- **If the multiclass Littlestone dimension of a class is at most $d$, its Natarajan dimension is
at most $d$:** no set of $d + 1$ points is N-shattered.

Source: in substance, A. Daniely, S. Sabato, S. Ben-David and S. Shalev-Shwartz, *Multiclass
Learnability and the ERM Principle*, Journal of Machine Learning Research (2015). -/
theorem nDimLE_of_multiclassLittlestoneDimension_le {C : ConceptClass X Y} {d : ℕ}
    (h : multiclassLittlestoneDimension C ≤ d) : NDimLE C d := fun s hs hsh => by
  have := (card_le_multiclassLittlestoneDimension_of_nShatters hsh).trans h
  rw [hs] at this
  norm_cast at this
  omega

/-- **If a class N-shatters sets of every size, its multiclass Littlestone dimension is infinite.**

Source: in substance, A. Daniely, S. Sabato, S. Ben-David and S. Shalev-Shwartz, *Multiclass
Learnability and the ERM Principle*, Journal of Machine Learning Research (2015). -/
theorem multiclassLittlestoneDimension_eq_top_of_forall_not_nDimLE {C : ConceptClass X Y}
    (h : ∀ d, ¬ NDimLE C d) : multiclassLittlestoneDimension C = ⊤ := by
  by_contra hne
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 hne
  have hN' := h N
  simp only [NDimLE, not_forall, not_not] at hN'
  obtain ⟨s, hs, hsh⟩ := hN'
  have := card_le_multiclassLittlestoneDimension_of_nShatters hsh
  rw [← hN, hs] at this
  norm_cast at this
  omega

-- Two Boolean values different from a third one are equal.
private theorem bool_eq_of_ne_of_ne {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- **For binary classifiers, a class N-shatters a finite set $W$ exactly when it shatters $W$:**
every subset of $W$ is cut out of $W$ by the points labelled true by some function of the class.

Source: derived here. -/
theorem nShatters_iff_setShatters {C : ConceptClass X Bool} {W : Finset X} :
    NShatters C W ↔ SetShatters C ↑W := by
  classical
  constructor
  · rintro ⟨f₀, f₁, hne, hC⟩ W' hW'
    -- the points where the labelling of `f₁` is the indicator of `W'`
    obtain ⟨c, hc, h₁, h₀⟩ := hC (W.filter fun x => f₁ x = decide (x ∈ W'))
      (Finset.filter_subset _ _)
    have hval : ∀ x ∈ W, c x = decide (x ∈ W') := by
      intro x hx
      by_cases ht : f₁ x = decide (x ∈ W')
      · rw [h₁ x (Finset.mem_filter.2 ⟨hx, ht⟩), ht]
      · rw [h₀ x hx fun h => ht (Finset.mem_filter.1 h).2]
        exact bool_eq_of_ne_of_ne (hne x hx) (Ne.symm ht)
    refine ⟨c, hc, Set.ext fun x => ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe]
    constructor
    · rintro ⟨hcx, hx⟩
      rw [hval x hx] at hcx
      exact of_decide_eq_true hcx
    · intro hx
      have hxW : x ∈ W := hW' hx
      exact ⟨by rw [hval x hxW]; exact decide_eq_true hx, hxW⟩
  · intro hW
    refine ⟨fun _ => false, fun _ => true, fun _ _ => Bool.false_ne_true, fun t ht => ?_⟩
    obtain ⟨c, hc, hcW⟩ := hW ↑t (Finset.coe_subset.2 ht)
    refine ⟨c, hc, fun x hx => ?_, fun x hx hxt => ?_⟩
    · have : x ∈ c ⁻¹' {true} ∩ ↑W := by rw [hcW]; exact hx
      exact this.1
    · rw [Bool.eq_false_iff]
      intro hcx
      have : x ∈ c ⁻¹' {true} ∩ ↑W := ⟨hcx, hx⟩
      rw [hcW] at this
      exact hxt this

/-- **For binary classifiers, the size of every finite set shattered by a class is at most its
multiclass Littlestone dimension, with the labels false and true.**

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014), Theorem 21.9. -/
theorem card_le_multiclassLittlestoneDimension_of_setShatters {C : ConceptClass X Bool}
    {W : Finset X} (hW : SetShatters C ↑W) : (W.card : ℕ∞) ≤ multiclassLittlestoneDimension C :=
  card_le_multiclassLittlestoneDimension_of_nShatters (nShatters_iff_setShatters.2 hW)

/-- **For binary classifiers, if a class has no finite VC dimension, its multiclass Littlestone
dimension is infinite.**

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014), Theorem 21.9. -/
theorem multiclassLittlestoneDimension_eq_top_of_not_hasFiniteVCDim {C : ConceptClass X Bool}
    (h : ¬ HasFiniteVCDim C) : multiclassLittlestoneDimension C = ⊤ := by
  by_contra hne
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 hne
  apply h
  refine hasFiniteVCDim_iff.2 ⟨N, fun W hW => ?_⟩
  have := card_le_multiclassLittlestoneDimension_of_setShatters hW
  rw [← hN] at this
  exact_mod_cast this

/-- **For binary classifiers, the VC dimension of a class is at most its multiclass Littlestone
dimension, with the labels false and true.** The VC dimension is the supremum in the natural
numbers of the sizes of the shattered finite sets, $0$ when these sizes are unbounded.

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014), Theorem 21.9. -/
theorem vcDim_le_multiclassLittlestoneDimension (C : ConceptClass X Bool) :
    (vcDim C : ℕ∞) ≤ multiclassLittlestoneDimension C := by
  by_cases hb : HasFiniteVCDim C
  · rcases Set.eq_empty_or_nonempty
      {n : ℕ | ∃ W : Finset X, W.card = n ∧ SetShatters C ↑W} with he | hne
    · simp [vcDim, he]
    · obtain ⟨W, hW, hsh⟩ := Nat.sSup_mem hne hb
      rw [vcDim, ← hW]
      exact card_le_multiclassLittlestoneDimension_of_setShatters hsh
  · rw [multiclassLittlestoneDimension_eq_top_of_not_hasFiniteVCDim hb]
    exact le_top

/-- **For binary classifiers, the VC dimension of a class is at most its optimal mistake bound,**
the infimum over deterministic online learners of the supremum, over the sequences realized by the
class, of the number of mistakes.

Source: in substance, N. Littlestone, *Learning Quickly When Irrelevant Attributes Abound: A New
Linear-Threshold Algorithm*, Machine Learning 2(4) (1988), Theorem 4; S. Shalev-Shwartz and
S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University
Press (2014), Theorem 21.9. -/
theorem vcDim_le_optimalMistakeBound (C : ConceptClass X Bool) :
    (vcDim C : ℕ∞) ≤ optimalMistakeBound C := by
  rw [optimalMistakeBound_eq]
  exact vcDim_le_multiclassLittlestoneDimension C

-- The points at which two functions of the class differ.
private noncomputable def splitPoints [Fintype X] (C : ConceptClass X Y) : Finset X := by
  classical
  exact Finset.univ.filter fun x => ∃ c ∈ C, ∃ c' ∈ C, c x ≠ c' x

-- The depth of a mistake tree is at most the number of points at which the class splits.
private theorem le_card_splitPoints [Fintype X] : ∀ (n : ℕ) (C : ConceptClass X Y),
    HasMistakeTree C n → n ≤ (splitPoints C).card
  | 0, _, _ => Nat.zero_le _
  | n + 1, C, h => by
    classical
    obtain ⟨r, y₀, y₁, hne, h₀, h₁⟩ := hasMistakeTree_succ_iff.1 h
    have ih := le_card_splitPoints n _ h₀
    obtain ⟨c₀, hc₀, hr₀⟩ := hasMistakeTree_zero_iff.1 (h₀.of_le (Nat.zero_le n))
    obtain ⟨c₁, hc₁, hr₁⟩ := hasMistakeTree_zero_iff.1 (h₁.of_le (Nat.zero_le n))
    have hr : r ∈ splitPoints C := by
      simp only [splitPoints, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨c₀, hc₀, c₁, hc₁, by rw [hr₀, hr₁]; exact hne⟩
    have hsub : splitPoints {c ∈ C | c r = y₀} ⊆ (splitPoints C).erase r := by
      intro x hx
      simp only [splitPoints, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨c, hc, c', hc', hcc'⟩ := hx
      refine Finset.mem_erase.2 ⟨?_, ?_⟩
      · rintro rfl
        exact hcc' (hc.2.trans hc'.2.symm)
      · simp only [splitPoints, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨c, hc.1, c', hc'.1, hcc'⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hr] at this
    have hpos := Finset.card_pos.2 ⟨r, hr⟩
    omega

/-- **On a finite domain $X$, every class of functions $X \to Y$ has multiclass Littlestone
dimension at most $|X|$, for every label set $Y$.**

Source: derived here. -/
theorem multiclassLittlestoneDimension_le_card [Fintype X] (C : ConceptClass X Y) :
    multiclassLittlestoneDimension C ≤ Fintype.card X :=
  iSup₂_le fun n hn => by
    have := (le_card_splitPoints n C hn).trans (Finset.card_le_univ _)
    exact_mod_cast this

/-- **On a finite domain $X$, the class of all functions $X \to Y$ has multiclass Littlestone
dimension $|X|$ when $Y$ has two distinct labels.**

Source: derived here. -/
theorem multiclassLittlestoneDimension_univ [Fintype X] {y₀ y₁ : Y} (hy : y₀ ≠ y₁) :
    multiclassLittlestoneDimension (Set.univ : ConceptClass X Y) = Fintype.card X := by
  classical
  refine le_antisymm (multiclassLittlestoneDimension_le_card _) ?_
  have hs : NShatters (Set.univ : ConceptClass X Y) Finset.univ :=
    ⟨fun _ => y₀, fun _ => y₁, fun _ _ => hy, fun t _ =>
      ⟨fun x => if x ∈ t then y₁ else y₀, Set.mem_univ _, fun x hx => ite_eq_left hx,
        fun x _ hx => ite_eq_right hx⟩⟩
  exact card_le_multiclassLittlestoneDimension_of_nShatters hs

/-- **For finite sets $X$ and $Y$ with $|X| \ge 2$ and $|Y| \ge 3$, the domain size $|X|$ is smaller
than $\lfloor \log_2 |Y|^{|X|} \rfloor$, the halving bound of the class of all functions
$X \to Y$.**

Source: derived here. -/
theorem card_lt_log_card_fun [Fintype X] [Fintype Y] [DecidableEq X] (hX : 2 ≤ Fintype.card X)
    (hY : 3 ≤ Fintype.card Y) : Fintype.card X < Nat.log 2 (Fintype.card (X → Y)) := by
  rw [Fintype.card_fun]
  have key : ∀ n, 2 ≤ n → 2 ^ (n + 1) ≤ 3 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n _ ih => rw [pow_succ, pow_succ 3]; omega
  have h := (key _ hX).trans (Nat.pow_le_pow_left hY _)
  exact Nat.lt_of_succ_le (Nat.le_log_of_pow_le (by norm_num) h)


end Cslib.MachineLearning.Littlestone
