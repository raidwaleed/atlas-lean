/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.BooleanMistakeTrees
public import CSLibExt.MachineLearning.MulticlassLittlestone
public import CSLibExt.MachineLearning.OnlineClassification
public import CSLibExt.MachineLearning.ThresholdsLittlestone
import CSLibExt.MachineLearning.PACLearning.GraphDimension
import CSLibExt.MachineLearning.PACLearning.ShatteringLowerBound

/-!
# The Littlestone dimension is the optimal mistake bound

A deterministic online learner predicts the label of each new instance from the earlier labelled
examples (`OnlineClassification`). For a nonempty class `H` of hypotheses `h : X → Bool`, this file
compares the number of mistakes on the sequences that `H` realizes with the Littlestone dimension
`littlestoneDimension H : ℕ∞`: no learner has a smaller mistake bound, and the Standard Optimal
Algorithm has this one.

Both bounds are Littlestone's theorem for arbitrary label sets (`MulticlassLittlestone`), read for
the label set `Bool`. The mistake trees are the Littlestone trees of finite depth
(`BooleanMistakeTrees`): complete binary trees whose internal nodes carry instances. The dimension
is the largest depth of a mistake tree that `H` shatters, and `⊤` if `H` shatters mistake trees of
every depth.

## Main definitions

* `versionSpaceDimension V`: the Littlestone dimension of a version space `V`, which may be empty,
  with the value `-1` for the empty one.
* `standardOptimalAlgorithm H tie`: the Standard Optimal Algorithm for `H`, which predicts the label
  whose induced version space has the larger dimension and follows the rule `tie` on ties. For
  arbitrary label sets, `standardOptimal H` leaves the choice between such labels open.

## Main results

* `littlestoneDimension_optimalMistakeBound`: the theorem in full. Its clauses on `H` are also
  stated on their own: `exists_realizable_mistakes_eq`, `mistakes_standardOptimalAlgorithm_le`,
  `littlestoneDimension_eq_top_iff` and `iSup_card_setShatters_le_littlestoneDimension`.
* `optimalMistakeBound_bool`: the optimal mistake bound, the least worst-case number of mistakes, is
  the Littlestone dimension.
* `natCast_le_versionSpaceDimension_iff`: the dimension of a version space, empty or not, in terms
  of the depths of the mistake trees that it shatters.
* `mistakes_bool`, `isStandardOptimal_standardOptimalAlgorithm`: the number of mistakes and the
  Standard Optimal Algorithm are cases of the notions for arbitrary label sets.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*,
  Cambridge University Press, 2014 (author copy), Definitions 21.4–21.5, Lemmas 21.6–21.7,
  Corollary 21.8, §21.1.1 and Theorem 21.9.
* S. Ben-David, D. Pál and S. Shalev-Shwartz, *Agnostic online learning*, COLT 2009, Definition 8
  (including the empty-version-space convention) and §2.
-/

@[expose] public section

namespace Cslib.MachineLearning.Littlestone

open Cslib.MachineLearning.PACLearning CSLibExt.MachineLearning.ThresholdsLittlestone
open scoped unitInterval

variable {X : Type*} {H : ConceptClass X Bool}

/-! ### The Standard Optimal Algorithm -/

open scoped Classical in
/-- **Littlestone dimension of a version space.** For a class $V$ of hypotheses
$h : X \to \{0, 1\}$, possibly empty, the element $\mathrm{Ldim}(V)$ of
$\{-1, 0, 1, 2, \dots\} \cup \{\infty\}$ used to compare version spaces. If $V$ is nonempty it is
the Littlestone dimension of $V$, the largest depth of a mistake tree that $V$ shatters, or $\infty$
if these depths are unbounded. If $V$ is empty it is $-1$.

Source: S. Ben-David, D. Pál and S. Shalev-Shwartz, *Agnostic online learning*, COLT 2009,
Definition 8 (including the empty-version-space convention) and §2; formalized here. -/
noncomputable def versionSpaceDimension (V : ConceptClass X Bool) : WithTop ℤ :=
  if V = ∅ then ((-1 : ℤ) : WithTop ℤ) else ENat.map (Nat.cast : ℕ → ℤ) (littlestoneDimension V)

/-- **Dimension of a version space and depths of Littlestone trees.** Let $V$ be a class of
hypotheses $h : X \to \{0, 1\}$, possibly empty. Let $\mathrm{Ldim}(V)$, an element of
$\{-1, 0, 1, 2, \dots\} \cup \{\infty\}$, be the Littlestone dimension of $V$ if $V$ is nonempty,
and $-1$ if $V$ is empty. For every natural number $n$, the inequality $n \le \mathrm{Ldim}(V)$
holds if and only if $V$ has a Littlestone tree of depth $n$: a complete binary tree of depth $n$
whose internal nodes carry a point of $X$, such that for every path from the root, the empty one
included, some $h \in V$ gives the point of each node that the path leaves the direction, $0$ or
$1$, that the path takes there.

Labels and directions are Booleans, false standing for $0$ and true for $1$.

Source: derived here. -/
theorem natCast_le_versionSpaceDimension_iff {V : ConceptClass X Bool} {n : ℕ} :
    ((n : ℤ) : WithTop ℤ) ≤ versionSpaceDimension V ↔ HasLittlestoneTree V n := by
  rcases V.eq_empty_or_nonempty with rfl | hV
  · have h0 : ¬HasLittlestoneTree (∅ : ConceptClass X Bool) n := fun ⟨_, hx⟩ => by
      simpa using hx [] (by simp)
    simp only [versionSpaceDimension, ite_true, h0, iff_false, WithTop.coe_le_coe]
    omega
  · rw [versionSpaceDimension, ite_eq_right hV.ne_empty, ← natCast_le_littlestoneDimension_iff hV]
    cases littlestoneDimension V with
    | top => simp
    | coe d => simp

/-- **Standard Optimal Algorithm.** Let $H$ be a class of hypotheses $h : X \to \{0, 1\}$. After the
examples $S = ((x_1, y_1), \dots, (x_t, y_t))$ and on the instance $x$, each label $r$ induces the
version space $V_r$ of the $h \in H$ with $h(x_i) = y_i$ for $1 \le i \le t$ and $h(x) = r$. The
Standard Optimal Algorithm is the deterministic online learner that predicts the label $r$ whose
version space has the larger Littlestone dimension $\mathrm{Ldim}(V_r)$, where
$\mathrm{Ldim}(\emptyset) = -1$. If the two are equal, it predicts $\mathrm{tie}(S, x)$, for a rule
$\mathrm{tie}$ fixed in advance.

Labels are Booleans, false standing for $0$ and true for $1$.

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press, 2014 (author copy), Definitions 21.4–21.5, Lemmas
21.6–21.7, Corollary 21.8, §21.1.1 and Theorem 21.9; S. Ben-David, D. Pál and S. Shalev-Shwartz,
*Agnostic online learning*, COLT 2009, Definition 8 (including the empty-version-space convention)
and §2; formalized here. -/
noncomputable def standardOptimalAlgorithm (H : ConceptClass X Bool)
    (tie : List (X × Bool) → X → Bool) (S : List (X × Bool)) (x : X) : Bool :=
  if versionSpaceDimension {h ∈ versionSpace H S | h x = false} <
      versionSpaceDimension {h ∈ versionSpace H S | h x = true} then true
  else if versionSpaceDimension {h ∈ versionSpace H S | h x = true} <
      versionSpaceDimension {h ∈ versionSpace H S | h x = false} then false
  else tie S x

-- No label induces a version space of larger dimension than the predicted label.
private theorem versionSpaceDimension_le_predicted (tie : List (X × Bool) → X → Bool)
    (S : List (X × Bool)) (x : X) (r : Bool) :
    versionSpaceDimension {h ∈ versionSpace H S | h x = r} ≤
      versionSpaceDimension {h ∈ versionSpace H S | h x = standardOptimalAlgorithm H tie S x} := by
  unfold standardOptimalAlgorithm
  split_ifs with h₁ h₂
  · cases r
    exacts [h₁.le, le_rfl]
  · cases r
    exacts [le_rfl, h₂.le]
  · cases r <;> cases tie S x
    exacts [le_rfl, not_lt.1 h₂, not_lt.1 h₁, le_rfl]

/-- **The Standard Optimal Algorithm predicts a label of maximal dimension.** Let $H$ be a class of
hypotheses $h : X \to \{0, 1\}$. After the examples $S = ((x_1, y_1), \dots, (x_t, y_t))$ and on the
instance $x$, each label $r$ induces the version space $V_r$ of the $h \in H$ with $h(x_i) = y_i$
for $1 \le i \le t$ and $h(x) = r$. The Standard Optimal Algorithm for $H$ predicts the label $r$
with the larger Littlestone dimension $\mathrm{Ldim}(V_r)$, where $\mathrm{Ldim}(\emptyset) = -1$,
and follows a rule fixed in advance if the two are equal.

Call a label $r$ of maximal dimension if $V_r$ is nonempty and its multiclass Littlestone dimension,
which for two labels is its Littlestone dimension, is at least that of every nonempty $V_{r'}$. For
all $S$ and $x$, if some label is of maximal dimension, then the predicted label is.

Labels are Booleans, false standing for $0$ and true for $1$.

Source: derived here. -/
theorem isStandardOptimal_standardOptimalAlgorithm (H : ConceptClass X Bool)
    (tie : List (X × Bool) → X → Bool) : IsStandardOptimal H (standardOptimalAlgorithm H tie) := by
  rintro S x ⟨y, hy, -⟩
  -- the version space of the predicted label has a tree of every depth that another one has
  have htree (r : Bool) (n : ℕ) (hn : HasMistakeTree {h ∈ versionSpace H S | h x = r} n) :
      HasMistakeTree {h ∈ versionSpace H S | h x = standardOptimalAlgorithm H tie S x} n := by
    rw [hasMistakeTree_bool_iff, ← natCast_le_versionSpaceDimension_iff] at hn ⊢
    exact hn.trans (versionSpaceDimension_le_predicted tie S x r)
  exact ⟨hasMistakeTree_zero_iff.1 (htree y 0 (hasMistakeTree_zero_iff.2 hy)), fun r _ =>
    iSup₂_le fun n hn => le_multiclassLittlestoneDimension (htree r n hn)⟩

/-! ### The two bounds -/

/-- **With two labels, the mistakes are those of online binary classification.** Let $A$ be a
deterministic online learner, which predicts a label in $\{0, 1\}$ from the earlier examples and the
current instance. On a sequence $S = ((x_1, y_1), \dots, (x_T, y_T))$ with $y_t \in \{0, 1\}$, its
number of mistakes as defined for an arbitrary label set equals its number of mistakes in online
binary classification: both count the rounds $t$ with
$A((x_1, y_1), \dots, (x_{t-1}, y_{t-1}); x_t) \ne y_t$.

Labels are Booleans, false standing for $0$ and true for $1$.

Source: derived here. -/
theorem mistakes_bool (A : List (X × Bool) → X → Bool) (S : List (X × Bool)) :
    mistakes A S = OnlineClassification.mistakes A S :=
  rfl

/-- **Every deterministic learner can be forced to err in every round.** Let $H$ be a nonempty class
of hypotheses $h : X \to \{0, 1\}$ and $k$ a natural number that is at most the Littlestone
dimension of $H$. For every deterministic online learner there is a sequence of $k$ examples that
one $h \in H$ labels correctly and on which the learner makes $k$ mistakes.

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press, 2014 (author copy), Definitions 21.4–21.5, Lemmas
21.6–21.7, Corollary 21.8, §21.1.1 and Theorem 21.9; formalized here. -/
theorem exists_realizable_mistakes_eq (hH : H.Nonempty) {k : ℕ}
    (hk : (k : ℕ∞) ≤ littlestoneDimension H) (A : List (X × Bool) → X → Bool) :
    ∃ S : List (X × Bool), S.length = k ∧ Realizable H (fun t : Fin S.length => S[t]) ∧
      OnlineClassification.mistakes A S = k := by
  obtain ⟨S, hlen, hS, hm⟩ := exists_mistakes_eq k
    (hasMistakeTree_bool_iff.2 ((natCast_le_littlestoneDimension_iff hH).1 hk)) A
  exact ⟨S, hlen, (OnlineClassification.realizable_iff H S).2 hS, hm⟩

/-- **Mistake bound of the Standard Optimal Algorithm.** Let $H$ be a class of hypotheses
$h : X \to \{0, 1\}$ and $\mathrm{Ldim}(H) \in \mathbb{N} \cup \{\infty\}$ its Littlestone
dimension. On every sequence of examples that one $h \in H$ labels correctly, the Standard Optimal
Algorithm for $H$, with any rule for ties, makes at most $\mathrm{Ldim}(H)$ mistakes. For
$\mathrm{Ldim}(H) = \infty$ this says nothing.

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press, 2014 (author copy), Definitions 21.4–21.5, Lemmas
21.6–21.7, Corollary 21.8, §21.1.1 and Theorem 21.9; formalized here. -/
theorem mistakes_standardOptimalAlgorithm_le (tie : List (X × Bool) → X → Bool)
    {S : List (X × Bool)} (hS : Realizable H fun t : Fin S.length => S[t]) :
    (OnlineClassification.mistakes (standardOptimalAlgorithm H tie) S : ℕ∞) ≤
      littlestoneDimension H := by
  obtain htop | hfin := eq_top_or_lt_top (littlestoneDimension H)
  · exact htop ▸ le_top
  · rw [← mistakes_bool]
    rw [← multiclassLittlestoneDimension_bool] at hfin ⊢
    exact mistakes_le_of_isStandardOptimal S (isStandardOptimal_standardOptimalAlgorithm H tie)
      ((OnlineClassification.realizable_iff H S).1 hS) hfin

/-- **With two labels, the optimal mistake bound is the Littlestone dimension.** For a class $H$ of
hypotheses $h : X \to \{0, 1\}$, the least worst-case number of mistakes, that is, the infimum over
the deterministic online learners of the supremum of the number of mistakes over the sequences of
examples that one $h \in H$ labels correctly, is the Littlestone dimension of $H$ in
$\mathbb{N} \cup \{\infty\}$. Both are $0$ for the empty class.

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press, 2014 (author copy), Definitions 21.4–21.5, Lemmas
21.6–21.7, Corollary 21.8, §21.1.1 and Theorem 21.9; formalized here. -/
theorem optimalMistakeBound_bool (H : ConceptClass X Bool) :
    optimalMistakeBound H = littlestoneDimension H :=
  (optimalMistakeBound_eq H).trans (multiclassLittlestoneDimension_bool H)

/-! ### Infinite dimension -/

/-- **Infinite Littlestone dimension means no uniform mistake bound.** A nonempty class $H$ of
hypotheses $h : X \to \{0, 1\}$ has infinite Littlestone dimension if and only if no deterministic
online learner has a uniform finite mistake bound: a natural number $M$ such that the learner makes
at most $M$ mistakes on every sequence of examples that one $h \in H$ labels correctly.

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press, 2014 (author copy), Definitions 21.4–21.5, Lemmas
21.6–21.7, Corollary 21.8, §21.1.1 and Theorem 21.9; formalized here. -/
theorem littlestoneDimension_eq_top_iff (hH : H.Nonempty) :
    littlestoneDimension H = ⊤ ↔ ¬∃ (A : List (X × Bool) → X → Bool) (M : ℕ),
      ∀ S : List (X × Bool), Realizable H (fun t : Fin S.length => S[t]) →
        OnlineClassification.mistakes A S ≤ M := by
  constructor
  · rintro htop ⟨A, M, hA⟩
    obtain ⟨S, -, hS, hm⟩ := exists_realizable_mistakes_eq hH (k := M + 1) (by simp [htop]) A
    have := hA S hS
    omega
  · intro h
    by_contra hd
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 hd
    refine h ⟨standardOptimalAlgorithm H fun _ _ => true, d, fun S hS => ?_⟩
    have := mistakes_standardOptimalAlgorithm_le (fun _ _ => true) hS
    rw [← hd] at this
    exact_mod_cast this

/-! ### Comparison with the VC dimension -/

-- If every labelling of a finite set is realized, the tree that asks its points one after the other
-- is realized.
private theorem hasMistakeTree_card {W : Finset X}
    (hW : ∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ W, h x = f x) : HasMistakeTree H W.card := by
  classical
  induction W using Finset.induction_on generalizing H with
  | empty =>
    obtain ⟨h, hh, -⟩ := hW fun _ => true
    exact hasMistakeTree_zero_iff.2 ⟨h, hh⟩
  | insert a W ha ih =>
    have key (b : Bool) : HasMistakeTree {h ∈ H | h a = b} W.card := ih fun f => by
      obtain ⟨h, hh, hval⟩ := hW (Function.update f a b)
      refine ⟨h, ⟨hh, by simpa using hval a (by simp)⟩, fun x hx => ?_⟩
      rw [hval x (by simp [hx]), Function.update_of_ne (ne_of_mem_of_not_mem hx ha)]
    rw [Finset.card_insert_of_notMem ha]
    exact hasMistakeTree_succ_iff.2 ⟨a, false, true, Bool.false_ne_true, key false, key true⟩

/-- **The VC dimension is at most the Littlestone dimension.** A class $H$ of hypotheses
$h : X \to \{0, 1\}$ shatters a finite set $W \subseteq X$ if every labelling $W \to \{0, 1\}$ is
the restriction to $W$ of some $h \in H$. The VC dimension of $H$, that is, the supremum in
$\mathbb{N} \cup \{\infty\}$ of the sizes of the finite sets that $H$ shatters, is at most the
Littlestone dimension of $H$. In particular the Littlestone dimension is infinite if the VC
dimension is.

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press, 2014 (author copy), Definitions 21.4–21.5, Lemmas
21.6–21.7, Corollary 21.8, §21.1.1 and Theorem 21.9; formalized here. -/
theorem iSup_card_setShatters_le_littlestoneDimension :
    (⨆ (W : Finset X) (_ : SetShatters H ↑W), (W.card : ℕ∞)) ≤ littlestoneDimension H := by
  rw [← multiclassLittlestoneDimension_bool]
  exact iSup₂_le fun W hW =>
    le_multiclassLittlestoneDimension (hasMistakeTree_card (exists_mem_eqOn_of_setShatters hW))

/-! ### The theorem -/

/-- **The Littlestone dimension is the optimal mistake bound.** Let $H$ be a nonempty class of
binary classifiers $h : X \to \{0, 1\}$. A mistake tree of finite depth $d$ is a complete binary
tree of depth $d$ whose internal nodes carry points of $X$, and $H$ shatters it if for every
root-to-leaf path some $h \in H$ labels each internal node on the path by the direction the path
takes there. The Littlestone dimension $\mathrm{Ldim}(H) \in \mathbb{N} \cup \{\infty\}$ is the
largest depth of a mistake tree that $H$ shatters if these depths are bounded, and $\infty$
otherwise. A sequence of examples is realizable if one $h \in H$ labels all of them correctly. Then:

* for every natural number $k \le \mathrm{Ldim}(H)$ and every deterministic online learner there is
  a realizable sequence of $k$ examples on which the learner makes $k$ mistakes;
* if $\mathrm{Ldim}(H) = d < \infty$, the Standard Optimal Algorithm, which predicts the label whose
  induced version space has the larger Littlestone dimension, with $\mathrm{Ldim}(\emptyset) = -1$
  and any fixed rule for ties, makes at most $d$ mistakes on every realizable sequence;
* $\mathrm{Ldim}(H) = \infty$ if and only if no deterministic online learner has a uniform finite
  mistake bound, a natural number $M$ such that it makes at most $M$ mistakes on every realizable
  sequence;
* the VC dimension of $H$, that is, the supremum in $\mathbb{N} \cup \{\infty\}$ of the sizes of the
  finite sets $W \subseteq X$ all of whose labellings $W \to \{0, 1\}$ are restrictions of
  hypotheses in $H$, is at most $\mathrm{Ldim}(H)$;
* the gap can be infinite: the class of the thresholds $x \mapsto \mathbf{1}[x < a]$,
  $a \in [0, 1]$, on $[0, 1]$ has VC dimension $1$ and infinite Littlestone dimension.

Sequences are finite. The third clause does not assert that every learner makes infinitely many
mistakes on one infinite sequence labelled by one $h \in H$.

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press, 2014 (author copy), Definitions 21.4–21.5, Lemmas
21.6–21.7, Corollary 21.8, §21.1.1 and Theorem 21.9; S. Ben-David, D. Pál and S. Shalev-Shwartz,
*Agnostic online learning*, COLT 2009, Definition 8 (including the empty-version-space convention)
and §2; formalized here. -/
theorem littlestoneDimension_optimalMistakeBound (hH : H.Nonempty) :
    (∀ k : ℕ, (k : ℕ∞) ≤ littlestoneDimension H → ∀ A : List (X × Bool) → X → Bool,
      ∃ S : List (X × Bool), S.length = k ∧ Realizable H (fun t : Fin S.length => S[t]) ∧
        OnlineClassification.mistakes A S = k) ∧
    (∀ d : ℕ, littlestoneDimension H = d → ∀ (tie : List (X × Bool) → X → Bool)
      (S : List (X × Bool)), Realizable H (fun t : Fin S.length => S[t]) →
        OnlineClassification.mistakes (standardOptimalAlgorithm H tie) S ≤ d) ∧
    (littlestoneDimension H = ⊤ ↔ ¬∃ (A : List (X × Bool) → X → Bool) (M : ℕ),
      ∀ S : List (X × Bool), Realizable H (fun t : Fin S.length => S[t]) →
        OnlineClassification.mistakes A S ≤ M) ∧
    (⨆ (W : Finset X) (_ : SetShatters H ↑W), (W.card : ℕ∞)) ≤ littlestoneDimension H ∧
    (⨆ (W : Finset I) (_ : SetShatters (thresholds (fun x : I => (x : ℝ)) (Set.Icc 0 1)) ↑W),
      (W.card : ℕ∞)) = 1 ∧
    littlestoneDimension (thresholds (fun x : I => (x : ℝ)) (Set.Icc 0 1)) = ⊤ := by
  refine ⟨fun k hk A => exists_realizable_mistakes_eq hH hk A, fun d hd tie S hS => ?_,
    littlestoneDimension_eq_top_iff hH, iSup_card_setShatters_le_littlestoneDimension, ?_,
    littlestoneDimension_thresholds_unitInterval⟩
  · have := mistakes_standardOptimalAlgorithm_le tie hS
    rw [hd] at this
    exact_mod_cast this
  · obtain ⟨hfin, hone⟩ := vcDim_thresholds_unitInterval
    rw [← graphDim_bool, graphDim_bool_eq_vcDim hfin, hone, Nat.cast_one]

end Cslib.MachineLearning.Littlestone
