/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.InfiniteLittlestoneTrees
public import CSLibExt.MachineLearning.MistakeTrees

/-!
# Mistake trees with Boolean labels

There are two kinds of trees for a class `H` of hypotheses `h : X → Bool`. In the Littlestone trees
of `InfiniteLittlestoneTrees` the label of a branch is its direction. The mistake trees of
`MistakeTrees`, made for arbitrary label sets, carry two distinct labels at each node, one for each
branch. This file shows that the two kinds have the same finite depths, so that the two dimensions
agree. It also describes the Littlestone trees of finite depth as the mistake trees that `H`
shatters, and the dimension as the largest depth of such a tree. In these descriptions a mistake
tree carries points only, and the label of a branch is its direction.

The internal nodes of a tree of finite depth `d` are the binary words shorter than `d`, each
carrying a point of `X`, and the leaves are the words of length `d`.

* `isLittlestoneTree_natCast_iff`: a tree of finite depth is a Littlestone tree of `H` if and only
  if `H` shatters it, that is, realizes each of its root-to-leaf paths.
* `hasMistakeTree_bool_iff`, `multiclassLittlestoneDimension_bool`: the mistake trees that `H`
  realizes and the Littlestone trees of `H` have the same finite depths, and the two dimensions are
  equal.
* `natCast_le_littlestoneDimension_iff`: the dimension of a nonempty class is the largest depth of a
  tree that it shatters, and `⊤` if it shatters trees of every finite depth.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*,
  Cambridge University Press, 2014 (author copy), Definitions 21.4–21.5.
-/

@[expose] public section

namespace Cslib.MachineLearning.Littlestone

open Cslib.MachineLearning.PACLearning

variable {X : Type*} {H : ConceptClass X Bool}

/-- **Shattering a mistake tree of finite depth.** Let $H$ be a class of hypotheses
$h : X \to \{0, 1\}$ and $d$ a natural number. A mistake tree of depth $d$ is a complete binary tree
of depth $d$ whose internal nodes carry points of $X$: the node that the directions
$u_1, \dots, u_j$, $j < d$, reach from the root is the binary word $u = (u_1, \dots, u_j)$ and
carries the point $x_u$. A hypothesis $h$ realizes a path $y = (y_1, \dots, y_m)$ from the root,
$m \le d$, if it labels each node that the path leaves by the direction the path takes there:
$h(x_{(y_1, \dots, y_{i-1})}) = y_i$ for $1 \le i \le m$. The tree is a Littlestone tree of depth
$d$ for $H$, that is, every path from the root of length at most $d$ is realized by some $h \in H$,
if and only if $H$ shatters it, that is, every root-to-leaf path is realized by some $h \in H$.

Labels and directions are Booleans, false standing for $0$ and true for $1$.

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press, 2014 (author copy), Definitions 21.4–21.5, for the
definitions; the equivalence is derived here. -/
theorem isLittlestoneTree_natCast_iff {d : ℕ} {x : {u : List Bool // (u.length : ℕ∞) < d} → X} :
    IsLittlestoneTree H d x ↔ ∀ (y : List Bool) (hy : y.length = d), ∃ h ∈ H, ∀ i : Fin y.length,
      h (x ⟨y.take i, by
        rw [List.length_take_of_le i.isLt.le, ← hy]; exact_mod_cast i.isLt⟩) = y[i] := by
  refine ⟨fun hx y hy => hx y (by rw [hy]), fun hx y hy => ?_⟩
  have hyd : y.length ≤ d := by exact_mod_cast hy
  obtain ⟨h, hh, hval⟩ := hx (y ++ List.replicate (d - y.length) true) (by simp; omega)
  refine ⟨h, hh, fun i => ?_⟩
  have := hval ⟨i, by simp; omega⟩
  simpa [List.take_append_of_le_length i.isLt.le, List.getElem_append_left] using this

-- If for both labels `b` the hypotheses with value `b` at `r` have a tree of depth `n`, the two
-- trees below the root `r` form a tree of depth `n + 1`.
private theorem hasLittlestoneTree_succ_of_forall {n : ℕ} (r : X)
    (h : ∀ b : Bool, HasLittlestoneTree {h ∈ H | h r = b} n) :
    HasLittlestoneTree H (n + 1 : ℕ) := by
  choose t ht using h
  have hlt {b : Bool} {u : List Bool} (hu : ((b :: u).length : ℕ∞) < (n + 1 : ℕ)) :
      (u.length : ℕ∞) < n := Nat.cast_lt.2 (Nat.lt_of_succ_lt_succ (Nat.cast_lt.1 hu))
  refine ⟨fun | ⟨[], _⟩ => r | ⟨b :: u, hu⟩ => t b ⟨u, hlt hu⟩, fun y hy => ?_⟩
  cases y with
  | nil =>
    obtain ⟨h, hh, -⟩ := ht true [] (by simp)
    exact ⟨h, hh.1, fun i => i.elim0⟩
  | cons b y =>
    obtain ⟨h, hh, hval⟩ := ht b y (Nat.cast_le.2 (Nat.le_of_succ_le_succ (Nat.cast_le.1 hy)))
    exact ⟨h, hh.1, fun | ⟨0, _⟩ => hh.2 | ⟨i + 1, hi⟩ => hval ⟨i, Nat.lt_of_succ_lt_succ hi⟩⟩

/-- **With two labels, mistake trees and Littlestone trees have the same depths.** Let $H$ be a
class of hypotheses $h : X \to \{0, 1\}$ and $n$ a natural number. The following are equivalent:

* $H$ realizes a mistake tree of depth $n$: a complete binary tree of depth $n$ whose internal nodes
  carry a point of $X$ and two distinct labels, one for each branch, such that for every path from
  the root some $h \in H$ gives the point of each node that the path leaves the label of the branch
  that the path takes there;
* $H$ has a Littlestone tree of depth $n$: a complete binary tree of depth $n$ whose internal nodes
  carry a point of $X$, such that for every path from the root some $h \in H$ gives the point of
  each node that the path leaves the direction, $0$ or $1$, that the path takes there.

For $n = 0$ both hold if and only if $H$ is nonempty.

Labels and directions are Booleans, false standing for $0$ and true for $1$.

Source: derived here. -/
theorem hasMistakeTree_bool_iff {n : ℕ} : HasMistakeTree H n ↔ HasLittlestoneTree H n := by
  refine ⟨fun h => ?_, fun ⟨x, hx⟩ => ⟨fun u => x ⟨u.1, Nat.cast_lt.2 u.2⟩, fun _ b => b,
    fun _ => Bool.false_ne_true, fun y hy => hx y (Nat.cast_le.2 hy)⟩⟩
  induction n generalizing H with
  | zero =>
    obtain ⟨h, hh⟩ := hasMistakeTree_zero_iff.1 h
    refine ⟨fun u => absurd u.2 (by simp), fun y hy => ⟨h, hh, fun i => ?_⟩⟩
    obtain rfl : y = [] := by simpa using hy
    exact i.elim0
  | succ n ih =>
    obtain ⟨r, y₀, y₁, hne, h₀, h₁⟩ := hasMistakeTree_succ_iff.1 h
    refine hasLittlestoneTree_succ_of_forall r fun b => ?_
    obtain rfl | rfl : b = y₀ ∨ b = y₁ := by revert hne; cases b <;> cases y₀ <;> cases y₁ <;> simp
    exacts [ih h₀, ih h₁]

/-- **With two labels, the multiclass Littlestone dimension is the Littlestone dimension.** Let $H$
be a class of hypotheses $h : X \to \{0, 1\}$. Its multiclass Littlestone dimension is the supremum
in $\mathbb{N} \cup \{\infty\}$ of the natural numbers $n$ for which there is a complete binary tree
of depth $n$ whose internal nodes carry a point of $X$ and two distinct labels, one for each branch,
such that for every path from the root some $h \in H$ gives the point of each node that the path
leaves the label of the branch that the path takes there. Its Littlestone dimension is the same
supremum for the trees in which the label of a branch is its direction, $0$ or $1$. The two
dimensions are equal. Both are $0$ if $H$ is empty.

Labels and directions are Booleans, false standing for $0$ and true for $1$.

Source: derived here. -/
theorem multiclassLittlestoneDimension_bool (H : ConceptClass X Bool) :
    multiclassLittlestoneDimension H = littlestoneDimension H := by
  refine le_antisymm (iSup₂_le fun n hn => le_sSup ⟨n, rfl, hasMistakeTree_bool_iff.1 hn⟩)
    (sSup_le ?_)
  rintro _ ⟨n, rfl, hn⟩
  exact le_multiclassLittlestoneDimension (hasMistakeTree_bool_iff.2 hn)

/-- **The Littlestone dimension is the largest depth of a shattered mistake tree.** A mistake tree
of depth $n$ is a complete binary tree of finite depth $n$ whose internal nodes carry points of $X$,
and a class $H$ of hypotheses $h : X \to \{0, 1\}$ shatters it if for every root-to-leaf path some
$h \in H$ labels each internal node on the path by the direction the path takes there. The
Littlestone dimension $\mathrm{Ldim}(H) \in \mathbb{N} \cup \{\infty\}$ is the supremum of the
depths of the mistake trees that $H$ shatters. If $H$ is nonempty, a natural number $n$ satisfies
$n \le \mathrm{Ldim}(H)$ if and only if $H$ shatters a mistake tree of depth $n$. So
$\mathrm{Ldim}(H)$ is the largest of these depths if they are bounded, and $\infty$ otherwise.

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press, 2014 (author copy), Definitions 21.4–21.5, for the
definitions; the equivalence is derived here. -/
theorem natCast_le_littlestoneDimension_iff (hH : H.Nonempty) {n : ℕ} :
    (n : ℕ∞) ≤ littlestoneDimension H ↔ HasLittlestoneTree H n := by
  rw [← multiclassLittlestoneDimension_bool, ← hasMistakeTree_bool_iff]
  exact ⟨hasMistakeTree_of_le_multiclassLittlestoneDimension hH, le_multiclassLittlestoneDimension⟩

end Cslib.MachineLearning.Littlestone
