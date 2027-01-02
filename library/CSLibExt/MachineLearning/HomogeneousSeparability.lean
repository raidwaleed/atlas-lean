/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Homogeneous linear separability and general position

Let $V$ be a real inner product space of dimension $d$ and $x_1, \dots, x_N$ an indexed family of
points of $V$, possibly with repetitions. A labelling of the family by $\{0, 1\}$, a dichotomy, is
homogeneously linearly separable if some weight vector $w$ has $w \cdot x_j > 0$ at the points
labelled $1$ and $w \cdot x_j < 0$ at the points labelled $0$ (`IsSeparable`), through the
homogeneous linear threshold function $f_w$ (`linearThreshold`). The family is in general position
if every set of at most $d$ of its points is linearly independent (`InGeneralPosition`).

* A separable labelling extends to a new nonzero point $y$ with at least one label
  (`exists_isSeparable_snoc`), and with both labels exactly when it is separable by some $w$
  orthogonal to $y$ (`isSeparable_snoc_true_and_false_iff`).
* It is separable by some $w$ orthogonal to $y$ exactly when the orthogonal projections of the
  points on the hyperplane orthogonal to $y$ are separable there, with the same labels
  (`isSeparable_orthogonalProjectionOnto_iff`); these projections are again in general position
  when the family with $y$ added is (`inGeneralPosition_orthogonalProjectionOnto`).
* Hence the number of separable labellings with $y$ added is that of the family plus that of the
  projected family (`separableCount_snoc`), for every family and every nonzero $y$.
* Cover's count $C(N, d) = 2 \sum_{k < d} \binom{N - 1}{k}$ (`coverCount`) has $C(1, m) = 2$ for
  $m \ge 1$ (`coverCount_one`), $C(N + 1, d + 1) = C(N, d + 1) + C(N, d)$ for $N \ge 1$
  (`coverCount_succ`) and $C(N, d) = \sum_{k < N} \binom{N - 1}{k}\, C(1, d - k)$ with
  $C(1, m) = 0$ for $m \le 0$ (`coverCount_eq_sum`).

## References

* T. M. Cover, Geometrical and statistical properties of systems of linear inequalities with
  applications in pattern recognition, *IEEE Transactions on Electronic Computers* EC-14 (1965).
-/

@[expose] public section

open Module Filter Topology
open scoped InnerProductSpace

namespace Cslib.MachineLearning.LinearThreshold

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Homogeneous linear threshold function: for a weight vector $w$ of a real inner product space
$V$, the function $f_w$ on $V$ with $f_w(x) = 1$ if $w \cdot x > 0$, $f_w(x) = 0$ if
$w \cdot x = 0$, and $f_w(x) = -1$ if $w \cdot x < 0$.**

Source: in substance, T. M. Cover, Geometrical and statistical properties of systems of linear
inequalities with applications in pattern recognition, *IEEE Transactions on Electronic
Computers* EC-14 (1965). -/
noncomputable def linearThreshold (w x : V) : SignType := SignType.sign ⟪w, x⟫_ℝ

/-- **Homogeneously linearly separable labelling: a labelling $s$ by $\{0, 1\}$ of an indexed family
of points $x_j$ of a real inner product space is separable when some weight vector $w$ has
$f_w(x_j) = 1$, equivalently $w \cdot x_j > 0$, for every $j$ labelled $1$, and $f_w(x_j) = -1$,
equivalently $w \cdot x_j < 0$, for every $j$ labelled $0$.** The family may repeat points; a point
repeated with both labels makes the labelling not separable.

Source: in substance, T. M. Cover, Geometrical and statistical properties of systems of linear
inequalities with applications in pattern recognition, *IEEE Transactions on Electronic
Computers* EC-14 (1965). -/
def IsSeparable {ι : Type*} (x : ι → V) (s : ι → Bool) : Prop :=
  ∃ w : V, ∀ j, linearThreshold w (x j) = if s j then 1 else -1

/-- **General position: an indexed family of points of a real inner product space of dimension $d$
is in general position when the points of every set of at most $d$ indices are linearly
independent.** For a family of at most $d$ points this asks the whole family to be linearly
independent, and for $d = 0$ it asks nothing, as in a space of infinite dimension, whose dimension
is taken to be $0$; for $d \ge 1$ the points are nonzero, and for $d \ge 2$ no point is repeated.

Source: in substance, T. M. Cover, Geometrical and statistical properties of systems of linear
inequalities with applications in pattern recognition, *IEEE Transactions on Electronic
Computers* EC-14 (1965). -/
def InGeneralPosition {ι : Type*} (x : ι → V) : Prop :=
  ∀ t : Finset ι, t.card ≤ finrank ℝ V → LinearIndependent ℝ fun j : t ↦ x j

/-- **The number of separable labellings: for a family $x_1, \dots, x_N$ of points of a real inner
product space, the number of its labellings by $\{0, 1\}$ that are homogeneously linearly
separable.**

Source: in substance, T. M. Cover, Geometrical and statistical properties of systems of linear
inequalities with applications in pattern recognition, *IEEE Transactions on Electronic
Computers* EC-14 (1965). -/
noncomputable def separableCount {N : ℕ} (x : Fin N → V) : ℕ :=
  Nat.card {s : Fin N → Bool // IsSeparable x s}

-- The threshold takes the value of a label exactly when the inner product has its sign.
private theorem linearThreshold_eq_iff (w x : V) (b : Bool) :
    linearThreshold w x = (if b then 1 else -1) ↔ if b then 0 < ⟪w, x⟫_ℝ else ⟪w, x⟫_ℝ < 0 := by
  cases b <;> simp [linearThreshold, sign_eq_one_iff, sign_eq_neg_one_iff]

-- Small changes of a weight vector in a direction keep the signs of finitely many nonzero inner
-- products.
private theorem eventually_linearThreshold_add {N : ℕ} {x : Fin N → V} {w : V}
    (hw : ∀ j, ⟪w, x j⟫_ℝ ≠ 0) (z : V) :
    ∀ᶠ τ : ℝ in 𝓝 0, ∀ j, linearThreshold (w + τ • z) (x j) = linearThreshold w (x j) := by
  refine Filter.eventually_all.2 fun j ↦ ?_
  have hcont : Tendsto (fun τ : ℝ ↦ ⟪w + τ • z, x j⟫_ℝ) (𝓝 0) (𝓝 ⟪w, x j⟫_ℝ) := by
    have : Continuous fun τ : ℝ ↦ ⟪w + τ • z, x j⟫_ℝ := by fun_prop
    simpa using this.tendsto 0
  rcases (hw j).lt_or_gt with hneg | hpos
  · filter_upwards [hcont.eventually (gt_mem_nhds hneg)] with τ hτ
    simp [linearThreshold, sign_neg hτ, sign_neg hneg]
  · filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with τ hτ
    simp [linearThreshold, sign_pos hτ, sign_pos hpos]

-- A separating weight vector has nonzero inner products with every point.
private theorem inner_ne_zero_of_separates {ι : Type*} {x : ι → V} {s : ι → Bool} {w : V}
    (hw : ∀ j, linearThreshold w (x j) = if s j then 1 else -1) (j : ι) : ⟪w, x j⟫_ℝ ≠ 0 := by
  have := (linearThreshold_eq_iff w (x j) (s j)).1 (hw j)
  cases h : s j <;> simp only [h] at this <;> [exact this.ne; exact this.ne']

-- A separating weight vector, changed slightly in a direction, still separates.
private theorem exists_separates_add {N : ℕ} {x : Fin N → V} {s : Fin N → Bool} {w : V}
    (hw : ∀ j, linearThreshold w (x j) = if s j then 1 else -1) (z : V) (pos : Bool) :
    ∃ τ : ℝ, (if pos then 0 < τ else τ < 0) ∧
      ∀ j, linearThreshold (w + τ • z) (x j) = if s j then 1 else -1 := by
  have hev := eventually_linearThreshold_add (inner_ne_zero_of_separates hw) z
  cases pos
  · obtain ⟨τ, hτ, hτ0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin : ∀ᶠ τ in 𝓝[<] (0 : ℝ), _ ∧ τ ∈ Set.Iio 0).exists
    exact ⟨τ, hτ0, fun j ↦ (hτ j).trans (hw j)⟩
  · obtain ⟨τ, hτ, hτ0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin : ∀ᶠ τ in 𝓝[>] (0 : ℝ), _ ∧ τ ∈ Set.Ioi 0).exists
    exact ⟨τ, hτ0, fun j ↦ (hτ j).trans (hw j)⟩

/-- **Every separable labelling extends to a new nonzero point: for a labelling $s$ of a family
$x_1, \dots, x_N$ which is homogeneously linearly separable and a nonzero point $y$, some label of
$y$ gives a separable labelling of $x_1, \dots, x_N, y$.**

Source: in substance, T. M. Cover, Geometrical and statistical properties of systems of linear
inequalities with applications in pattern recognition, *IEEE Transactions on Electronic
Computers* EC-14 (1965). -/
theorem exists_isSeparable_snoc {N : ℕ} {x : Fin N → V} {s : Fin N → Bool} (hs : IsSeparable x s)
    {y : V} (hy : y ≠ 0) : ∃ b, IsSeparable (Fin.snoc x y : Fin (N + 1) → V) (Fin.snoc s b) := by
  obtain ⟨w, hw⟩ := hs
  obtain ⟨τ, hτ, hτw⟩ := exists_separates_add hw y true
  simp only [↓reduceIte] at hτ
  -- The inner product with the new point decides its label, after a change of `w` if it is zero.
  set w' := if ⟪w, y⟫_ℝ = 0 then w + τ • y else w with hw'
  have hw'x : ∀ j, linearThreshold w' (x j) = if s j then 1 else -1 := fun j ↦ by
    by_cases h : ⟪w, y⟫_ℝ = 0 <;> simp only [hw', h, ↓reduceIte] <;> [exact hτw j; exact hw j]
  have hw'y : ⟪w', y⟫_ℝ ≠ 0 := by
    by_cases h : ⟪w, y⟫_ℝ = 0
    · simp only [hw', h, ↓reduceIte, inner_add_left, real_inner_smul_left, zero_add]
      exact mul_ne_zero hτ.ne' (real_inner_self_pos.2 hy).ne'
    · simp only [hw', h, ↓reduceIte]
      exact h
  refine ⟨decide (0 < ⟪w', y⟫_ℝ), w', Fin.forall_fin_succ'.2 ⟨fun j ↦ ?_, ?_⟩⟩
  · simpa only [Fin.snoc_castSucc] using hw'x j
  · simp only [Fin.snoc_last]
    rw [linearThreshold_eq_iff]
    rcases hw'y.lt_or_gt with hneg | hpos
    · simp [hneg, not_lt.2 hneg.le]
    · simp [hpos]

/-- **Cover's lemma: for a labelling $s$ of a family $x_1, \dots, x_N$ of points of a real inner
product space and a nonzero point $y$, both labellings of $x_1, \dots, x_N, y$ that extend $s$
are homogeneously linearly separable if and only if $s$ is separable by some weight vector $w$
with $w \cdot y = 0$.**

Source: in substance, T. M. Cover, Geometrical and statistical properties of systems of linear
inequalities with applications in pattern recognition, *IEEE Transactions on Electronic
Computers* EC-14 (1965). -/
theorem isSeparable_snoc_true_and_false_iff {N : ℕ} {x : Fin N → V} {s : Fin N → Bool} {y : V}
    (hy : y ≠ 0) :
    (IsSeparable (Fin.snoc x y : Fin (N + 1) → V) (Fin.snoc s true) ∧
      IsSeparable (Fin.snoc x y : Fin (N + 1) → V) (Fin.snoc s false)) ↔
      ∃ w : V, ⟪w, y⟫_ℝ = 0 ∧ ∀ j, linearThreshold w (x j) = if s j then 1 else -1 := by
  constructor
  · rintro ⟨⟨w₁, h₁⟩, ⟨w₂, h₂⟩⟩
    obtain ⟨h₁x, h₁y⟩ := Fin.forall_fin_succ'.1 h₁
    obtain ⟨h₂x, h₂y⟩ := Fin.forall_fin_succ'.1 h₂
    have e₁ := (linearThreshold_eq_iff _ _ _).1 h₁y
    have e₂ := (linearThreshold_eq_iff _ _ _).1 h₂y
    simp only [Fin.snoc_last, ↓reduceIte, Bool.false_eq_true] at e₁ e₂
    simp only [Fin.snoc_castSucc] at h₁x h₂x
    -- A positive combination of the two weight vectors is orthogonal to the new point.
    refine ⟨(-⟪w₂, y⟫_ℝ) • w₁ + ⟪w₁, y⟫_ℝ • w₂, ?_, fun j ↦ ?_⟩
    · simp only [inner_add_left, real_inner_smul_left]
      ring
    · have f₁ := (linearThreshold_eq_iff _ _ _).1 (h₁x j)
      have f₂ := (linearThreshold_eq_iff _ _ _).1 (h₂x j)
      rw [linearThreshold_eq_iff]
      simp only [inner_add_left, real_inner_smul_left]
      cases hs : s j <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at f₁ f₂ ⊢
      · have := mul_neg_of_pos_of_neg (neg_pos.2 e₂) f₁
        have := mul_neg_of_pos_of_neg e₁ f₂
        linarith
      · have := mul_pos (neg_pos.2 e₂) f₁
        have := mul_pos e₁ f₂
        linarith
  · rintro ⟨w, hwy, hw⟩
    have hyy : 0 < ⟪y, y⟫_ℝ := real_inner_self_pos.2 hy
    have hlast : ∀ (b : Bool) (τ : ℝ), (if b then 0 < τ else τ < 0) →
        linearThreshold (w + τ • y) ((Fin.snoc x y : Fin (N + 1) → V) (Fin.last N)) =
          if (Fin.snoc s b : Fin (N + 1) → Bool) (Fin.last N) then 1 else -1 := fun b τ hτ ↦ by
      rw [linearThreshold_eq_iff]
      simp only [Fin.snoc_last, inner_add_left, real_inner_smul_left, hwy, zero_add]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hτ ⊢ <;> nlinarith
    refine ⟨?_, ?_⟩
    · obtain ⟨τ, hτ, hτw⟩ := exists_separates_add hw y true
      refine ⟨w + τ • y, Fin.forall_fin_succ'.2 ⟨fun j ↦ ?_, hlast true τ hτ⟩⟩
      simpa only [Fin.snoc_castSucc] using hτw j
    · obtain ⟨τ, hτ, hτw⟩ := exists_separates_add hw y false
      refine ⟨w + τ • y, Fin.forall_fin_succ'.2 ⟨fun j ↦ ?_, hlast false τ hτ⟩⟩
      simpa only [Fin.snoc_castSucc] using hτw j

/-- **Separation orthogonal to a point is separation of the projections: for a labelling $s$ of
an indexed family $x_j$ of points of a real inner product space and a point $y$, the orthogonal
projections of the $x_j$ on the subspace orthogonal to $y$ are homogeneously linearly separable
in that subspace with the labels $s$ if and only if $s$ is separable by some weight vector $w$
with $w \cdot y = 0$.**

Source: in substance, T. M. Cover, Geometrical and statistical properties of systems of linear
inequalities with applications in pattern recognition, *IEEE Transactions on Electronic
Computers* EC-14 (1965). -/
theorem isSeparable_orthogonalProjectionOnto_iff {ι : Type*} {x : ι → V} {s : ι → Bool} {y : V} :
    IsSeparable (fun j ↦ (ℝ ∙ y)ᗮ.orthogonalProjectionOnto (x j)) s ↔
      ∃ w : V, ⟪w, y⟫_ℝ = 0 ∧ ∀ j, linearThreshold w (x j) = if s j then 1 else -1 := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_, fun j ↦ ?_⟩
    · rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2
    · have := hw j
      simp only [linearThreshold, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at this
      exact this
  · rintro ⟨w, hwy, hw⟩
    have hmem : w ∈ (ℝ ∙ y)ᗮ :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.2 ((real_inner_comm _ _).trans hwy)
    refine ⟨⟨w, hmem⟩, fun j ↦ ?_⟩
    simp only [linearThreshold, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact hw j

/-! ### The count of separable labellings -/

/-- **Cover's count: $C(N, d) = 2 \sum_{k < d} \binom{N - 1}{k}$ for natural numbers $N$ and $d$; it
is $0$ for $d = 0$.** For $N = 0$ the difference $N - 1$ is $0$, so $C(0, d) = 2$ for $d \ge 1$,
while the empty family has one labelling: the count is Cover's for $N \ge 1$.

Source: in substance, T. M. Cover, Geometrical and statistical properties of systems of linear
inequalities with applications in pattern recognition, *IEEE Transactions on Electronic
Computers* EC-14 (1965). -/
def coverCount (N d : ℕ) : ℕ := 2 * ∑ k ∈ Finset.range d, (N - 1).choose k

/-- **Cover's count for one point: with $C(N, d) = 2 \sum_{k < d} \binom{N - 1}{k}$ for natural
numbers $N$ and $d$, $C(1, m) = 2$ for $m \ge 1$.**

Source: in substance, T. M. Cover, Geometrical and statistical properties of systems of linear
inequalities with applications in pattern recognition, *IEEE Transactions on Electronic
Computers* EC-14 (1965). -/
theorem coverCount_one {m : ℕ} (hm : 1 ≤ m) : coverCount 1 m = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp [coverCount, Finset.sum_range_succ']

/-- **Recursion of Cover's count: with $C(N, d) = 2 \sum_{k < d} \binom{N - 1}{k}$ for natural
numbers $N$ and $d$, $C(N + 1, d + 1) = C(N, d + 1) + C(N, d)$ for $N \ge 1$.**

Source: in substance, T. M. Cover, Geometrical and statistical properties of systems of linear
inequalities with applications in pattern recognition, *IEEE Transactions on Electronic
Computers* EC-14 (1965). -/
theorem coverCount_succ {N d : ℕ} (hN : 1 ≤ N) :
    coverCount (N + 1) (d + 1) = coverCount N (d + 1) + coverCount N d := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  simp only [coverCount, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun k ↦ n.choose k)]
  simp only [Nat.choose_succ_succ', Finset.sum_add_distrib, Nat.choose_zero_right]
  ring

/-- **Cover's count from its values at one point: with $C(N, d) = 2 \sum_{k < d} \binom{N - 1}{k}$
for natural numbers $N$ and $d$, $C(N, d) = \sum_{k < N} \binom{N - 1}{k}\, C(1, d - k)$ for
$N \ge 1$, where $C(1, m)$ is taken as $0$ for $m \le 0$.**

Source: in substance, T. M. Cover, Geometrical and statistical properties of systems of linear
inequalities with applications in pattern recognition, *IEEE Transactions on Electronic
Computers* EC-14 (1965). -/
theorem coverCount_eq_sum {N d : ℕ} (hN : 1 ≤ N) :
    coverCount N d =
      ∑ k ∈ Finset.range N, (N - 1).choose k * if k < d then coverCount 1 (d - k) else 0 := by
  have hterm : ∀ k, ((N - 1).choose k * if k < d then coverCount 1 (d - k) else 0) =
      if k < d then 2 * (N - 1).choose k else 0 := fun k ↦ by
    split_ifs with hk
    · rw [coverCount_one (by omega), mul_comm]
    · rw [mul_zero]
  simp_rw [hterm]
  -- Both sums run over the indices below `N + d`, the extra terms being zero.
  have hN : ∑ k ∈ Finset.range N, (if k < d then 2 * (N - 1).choose k else 0) =
      ∑ k ∈ Finset.range (N + d), (if k < d then 2 * (N - 1).choose k else 0) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hkN ↦ ?_
    simp only [Finset.mem_range, not_lt] at hk hkN
    simp [Nat.choose_eq_zero_of_lt (show N - 1 < k by omega)]
  have hd : coverCount N d =
      ∑ k ∈ Finset.range (N + d), (if k < d then 2 * (N - 1).choose k else 0) := by
    rw [coverCount, Finset.mul_sum, ← Finset.sum_range_add_sum_Ico _ (show d ≤ N + d by omega)]
    rw [Finset.sum_eq_zero (s := Finset.Ico d (N + d)) fun k hk ↦ by
      simp [(Finset.mem_Ico.1 hk).1]]
    rw [add_zero]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.1 hk]
  rw [hN, hd]


/-- **The number of separable labellings as a sum: for a finite family of points of a real inner
product space, the number of its labellings by $\{0, 1\}$ that are homogeneously linearly separable
is the sum over all labellings of $1$ for the separable ones and $0$ for the others.**

Source: derived here. -/
theorem separableCount_eq_sum {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {N : ℕ} (z : Fin N → W) [DecidablePred (IsSeparable z)] :
    separableCount z = ∑ s, if IsSeparable z s then 1 else 0 := by
  rw [separableCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

-- A family separable with one more point is separable without it.
private theorem isSeparable_of_snoc {N : ℕ} {x : Fin N → V} {y : V} {s : Fin N → Bool} {b : Bool}
    (h : IsSeparable (Fin.snoc x y : Fin (N + 1) → V) (Fin.snoc s b)) : IsSeparable x s := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, fun j ↦ by simpa only [Fin.snoc_castSucc] using hw (Fin.castSucc j)⟩

-- For each labelling of the first points, the number of separable extensions to the new point.
private theorem card_extensions {N : ℕ} {x : Fin N → V} {y : V} (hy : y ≠ 0) (s : Fin N → Bool)
    [Decidable (IsSeparable x s)]
    [Decidable (IsSeparable (fun j ↦ (ℝ ∙ y)ᗮ.orthogonalProjectionOnto (x j)) s)]
    [∀ b, Decidable (IsSeparable (Fin.snoc x y : Fin (N + 1) → V) (Fin.snoc s b))] :
    ((if IsSeparable (Fin.snoc x y : Fin (N + 1) → V) (Fin.snoc s false) then 1 else 0) +
      if IsSeparable (Fin.snoc x y : Fin (N + 1) → V) (Fin.snoc s true) then 1 else 0) =
      (if IsSeparable x s then 1 else 0) +
        if IsSeparable (fun j ↦ (ℝ ∙ y)ᗮ.orthogonalProjectionOnto (x j)) s then 1 else 0 := by
  have hboth := (isSeparable_snoc_true_and_false_iff (x := x) (s := s) hy).trans
    isSeparable_orthogonalProjectionOnto_iff.symm
  by_cases hs : IsSeparable x s
  · obtain ⟨b, hb⟩ := exists_isSeparable_snoc hs hy
    by_cases hp : IsSeparable (fun j ↦ (ℝ ∙ y)ᗮ.orthogonalProjectionOnto (x j)) s
    · obtain ⟨h1, h2⟩ := hboth.2 hp
      simp [hs, hp, h1, h2]
    · have hnb : ¬ (IsSeparable (Fin.snoc x y : Fin (N + 1) → V) (Fin.snoc s true) ∧
          IsSeparable (Fin.snoc x y : Fin (N + 1) → V) (Fin.snoc s false)) := fun h ↦ hp (hboth.1 h)
      cases b <;> simp_all
  · have h1 : ¬ IsSeparable (Fin.snoc x y : Fin (N + 1) → V) (Fin.snoc s true) :=
      fun h ↦ hs (isSeparable_of_snoc h)
    have h2 : ¬ IsSeparable (Fin.snoc x y : Fin (N + 1) → V) (Fin.snoc s false) :=
      fun h ↦ hs (isSeparable_of_snoc h)
    have hp : ¬ IsSeparable (fun j ↦ (ℝ ∙ y)ᗮ.orthogonalProjectionOnto (x j)) s :=
      fun h ↦ h1 (hboth.2 h).1
    simp [hs, hp, h1, h2]

/-- **The count of separable labellings with one more point: for a family $x_1, \dots, x_N$ of
points of a real inner product space and a nonzero point $y$, the number of separable labellings
of $x_1, \dots, x_N, y$ is the number for $x_1, \dots, x_N$ plus the number for the orthogonal
projections of $x_1, \dots, x_N$ on the subspace orthogonal to $y$.** No general position is
needed.

Source: in substance, T. M. Cover, Geometrical and statistical properties of systems of linear
inequalities with applications in pattern recognition, *IEEE Transactions on Electronic
Computers* EC-14 (1965). -/
theorem separableCount_snoc {N : ℕ} {x : Fin N → V} {y : V} (hy : y ≠ 0) :
    separableCount (Fin.snoc x y : Fin (N + 1) → V) =
      separableCount x + separableCount fun j ↦ (ℝ ∙ y)ᗮ.orthogonalProjectionOnto (x j) := by
  have : DecidablePred (IsSeparable (Fin.snoc x y : Fin (N + 1) → V)) := Classical.decPred _
  have : DecidablePred (IsSeparable x) := Classical.decPred _
  have : DecidablePred (IsSeparable fun j ↦ (ℝ ∙ y)ᗮ.orthogonalProjectionOnto (x j)) :=
    Classical.decPred _
  rw [separableCount_eq_sum, separableCount_eq_sum, separableCount_eq_sum, ← Finset.sum_add_distrib]
  -- Labellings of the `N + 1` points are labellings of the first `N` points and a label.
  let e : (Fin N → Bool) × Bool ≃ (Fin (N + 1) → Bool) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun s ↦ (Fin.init s, s (Fin.last N))
      left_inv := fun p ↦ by simp
      right_inv := fun s ↦ by simp }
  refine (Fintype.sum_equiv e.symm _ (fun p : (Fin N → Bool) × Bool ↦
    if IsSeparable (Fin.snoc x y : Fin (N + 1) → V) (e p) then 1 else 0) fun s ↦ by
      simp [e]).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_bool]
  simpa [e, add_comm] using card_extensions hy s


variable [FiniteDimensional ℝ V]

/-- **Projections keep general position: if $x_1, \dots, x_N, y$ are in general position in a real
inner product space of finite dimension $d$, every set of at most $d$ of them being linearly
independent, then the orthogonal projections of $x_1, \dots, x_N$ on the subspace orthogonal to $y$
are in general position in that subspace.**

Source: in substance, T. M. Cover, Geometrical and statistical properties of systems of linear
inequalities with applications in pattern recognition, *IEEE Transactions on Electronic
Computers* EC-14 (1965). -/
theorem inGeneralPosition_orthogonalProjectionOnto {N : ℕ} {x : Fin N → V} {y : V}
    (h : InGeneralPosition (Fin.snoc x y : Fin (N + 1) → V)) :
    InGeneralPosition fun j ↦ (ℝ ∙ y)ᗮ.orthogonalProjectionOnto (x j) := by
  intro t ht
  rcases Nat.eq_zero_or_pos (finrank ℝ V) with h0 | hpos
  · -- In dimension zero the only admissible set is empty.
    have hle : finrank ℝ (ℝ ∙ y)ᗮ ≤ finrank ℝ V := Submodule.finrank_le _
    have : t = ∅ := Finset.card_eq_zero.1 (by omega)
    subst this
    exact linearIndependent_empty_type
  -- The new point is not zero, so its orthogonal complement has dimension one less.
  have hy : y ≠ 0 := by
    have := h {Fin.last N} (by simp; omega)
    have h1 := this.ne_zero (⟨Fin.last N, Finset.mem_singleton_self _⟩ : ({Fin.last N} : Finset _))
    simpa using h1
  have : Fact (finrank ℝ V = (finrank ℝ V - 1) + 1) := ⟨by omega⟩
  rw [Submodule.finrank_orthogonal_span_singleton (n := finrank ℝ V - 1) hy] at ht
  -- The points of `t` together with the new point are linearly independent.
  set t' : Finset (Fin (N + 1)) := Finset.cons (Fin.last N) (t.map Fin.castSuccEmb) (by simp)
    with ht'
  have hind := h t' (by simp [ht']; omega)
  let φ : Option t → t' := fun o ↦ match o with
    | none => ⟨Fin.last N, by simp [ht']⟩
    | some j => ⟨Fin.castSucc j, by simp [ht']⟩
  have hφ : Function.Injective φ := by
    rintro (_ | ⟨j, hj⟩) (_ | ⟨k, hk⟩) h
    · rfl
    · simp only [φ, Subtype.mk.injEq] at h
      exact absurd h.symm (Fin.castSucc_ne_last k)
    · simp only [φ, Subtype.mk.injEq] at h
      exact absurd h (Fin.castSucc_ne_last j)
    · simp only [φ, Subtype.mk.injEq, Fin.castSucc_inj] at h
      subst h
      rfl
  have hopt := hind.comp φ hφ
  have heq : ((fun j : t' ↦ (Fin.snoc x y : Fin (N + 1) → V) j) ∘ φ) =
      fun o ↦ Option.casesOn' o y fun j : t ↦ x j := by
    funext o
    rcases o with _ | j <;> simp [φ]
  rw [heq, linearIndependent_option'] at hopt
  obtain ⟨hxt, hyt⟩ := hopt
  -- The projection has kernel the line of the new point, which meets their span only at zero.
  refine hxt.map (f := ((ℝ ∙ y)ᗮ.orthogonalProjectionOnto : V →ₗ[ℝ] (ℝ ∙ y)ᗮ)) ?_
  have hk : LinearMap.ker ((ℝ ∙ y)ᗮ.orthogonalProjectionOnto : V →ₗ[ℝ] (ℝ ∙ y)ᗮ) = ℝ ∙ y := by
    have := Submodule.ker_orthogonalProjectionOnto (K := (ℝ ∙ y)ᗮ)
    rw [Submodule.orthogonal_orthogonal] at this
    exact this
  rw [hk]
  exact (Submodule.disjoint_span_singleton' hy).2 hyt

end Cslib.MachineLearning.LinearThreshold
